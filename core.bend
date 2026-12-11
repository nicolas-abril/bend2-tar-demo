# gralha tar's core: every decision a bsdtar-style tar makes, in plain
# Bend, as a step machine. step(st, ans) takes the answer to the last
# request and returns the next request with the new state; a request is
# one dumb effect (a file's size, fill n bytes of a file into an array,
# append bytes of an array to the output, write a file, print a line).
# The real tar (bend2-tar-demo/tar.bend) is a driver that performs each
# request and feeds the answer back; run_create and run_extract below run
# the same step against a pure world, so a proof about them is a proof
# about the code the binary runs.
#
# It imports no effects, directly or not: the command line, the manifest,
# the batch layout and limits, the ustar headers, padding and trailer, the
# CRC, the compression, the gzip frame and the dictionary carry are all
# here.
#
# Create (c, cz): the archive is produced into bounded batches
# (Ustar.Gsrc says where the stream stands); file contents enter a batch
# by fill requests and leave by append requests: plain, the batch itself;
# gzip'd, the batch's CRC and its deflate parts, with the batch's last
# 32 KiB carried as the next one's dictionary. Extract and list (x, t):
# the archive is read through a window, in one pass: a file's bytes are
# filled into it 1 MiB at a time, and gzip'd input is decoded into it by
# gzip-frame's one-pass reader, each member checked against its trailer as
# it ends. Each member becomes a write and appends (or a print) as its
# bytes come. A plain list of a file reads only the headers, by fills at
# their offsets; the standard input is read on in order, never whole.
# Sizes and offsets in the input are 64-bit (U64): any size below 2^64.
#
# Spelling notes: a def recurses only on itself and calls only defs above
# it, so a loop's decision rides in as a parameter its caller computes,
# and a stage that would loop back instead returns a request.
import Base
import ../bend2-libs/byte-words/words.bend as Words
import ../bend2-libs/crc32/crc32.bend as Crc32
import ../bend2-libs/deflate/deflate.bend as Deflate
import ../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../bend2-libs/gzip-frame/reader.bend as Rr
import ../bend2-libs/ustar/ustar.bend as Ustar
import ../bend2-libs/u64/u64.bend as U64

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def pick_s(c: Bool, a: String, b: String) -> String:
  match c:
    case True{}:
      a
    case False{}:
      b

# Words
# -----

# split at the first space: (word, rest); space says whether s starts with one
def word(s: String, acc: String, space: Bool) -> String & String:
  match s, space:
    case rest, True{}:
      (Ustar.srev(acc, ""), Ustar.sdrop(1n, rest))
    case SNil{}, False{}:
      (Ustar.srev(acc, ""), "")
    case SCon{h, t}, False{}:
      +t2 = t
      word(t2, SCon{h, acc}, Ustar.head_is(t2, 32))

# Keep the last word and stop once no unparsed input remains. Without the
# SNil branch, a generous safety bound would manufacture empty words up to the
# bound on every invocation.
def split(n: Nat, w: String & String) -> List<&2, String>:
  match n, w:
    case 0n, rest:
      []
    case 1n+p, (h, SNil{}):
      [h]
    case 1n+p, (h, SCon{x, xs}):
      +r : String = SCon{x, xs}
      h <> split(p, word(r, "", Ustar.head_is(r, 32)))

def head_empty(l: List<&2, String>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{h, t}:
      String.eq(h, "")

# drops the empty words; e says whether l starts with one
def nonempty(l: List<&2, String>, e: Bool) -> List<&2, String>:
  match l, e:
    case Nil{}, k:
      []
    case Con{h, t}, True{}:
      +t2 = t
      nonempty(t2, head_empty(t2))
    case Con{h, t}, False{}:
      +t2 = t
      h <> nonempty(t2, head_empty(t2))

def words(+s: String) -> List<&2, String>:
  +l = split(4096n, word(s, "", Ustar.head_is(s, 32)))
  nonempty(l, head_empty(l))

def path_pick(f: String, dash: Bool, dev: String) -> String:
  match dash:
    case True{}:
      dev
    case False{}:
      f

def path_in(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdin")

def path_out(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdout")

# Command line
# ------------
# mode 0 none, 1 create, 2 extract, 3 list, 4 bad; "-f" in file until the
# archive name fills it; level is gzip's 0-9, 6 unless a digit flag says

type Opts is Data:
  Opts{mode: U32, gz: Bool, verbose: Bool, file: String, level: U32}

def flag(o: Opts, c: Bool, x: Bool, t: Bool, z: Bool, v: Bool, f: Bool) -> Opts:
  match o, c, x, t, z, v, f:
    case Opts{mode, gz, verbose, file, level}, True{}, k1, k2, k3, k4, k5:
      Opts{1, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, True{}, k2, k3, k4, k5:
      Opts{2, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, True{}, k3, k4, k5:
      Opts{3, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, True{}, k4, k5:
      Opts{mode, True{}, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, True{}, k5:
      Opts{mode, gz, True{}, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, True{}:
      Opts{mode, gz, verbose, "-f", level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, False{}:
      Opts{4, gz, verbose, file, level}

def level_set(o: Opts, +l: U32) -> Opts:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      Opts{mode, gz, verbose, file, l}

def flag_digit(+c: U32, o: Opts, digit: Bool) -> Opts:
  match digit:
    case True{}:
      level_set(o, (c - 48 : U32))
    case False{}:
      flag(o, U32.is_eq(c, 99), U32.is_eq(c, 120), U32.is_eq(c, 116), U32.is_eq(c, 122), U32.is_eq(c, 118), U32.is_eq(c, 102))

def flags(s: String, o: Opts) -> Opts:
  match s:
    case SNil{}:
      o
    case SCon{Chr{c}, t}:
      +cc = c
      flags(t, flag_digit(cc, o, (cc >= 48 : U32) && (cc <= 57 : U32)))

def take_file(o: Opts, args: List<&2, String>, wants: Bool) -> Opts & List<&2, String>:
  match o, args, wants:
    case rest, more, False{}:
      (rest, more)
    case Opts{mode, gz, verbose, file, level}, Nil{}, True{}:
      (Opts{4, gz, verbose, "", level}, [])
    case Opts{mode, gz, verbose, file, level}, Con{h, t}, True{}:
      (Opts{mode, gz, verbose, h, level}, t)

def wants_file(o: Opts) -> Opts & Bool:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +f = file
      (Opts{mode, gz, verbose, f, level}, String.eq(f, "-f"))

def take_file_at(w: Opts & Bool, args: List<&2, String>) -> Opts & List<&2, String>:
  (o, wants) = w
  take_file(o, args, wants)

def strip_dash(s: String, dash: Bool) -> String:
  match s, dash:
    case SCon{h, t}, True{}:
      t
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

def parse(args: List<&2, String>) -> Opts & List<&2, String>:
  match args:
    case Nil{}:
      (Opts{4, False{}, False{}, "", 6}, [])
    case Con{h, t}:
      +s = h
      take_file_at(wants_file(flags(strip_dash(s, Ustar.head_is(s, 45)), Opts{0, False{}, False{}, "", 6})), t)

def args_list(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> args_list(t)

# The dictionary carry
# --------------------
# 8192 words from byte off of src into dst from word 0. Aligned, each word
# moves as is; else each word joins two source words, the high bytes of lo
# (lo / d, d = 2^sh) under the low bytes of hi (hi * m, m = 2^(32 - sh)),
# sh the offset's bit lane.

type Gc is Type:
  Gc{src: Array<U32>, dict: Array<U32>}

def cw_step(r: Array<U32> & U32, dst: Array<U32>, +k: U32) -> Gc:
  (s, v) = r
  Gc{s, Array.set(U32, dst, k, v)}

def cw_loop(n: Nat, st: Gc, +q: U32, +k: U32) -> Gc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Gc{s, t}:
      cw_loop(p, cw_step(Array.get(U32, s, (q + k : U32)), t, k), q, (k + 1 : U32))

type Cp is Type:
  Cp{src: Array<U32>, dst: Array<U32>, lo: U32}

def cs_step(r: Array<U32> & U32, dst: Array<U32>, +lo: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  (s, hi) = r
  +h = hi
  Cp{s, Array.set(U32, dst, k, (lo / d + h * m : U32)), h}

def cs_loop(n: Nat, st: Cp, +q: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cp{s, t, lo}:
      cs_loop(p, cs_step(Array.get(U32, s, (q + k + 1 : U32)), t, lo, k, d, m), q, (k + 1 : U32), d, m)

def cs_gc(st: Cp) -> Gc:
  match st:
    case Cp{s, t, lo}:
      Gc{s, t}

def cs_first(r: Array<U32> & U32, dst: Array<U32>, +q: U32, +sh: U32) -> Gc:
  (s, lo) = r
  cs_gc(cs_loop(8192n, Cp{s, dst, lo}, q, 0, U32.shln(1, U32.to_nat(sh)), U32.shln(1, U32.to_nat((32 - sh : U32)))))

def carry_go(src: Array<U32>, +off: U32, dst: Array<U32>, aligned: Bool) -> Gc:
  match aligned:
    case True{}:
      cw_loop(8192n, Gc{src, dst}, (off >> 2n : U32), 0)
    case False{}:
      cs_first(Array.get(U32, src, (off >> 2n : U32)), dst, (off >> 2n : U32), ((off .&. 3) << 3n : U32))

def carry_copy(src: Array<U32>, +off: U32, dst: Array<U32>) -> Gc:
  carry_go(src, off, dst, U32.is_eq((off .&. 3 : U32), 0))

def gc_pair(g: Gc) -> Array<U32> & Array<U32>:
  match g:
    case Gc{s, t}:
      (s, t)

# Batches
# -------
# Four chunks (deflate's parallel unit, 253952 bytes) per worker, at most
# 60 (clamped before multiplying, so no worker count wraps to 0), keep the
# current wave bounded while leaving enough independent work to balance
# heterogeneous cores and uneven input. A batch holds the 32 KiB
# dictionary and then the payload; plain batches hold no dictionary.

def batch_chunk_budget(+workers: U32) -> U32:
  +w = pick(U32.is_eq(workers, 0), 1, workers)
  pick(U32.is_gt(w, 15), 60, (w * 4 : U32))

def batch_depth(+chunks: U32) -> U32:
  Words.fit(31n, 0, (((32768 + chunks * 253952 : U32) + 3 : U32) / 4 + 3 : U32), False{})

def batch_cap(+depth: U32) -> U32:
  U32.shln(1, U32.to_nat(depth))

def batch_new(+depth: U32, +cap: U32) -> Words.Sink:
  Words.Sink{Array.new(U32, U32.to_nat(depth), 0), cap, 0}

# The machine
# -----------

# What the machine asks for: each is one effect.
#   QArgs: the command line (AArgs); QEnv: an environment variable (AEnv);
#   QThreads: the worker count (ANum).
#   QSize: a file's byte count, any size below 2^64 (ASize).
#   QFill: n bytes of file name from byte off into a from byte start; a
#     comes back (AArr).
#   QFillIn: up to n bytes of the standard input (name), from byte off of
#     it, into a from byte start: the machine asks its bytes in order, so
#     the input is read on where the last read stopped; a comes back with
#     the count read, below n only at the input's end (AData).
#   QPut: a's n bytes from byte start, as the whole of file name (AArr).
#   QAppend: the same, appended to name ("/dev/stdout": the standard
#     output) (AArr).
#   QSay, QPrint: a line to stderr, stdout (AGo).
#   QDie: exit 1 with the line; QDone: exit 0.
type Req is Type:
  QArgs{}
  QEnv{name: String}
  QThreads{}
  QSize{name: String}
  QFill{name: String, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QFillIn{name: String, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QPut{name: String, a: Array<U32>, start: U32, n: U32}
  QAppend{name: String, a: Array<U32>, start: U32, n: U32}
  QSay{line: String}
  QPrint{line: String}
  QDie{line: String}
  QDone{}

type Ans is Type:
  AGo{}
  AArgs{args: List<String>}
  AEnv{r: Result<&1, &1, U32 & String, String>}
  ANum{n: U32}
  ASize{n: U64.U64}
  AData{r: Array<U32> & U32}
  AArr{a: Array<U32>}

# a create's settings: out is the archive's path, payload a batch's bytes
type Cfg is Data:
  Cfg{gz: Bool, verbose: Bool, out: String, level: U32, depth: U32, cap: U32, payload: U32}

def cfg_gz(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      gz

def cfg_verbose(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      verbose

def cfg_out(+c: Cfg) -> String:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      out

def cfg_level(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      level

def cfg_depth(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      depth

def cfg_cap(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      cap

def cfg_payload(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      payload

# what follows a gzip batch's parts: the trailer (the last batch), or the
# next batch, seeded with the carried dictionary words
type After is Type:
  KTrailer{crc: U32, total: U32}
  KNext{src: Ustar.Gsrc, dict: Array<U32>, crc: U32, total: U32}

# A pax or GNU header read as a stream (see "Pax and GNU headers" below):
# what is being read: a header (MHead), data skipped (MSkip: a 'g' or 'K'
# header's, or a malformed record's rest), a pax record's length (MLen),
# key (MKey), a path= value (MPath), a size= value (MSize), another
# value, skipped (MVal), or a GNU long name (MName)
type Md is Data:
  MHead{}
  MSkip{}
  MLen{}
  MKey{}
  MPath{}
  MSize{}
  MVal{}
  MName{}

# The read's state: left of the header's data bytes, then pad bytes of
# padding; rl the record's bytes left (in MLen: its length so far, dg
# digits of it; in MSize, dg the value's digits); key the key so far,
# reversed (at most 5 bytes); path the name so far, reversed, pl its bytes,
# hp whether a name is set; size and hs the same for a size; err a reason
# to stop (0 none, 1 a name past 65536 bytes, 2 a bad size= value)
type Mx is Data:
  Mx{md: Md, left: U64.U64, pad: U32, rl: U64.U64, dg: U32, key: String, path: String, pl: U32, hp: Bool, size: U64.U64, hs: Bool, err: U32}

# Streaming extract and list: what the walk wants next, at offsets in the
# window (its first byte is 0): a header at t (WHead); the rest of a
# member's data, left bytes from t appended to name, the next header pad
# bytes after them (WData); the same, skipped (WSkip); the archive's end
# (WEnd: gzip'd input is read on to its end, every member checked); or a
# pax or GNU header's read at t (WMeta)
type Want is Type:
  WHead{t: U32}
  WData{name: String, left: U64.U64, t: U32, pad: U32}
  WSkip{left: U64.U64, t: U32, pad: U32}
  WEnd{}
  WMeta{m: Mx, t: U32}

# where the window's bytes come from: a file of size bytes (the window
# holds n bytes of it from its byte base), the standard input (n bytes
# from its byte base; eof: a read came back short), or gzip-frame's
# source over the file path (its output window holds n bytes; eof: every
# member is read and checked)
type Src is Type:
  CFile{n: U32, base: U64.U64, size: U64.U64, path: String}
  CIn{n: U32, base: U64.U64, eof: Bool, path: String}
  CGz{s: Rr.Gs, n: U32, eof: Bool, path: String}

# The state between a request and its answer. dict is the bytes of
# dictionary at the head of the batch, crc the CRC of the payload so far
# and total its size (mod 2^32, as gzip's ISIZE); fuel bounds a batch's
# fill (as Ustar's fill); a walk's fuel is f (looks until its next
# yield) and o (yields left).
type St is Type:
  SArgs{}
  SEnv{}
  SThreads{names: List<&2, String>, gz: Bool, verbose: Bool, out: String, level: U32}
  SMan{name: String, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SManSay{rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SCreated{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SHead{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SFillW{fuel: Nat, more: Bool, src: Ustar.Gsrc, cap: U32, pos: U32, dict: U32, crc: U32, total: U32, cfg: Cfg}
  SPlainW{src: Ustar.Gsrc, done: Bool, cfg: Cfg}
  SParts{parts: List<&1, Words.Sink>, k: After, cfg: Cfg}
  SXIn{gz: Bool, extract: Bool, verbose: Bool}
  SWalk{fuel: Nat, a: Array<U32>, off: U32, size: U64.U64, n: U32, extract: Bool, verbose: Bool}
  SXSay{fuel: Nat, a: Array<U32>, name: String, off: U32, size: U64.U64, n: U32, extract: Bool, verbose: Bool}
  SXPut{fuel: Nat, off: U32, size: U64.U64, n: U32, extract: Bool, verbose: Bool}
  SLSize{path: String}
  SLFirst{path: String, n: U64.U64, got: U32}
  SLNext{o: U64.U64, off: U64.U64, path: String, n: U64.U64}
  SLHdr{o: U64.U64, off: U64.U64, path: String, n: U64.U64, got: U32}
  SXSize{gz: Bool, extract: Bool, verbose: Bool, path: String}
  SXFirst{gz: Bool, extract: Bool, verbose: Bool, path: String, size: U64.U64, k: U32}
  SOIn{st: St, src: Src, f: Nat, o: U64.U64}
  SOArr{w: Want, src: Src, f: Nat, o: U64.U64, extract: Bool, verbose: Bool}
  SOIn2{w: Want, base: U64.U64, keep: U32, want: U32, path: String, f: Nat, o: U64.U64, extract: Bool, verbose: Bool}
  SOFeed{w: Want, s: Rr.Gs, start: U32, k: U32, path: String, f: Nat, o: U64.U64, extract: Bool, verbose: Bool}
  SOFeedIn{w: Want, s: Rr.Gs, off: U64.U64, start: U32, k: U32, path: String, f: Nat, o: U64.U64, extract: Bool, verbose: Bool}
  SOYield{w: Want, s: Rr.Gs, path: String, f: Nat, o: U64.U64, extract: Bool, verbose: Bool}
  SOWin{w: Want, a: Array<U32>, src: Src, o: U64.U64, extract: Bool, verbose: Bool}
  SORd{w: Want, q: Rr.Gq, path: String, o: U64.U64, extract: Bool, verbose: Bool}
  SEnd{}
  SDie{}

type Go is Type:
  Go{q: Req, st: St}

def finish() -> Go:
  Go{QDone{}, SEnd{}}

def die(+line: String) -> Go:
  Go{QDie{line}, SDie{}}

def usage() -> Go:
  die("usage: tar -{c|x|t}[zv0-9]f FILE [files..]")

# Create
# ------

# A batch's fill: the stream into ob up to limit bytes. It stops at the
# first member data (FNeed: a fill request, then the rest of the fill), or
# when the batch is full or the stream done (FFull). A header is written
# whole, so a pad goes on only when the header after it fits: the batch
# never passes limit. (When every batch so far ended on its size, headers
# sit at multiples of 512 past dict, as limit does, so this is the same
# test; a batch ended by its fuel mid-member shifts them.)
type Fs is Type:
  FNeed{fuel: Nat, more: Bool, src: Ustar.Gsrc, name: String, at: U64.U64, a: Array<U32>, start: U32, n: U32, cap: U32, pos: U32}
  FFull{bt: Ustar.Bt}

# A member's head goes in whole when it fits before limit (a pax head may
# not, though 512 bytes do); else the batch ends before it.
def head_src(fits: Bool, +nm: String, +sz: U64.U64, rest: List<&1, Ustar.Tm>) -> Ustar.Gsrc:
  match fits:
    case True{}:
      Ustar.GData{nm, sz, U64.zero(), rest}
    case False{}:
      Ustar.GFiles{Ustar.Tm{nm, sz} <> rest}

def head_put(fits: Bool, +nm: String, +sz: U64.U64, ob: Words.Sink) -> Words.Sink:
  match fits:
    case True{}:
      Words.put_str(Ustar.entry_head(nm, sz), ob)
    case False{}:
      ob

def fill_go(fuel: Nat, more: Bool, src: Ustar.Gsrc, ob: Words.Sink, +limit: U32) -> Fs:
  match fuel, more, src, ob:
    case f, m, Ustar.GDone{}, out:
      FFull{Ustar.Bt{Ustar.GDone{}, out, True{}}}
    case f, False{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 0n, True{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 1n+p, True{}, Ustar.GFiles{Nil{}}, out:
      fill_go(p, True{}, Ustar.GZero{1024}, out, limit)
    case 1n+p, True{}, Ustar.GFiles{Con{Ustar.Tm{name, size}, rest}}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +pp = pos
      +next = (pp + Ustar.entry_len(nm, sz) : U32)
      +fits = U32.is_le(next, limit)
      fill_go(p, Bool.and(fits, U32.is_lt(next, limit)), head_src(fits, nm, sz, rest), head_put(fits, nm, sz, Words.Sink{a, cap, pp}), limit)
    case 1n+p, True{}, Ustar.GData{name, size, at, rest}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +aa = at
      +pp = pos
      +take = U64.clamp(U64.sub(sz, aa), (limit - pp : U32))
      +next_at = U64.add_u32(aa, take)
      +next_pos = (pp + take : U32)
      FNeed{p, U32.is_lt(next_pos, limit), Ustar.gs_data_next(nm, sz, next_at, rest, U64.eq(next_at, sz)), nm, aa, a, pp, take, cap, next_pos}
    case 1n+p, True{}, Ustar.GPad{rest, left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_le((next_pos + 512 : U32), limit), Ustar.gs_pad_next(rest, next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)
    case 1n+p, True{}, Ustar.GZero{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_lt(next_pos, limit), Ustar.gs_zero_next(next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)

# the first of a gzip batch's parts (an empty write if there is none)
def emit_first(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts:
    case Nil{}:
      Go{QAppend{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SParts{[], k, cfg}}
    case Con{Words.Sink{a, cap, pos}, t}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, k, cfg}}

def batch_carry(g: Gc, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +total: U32, +cfg: Cfg) -> Go:
  match g:
    case Gc{a, dw}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), False{}), []), KNext{src, dw, crc, total}, cfg)

# the last batch compresses as final; another first carries its last
# 32 KiB, then compresses
def batch_fin(done: Bool, a: Array<U32>, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), True{}), []), KTrailer{crc, total}, cfg)
    case False{}:
      batch_carry(carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, crc, dd, nn, total, cfg)

def batch_gz(r: Array<U32> & U32, src: Ustar.Gsrc, done: Bool, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  (a, crc) = r
  batch_fin(done, a, src, crc, dd, nn, pp, total, cfg)

# a full batch: plain, it is the output; gzip'd, its payload (after dd
# bytes of dictionary) is checked and compressed
def batch_mode(gz: Bool, bt: Ustar.Bt, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match gz, bt:
    case False{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SPlainW{src, done, cfg}}
    case True{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      +pp = pos
      +nn = (pp - dict : U32)
      batch_gz(Crc32.fast(a, dict, nn, crc), src, done, dict, nn, pp, (total + nn : U32), cfg)

def fill_next(fs: Fs, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match fs:
    case FNeed{fuel, more, src, name, at, a, start, n, cap, pos}:
      Go{QFill{name, at, a, start, n}, SFillW{fuel, more, src, cap, pos, dict, crc, total, cfg}}
    case FFull{bt}:
      batch_mode(cfg_gz(cfg), bt, dict, crc, total, cfg)

def fill_start(src: Ustar.Gsrc, ob: Words.Sink, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  fill_next(fill_go(16384n, True{}, src, ob, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)

def trailer_go(ob: Words.Sink, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SEnd{}}

def seed_go(r: Array<U32> & Array<U32>, src: Ustar.Gsrc, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  (dw, dst) = r
  fill_start(src, Words.Sink{dst, cfg_cap(cfg), 32768}, 32768, crc, total, cfg)

# the next part; after the last, the trailer or the next batch
def parts_next(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts, k:
    case Con{Words.Sink{a, cap, pos}, t}, kk:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, kk, cfg}}
    case Nil{}, KTrailer{crc, total}:
      trailer_go(Gzip.trailer(Words.sink_new(), crc, total), cfg)
    case Nil{}, KNext{src, dw, crc, total}:
      seed_go(gc_pair(carry_copy(dw, 0, Array.new(U32, U32.to_nat(cfg_depth(cfg)), 0))), src, crc, total, cfg)

def plain_next(done: Bool, src: Ustar.Gsrc, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      finish()
    case False{}:
      fill_start(src, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def first_batch(members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  fill_start(Ustar.GFiles{members}, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def head_go(ob: Words.Sink, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SHead{members, cfg}}

# the archive's body: the gzip header first, if gzip'd
def begin_body(gz: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match gz:
    case True{}:
      head_go(Gzip.header(Words.sink_new(), cfg_level(cfg)), members, cfg)
    case False{}:
      first_batch(members, cfg)

# the output starts empty (the standard output is left as it is)
def begin(stdout: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match stdout:
    case True{}:
      begin_body(cfg_gz(cfg), members, cfg)
    case False{}:
      Go{QPut{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SCreated{members, cfg}}

# The check
# ---------
# Before anything is written, the manifest is checked: tar c dies (as for
# a missing file) on what it cannot archive faithfully. Each name must be
# safe (name_ok), at most 4096 bytes and named once, and the whole archive
# at most 2^62 bytes (so that no 64-bit count wraps, gzip'd or not; a
# POSIX file holds at most 2^63 - 1 bytes anyway).

# Names on extract: leading '/'s are dropped, and a name that is then
# empty or has a ".." component is not written (as bsdtar does), so every
# file written has a relative path inside the current directory.

# s without its leading '/'s; slash says whether s starts with one
def clean(s: String, slash: Bool) -> String:
  match s, slash:
    case SCon{h, t}, True{}:
      +t2 = t
      clean(t2, Ustar.head_is(t2, 47))
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

# the scan for a ".." component: 0 at a component's start, 1 after a "."
# there, 2 after "..", 3 inside any other component, 4 once one was seen
def dd_step(+st: U32, +c: U32) -> U32:
  pick(U32.is_eq(st, 4), 4, pick(U32.is_eq(c, 47), pick(U32.is_eq(st, 2), 4, 0), pick(U32.is_eq(c, 46), pick(U32.is_lt(st, 2), (st + 1 : U32), 3), 3)))

def dotdot(s: String, +st: U32) -> Bool:
  match s:
    case SNil{}:
      U32.is_eq(st, 2) || U32.is_eq(st, 4)
    case SCon{Chr{c}, t}:
      dotdot(t, dd_step(st, c))

def unsafe(+s: String) -> Bool:
  String.eq(s, "") || dotdot(s, 0)

# a name tar c takes: relative, not empty, no ".." component
def name_ok(+s: String) -> Bool:
  Bool.not(Ustar.head_is(s, 47)) && Bool.not(unsafe(s))

# whether s has at most n bytes
def fits(n: Nat, s: String) -> Bool:
  match n, s:
    case k, SNil{}:
      True{}
    case 0n, SCon{h, t}:
      False{}
    case 1n+p, SCon{h, t}:
      fits(p, t)

# whether s starts with gzip's magic 1f 8b
def magic(s: String) -> Bool:
  match s:
    case SCon{Chr{a}, SCon{Chr{b}, t}}:
      U32.is_eq(a, 31) && U32.is_eq(b, 139)
    case _:
      False{}

# a member the archive holds faithfully: a safe name (name_ok) of at most
# 4096 bytes (a longer name goes in a pax header); any size
def tm_ok(+name: String) -> Bool:
  Bool.and(name_ok(name), fits(4096n, name))

# 2^62, the largest archive tar c writes
def arch_cap() -> U64.U64:
  U64.U64{1073741824, 0}

# the bytes a member takes in the archive (its head, the data, its pad)
def member_cost(+name: String, +size: U64.U64) -> U64.U64:
  U64.add_u32(U64.add_u32(size, Ustar.entry_len(name, size)), Ustar.padding(size))

# the members' bytes so far, saturated at 2^62 + 1, so the count never
# wraps (a name is at most 4096 bytes here, its head at most 6144)
def tot_add(+tot: U64.U64, +name: String, +size: U64.U64) -> U64.U64:
  Bool.pick(U64.U64, Bool.or(U64.lt(arch_cap(), tot), U64.lt(arch_cap(), size)), U64.add_u32(arch_cap(), 1), U64.add(tot, member_cost(name, size)))

# room for an archive whose members take tot bytes: with its two zero
# blocks, at most 2^62 bytes (tot itself at most 2^62 too, so that the sum
# cannot wrap)
def room(+tot: U64.U64) -> Bool:
  Bool.and(U64.le(tot, arch_cap()), U64.le(U64.add_u32(tot, 1024), arch_cap()))

# the manifest checked (ok), its members put back in order
type Ck is Type:
  Ck{ok: Bool, members: List<&1, Ustar.Tm>}

# the checked manifest (a first name with gzip's magic goes in a pax
# header, so the archive never starts with it)
def ck_first(ms: List<&1, Ustar.Tm>, ok: Bool) -> Ck:
  Ck{ok, ms}

# n is none of xs
def unseen(+n: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(Bool.not(String.eq(n, x)), unseen(n, t))

# acc (the manifest, latest first) reversed onto ms, each member checked
# (and its name none of the later ones, seen), and the archive (the
# members and two zero blocks) at most 2^62 bytes
def ck_go(acc: List<&1, Ustar.Tm>, ms: List<&1, Ustar.Tm>, +seen: List<&2, String>, +tot: U64.U64, ok: Bool) -> Ck:
  match acc:
    case Nil{}:
      ck_first(ms, Bool.and(ok, room(tot)))
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      +sz = size
      ck_go(t, Ustar.Tm{nm, sz} <> ms, nm <> seen, tot_add(tot, nm, sz), Bool.and(Bool.and(tm_ok(nm), unseen(nm, seen)), ok))

# what is wrong with the manifest, for the message tar c dies with
def why_go(ms: List<&1, Ustar.Tm>, +seen: List<&2, String>, +tot: U64.U64) -> String:
  match ms:
    case Nil{}:
      pick_s(room(tot), "tar: internal: the manifest checks", "tar: the archive would be larger than 2^62 bytes")
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      +sz = size
      pick_s(name_ok(nm), pick_s(fits(4096n, nm), pick_s(unseen(nm, seen), why_go(t, nm <> seen, tot_add(tot, nm, sz)), "tar: " ++ nm ++ ": named twice"), "tar: " ++ nm ++ ": name longer than 4096 bytes"), "tar: " ++ nm ++ ": unsafe name (absolute, empty, or with a .. component)")

def why(ms: List<&1, Ustar.Tm>) -> String:
  match ms:
    case Nil{}:
      why_go([], [], U64.zero())
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      why_go(Ustar.Tm{nm, size} <> t, [], U64.zero())

def man_go(ok: Bool, ms: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match ok:
    case True{}:
      begin(String.eq(cfg_out(cfg), "/dev/stdout"), ms, cfg)
    case False{}:
      die(why(ms))

def man_end(c: Ck, +cfg: Cfg) -> Go:
  match c:
    case Ck{ok, ms}:
      man_go(ok, ms, cfg)

# the manifest: each name's size, in order, before any output
def man_next(names: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match names:
    case Nil{}:
      man_end(ck_go(acc, [], [], U64.zero(), True{}), cfg)
    case Con{h, t}:
      +name = h
      Go{QSize{name}, SMan{name, t, acc, cfg}}

def man_got(verbose: Bool, +name: String, +size: U64.U64, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match verbose:
    case True{}:
      Go{QSay{"a " ++ name}, SManSay{rest, Ustar.Tm{name, size} <> acc, cfg}}
    case False{}:
      man_next(rest, Ustar.Tm{name, size} <> acc, cfg)

def create_cfg(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32, +threads: U32) -> Go:
  +chunks = batch_chunk_budget(threads)
  +depth = batch_depth(chunks)
  man_next(names, [], Cfg{gz, verbose, out, level, depth, batch_cap(depth), (chunks * 253952 : U32)})

# tar c into out (a path; "/dev/stdout" for the standard output)
def create_start(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32) -> Go:
  Go{QThreads{}, SThreads{names, gz, verbose, out, level}}

# Extract and list
# ----------------

def walk_put(bad: Bool, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +raw: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match bad, verbose:
    case True{}, v:
      Go{QSay{"tar: skipping unsafe name " ++ raw}, SWalk{p, a, off, size, n, True{}, v}}
    case False{}, True{}:
      Go{QSay{"x " ++ name}, SXSay{p, a, name, off, size, n, True{}, True{}}}
    case False{}, False{}:
      Go{QPut{name, a, (off + 512 : U32), 0}, SXPut{p, off, size, n, True{}, False{}}}

# a member: listed, or (extract) written if it is a regular file ('0' or
# NUL) with a safe name, else skipped with a message. (A put's byte count
# is cut's: the window may hold only part of the data.)
def walk_emit(extract: Bool, reg: Bool, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match extract, reg, verbose:
    case False{}, r, v:
      Go{QPrint{name}, SWalk{p, a, off, size, n, False{}, v}}
    case True{}, False{}, v:
      Go{QSay{"tar: skipping " ++ name ++ " (not a regular file)"}, SWalk{p, a, off, size, n, True{}, v}}
    case True{}, True{}, v:
      +c = clean(name, Ustar.head_is(name, 47))
      walk_put(unsafe(c), v, p, a, c, name, size, off, n)

# a header with a bad checksum stops the walk there
def walk_sum(bad: Bool, extract: Bool, reg: Bool, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match bad:
    case True{}:
      die("tar: header checksum error")
    case False{}:
      walk_emit(extract, reg, verbose, p, a, name, size, off, n)

def walk_live(end: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +extract: Bool, +verbose: Bool) -> Go:
  match end:
    case True{}:
      finish()
    case False{}:
      walk_sum(U32.is_eq(kind, Ustar.bad_kind()), extract, U32.is_eq(kind, 48) || U32.is_eq(kind, 0), verbose, p, a, name, size, off, n)

# each member of the archive (n bytes of a) from the header h on
def walk_next(fuel: Nat, h: Ustar.Hdr, +n: U32, +extract: Bool, +verbose: Bool) -> Go:
  match fuel, h:
    case 0n, k:
      finish()
    case 1n+p, Ustar.Hdr{a, name, size, kind, off, end}:
      walk_live(end, p, a, name, size, kind, off, n, extract, verbose)

# Streaming
# ---------
# tar x and tar t read the archive through a window: a file's bytes,
# filled in 1 MiB at a time; the standard input's, read on in order; or
# the output window of gzip-frame's one-pass reader (reader.bend), which
# decodes every member as the walk takes its bytes and checks each against
# its trailer as it ends. Offsets in the window are U32s (its first byte
# is 0); offsets in the input and sizes are U64s, any size below 2^64. A
# header is read once the window holds it whole (with its pax records)
# and decided by walk_next; a member's data is written as far as the
# window holds it (QPut), the rest appended window by window (QAppend).
# Damage is found as the input is read: tar dies with its message, and
# the files written before it stay.
#
# Fuel: every look at the window spends a unit of a Nat fuel of at most
# xinner(o) = 2^20; when it is spent, the walk asks a yield (QThreads) and
# goes on with xinner(o) more, spending a unit of a U64 count o, set to the
# input's size at the start (so (size + 1) 2^20 looks in all, and no Nat
# past 2^20 at run time). A run ends.

# 2^d v
def pow2v(d: Nat, +v: Nat) -> Nat:
  match d:
    case 0n:
      v
    case 1n+p:
      Nat.double(pow2v(p, v))

# the looks between two yields, 2^20 (it takes the yields' count o apart
# only so that a proof, o unknown, keeps it folded)
def xinner(o: U64.U64) -> Nat:
  match o:
    case U64.U64{hi, lo}:
      pow2v(20n, 1n)

# 2^64 - 1: the yields of a walk of the standard input (its size unknown)
def u64_max() -> U64.U64:
  U64.U64{4294967295, 4294967295}

# a window's bytes: 2^18 words, less 16 bytes
def wcap() -> U32:
  1048560

def umin(+a: U32, +b: U32) -> U32:
  pick(U32.is_lt(a, b), a, b)

# the room in a window of n bytes from t on
def room_at(+t: U32, +n: U32) -> U32:
  pick(U32.is_lt(t, n), (n - t : U32), 0)

# What the walk does next: a request (AcGo), look at the window (AcWin), or
# see where the gzip reader stopped (AcRd)
type Act is Type:
  AcGo{g: Go}
  AcWin{w: Want, a: Array<U32>, src: Src}
  AcRd{w: Want, q: Rr.Gq, path: String}

# the want with the window's first s bytes dropped
def w_shift(w: Want, +s: U32) -> Want:
  match w:
    case WHead{t}:
      WHead{(t - s : U32)}
    case WData{name, left, t, pad}:
      WData{name, left, (t - s : U32), pad}
    case WSkip{left, t, pad}:
      WSkip{left, (t - s : U32), pad}
    case WEnd{}:
      WEnd{}
    case WMeta{m, t}:
      WMeta{m, (t - s : U32)}

# the window's byte count, and whether it reaches the input's end
def src_win(src: Src) -> Src & U32 & Bool:
  match src:
    case CFile{n, base, size, path}:
      +nn = n
      +b = base
      +sz = size
      (CFile{nn, b, sz, path}, nn, U64.le(U64.sub(sz, b), U64.from_u32(nn)))
    case CIn{n, base, eof, path}:
      +nn = n
      +e = eof
      (CIn{nn, base, e, path}, nn, e)
    case CGz{s, n, eof, path}:
      +nn = n
      +e = eof
      (CGz{s, nn, e, path}, nn, e)

# words [q, q + n) of a moved to [k, k + n) (k <= q: in place, upwards)
def sl_set(r: Array<U32> & U32, +k: U32) -> Array<U32>:
  (a, v) = r
  Array.set(U32, a, k, v)

def sl_loop(n: Nat, a: Array<U32>, +q: U32, +k: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      sl_loop(p, sl_set(Array.get(U32, a, (q + k : U32)), k), q, (k + 1 : U32))

# The window refilled, its bytes before s (at most the want's offset)
# dropped: a file's window is filled anew from its byte base + s (at most
# the file's end); the standard input's keeps its bytes from s on (s made
# a multiple of 4) and reads on after them; the gzip source's window
# slides (keeping 32 KiB of history, so it may drop less: Rr.drop_for)
# and decodes on.
def refill(f: Nat, +o: U64.U64, w: Want, +s: U32, a: Array<U32>, src: Src, +x: Bool, +v: Bool) -> Act:
  match src:
    case CFile{n, base, size, path}:
      +b = base
      +sz = size
      +p = path
      +ss = U64.clamp(U64.sub(sz, b), s)
      +b2 = U64.add_u32(b, ss)
      +k = U64.clamp(U64.sub(sz, b2), wcap())
      AcGo{Go{QFill{p, b2, a, 0, k}, SOArr{w_shift(w, ss), CFile{k, b2, sz, p}, f, o, x, v}}}
    case CIn{n, base, eof, path}:
      +nn = n
      +b = base
      +p = path
      +ss = (umin(s, nn) .&. 4294967292 : U32)
      +keep = (nn - ss : U32)
      +want = (wcap() - keep : U32)
      AcGo{Go{QFillIn{p, U64.add_u32(b, nn), sl_loop(U32.to_nat(((keep + 3 : U32) >> 2n : U32)), a, (ss >> 2n : U32), 0), keep, want}, SOIn2{w_shift(w, ss), U64.add_u32(b, ss), keep, want, p, f, o, x, v}}}
    case CGz{gs, n, eof, path}:
      +ss = Rr.drop_for(n, s)
      AcRd{w_shift(w, ss), Rr.gs_next(a, gs, ss), path}

# damage the gzip source met, as tar reports it
def gz_msg(st: Rr.Rs) -> String:
  match st:
    case Rr.RBadCrc{}:
      "tar: gzip CRC mismatch"
    case Rr.RBadSize{}:
      "tar: gzip length mismatch"
    case _:
      "tar: bad gzip data (not gzip, damaged or truncated)"

# the gzip source's input filled: from a file at off, or the standard
# input read on in order (it may end short: then its size is known)
def gz_fill(seq: Bool, w: Want, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +path: String, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match seq:
    case True{}:
      AcGo{Go{QFillIn{path, off, a, start, k}, SOFeedIn{w, s, off, start, k, path, f, o, x, v}}}
    case False{}:
      AcGo{Go{QFill{path, off, a, start, k}, SOFeed{w, s, start, k, path, f, o, x, v}}}

# what the gzip source asks: look at its window, a fill of its input
# window from the file, a yield (the reader's fuel spent: answered, it goes
# on), or damage (a CRC32 or ISIZE that disagrees, or bytes that are not
# gzip)
def rd_step(f: Nat, +o: U64.U64, w: Want, q: Rr.Gq, +path: String, +x: Bool, +v: Bool) -> Act:
  match q:
    case Rr.GWin{a, n, eof, s}:
      AcWin{w, a, CGz{s, n, eof, path}}
    case Rr.GFill{a, +off, +start, +k, s}:
      gz_fill(String.eq(path, "/dev/stdin"), w, a, off, start, k, s, path, f, o, x, v)
    case Rr.GYield{s}:
      AcGo{Go{QThreads{}, SOYield{w, s, path, f, o, x, v}}}
    case Rr.GBad{st}:
      AcGo{die(gz_msg(st))}

# the standard input ended short after off + got bytes: the source told
# its size
def gs_sized(short: Bool, s: Rr.Gs, +size: U64.U64) -> Rr.Gs:
  match short:
    case True{}:
      match s:
        case Rr.Gs{r, g}:
          match g:
            case Rr.Gi{inb, sz, cin}:
              Rr.Gs{r, Rr.Gi{inb, size, cin}}
    case False{}:
      s

# walk_next's put of a whole member cut to the bytes the window holds; the
# rest is appended as the window moves on
def cut(q: Req, +off: U32, +size: U64.U64, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Go:
  match q:
    case QPut{name, a, start, sz}:
      +nm = name
      +s0 = start
      +m = U64.clamp(size, room_at(s0, n))
      Go{QPut{nm, a, s0, m}, SOArr{WData{nm, U64.sub_u32(size, m), (s0 + m : U32), Ustar.padding(size)}, src, f, o, x, v}}
    case _:
      die("tar: internal: a put expected")

# walk_next's request, the walk's state kept for its answer
def wrap(g: Go, src: Src, f: Nat, +o: U64.U64) -> Go:
  match g:
    case Go{q, SXPut{p, off, size, n, x, v}}:
      cut(q, off, size, n, src, f, o, x, v)
    case Go{q, SWalk{p, a, off, size, n, x, v}}:
      Go{q, SOIn{SWalk{p, a, off, size, n, x, v}, src, f, o}}
    case Go{q, SXSay{p, a, name, off, size, n, x, v}}:
      Go{q, SOIn{SXSay{p, a, name, off, size, n, x, v}, src, f, o}}
    case Go{q, st}:
      Go{q, st}

# Pax and GNU headers
# -------------------
# A pax header ('x': records "LEN key=value\n"; 'g': global records) or a
# GNU one ('L': the next member's long name; 'K': a long link name) that
# Ustar.header_at_x does not resolve in the window (more_kind: its data
# and the member after it are not in the window whole), or leaves to its
# caller ('L', 'K'), is read here as a stream, window by window, from its
# header on: the records tar does not use and the 'g' and 'K' data are
# skipped as they pass, a path= value or an 'L' name is kept (at most
# 65536 bytes: a longer one stops tar with a message), a size= value read;
# then the member's header is read and walked under them.

# kinds read here (more_kind, x, g, L, K)
def meta_kind(+k: U32) -> Bool:
  U32.is_eq(k, Ustar.more_kind()) || U32.is_eq(k, 120) || U32.is_eq(k, 103) || U32.is_eq(k, 76) || U32.is_eq(k, 75)

def mx_new() -> Mx:
  Mx{MHead{}, U64.zero(), 0, U64.zero(), 0, "", "", 0, False{}, U64.zero(), False{}, 0}

def dig10(+c: U32) -> Bool:
  (c >= 48 : U32) && (c <= 57 : U32)

# 10 v + d (no wrap: v has at most 18 digits)
def mul10(+v: U64.U64, +d: U32) -> U64.U64:
  +x2 = U64.add(v, v)
  +x4 = U64.add(x2, x2)
  +x8 = U64.add(x4, x4)
  U64.add_u32(U64.add(x8, x2), d)

# the read's fields
def mx_md_of(+m: Mx) -> Md:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      md

def mx_left(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      left

def mx_rl(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      rl

def mx_dg(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      dg

def mx_key(+m: Mx) -> String:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      key

def mx_path(+m: Mx) -> String:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      path

def mx_pl(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      pl

def mx_size(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      size

def mx_err(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      err

# the read in mode md with l data bytes left (the rest kept)
def mx_md(+m: Mx, +md: Md, +l: U64.U64) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      Mx{md, l, pad, rl, dg, key, path, pl, hp, size, hs, err}

# the same, its record fields set
def mx_r(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +d: U32, +k: String) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      Mx{md, l, pad, r, d, k, path, pl, hp, size, hs, err}

# the same, its name set
def mx_p(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +p: String, +n: U32, +h: Bool) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      Mx{md, l, pad, r, dg, key, p, n, h, size, hs, err}

# the same, its size set
def mx_z(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +d: U32, +z: U64.U64, +h: Bool) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      Mx{md, l, pad, r, d, key, path, pl, hp, z, h, err}

def mx_fail(+m: Mx, +e: U32) -> Mx:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      Mx{MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, e}

# the next record: its length's digits
def mx_rec(+m: Mx, +l: U64.U64) -> Mx:
  mx_r(m, MLen{}, l, U64.zero(), 0, "")

# MLen: a digit (at most 18 of them; more: malformed, the rest skipped)
def mx_ldig(ok: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match ok:
    case True{}:
      mx_r(m, MLen{}, l, mul10(mx_rl(m), (c - 48 : U32)), (mx_dg(m) + 1 : U32), "")
    case False{}:
      mx_md(m, MSkip{}, l)

# MLen: the space after the digits: the key starts, with the record's
# bytes left r (at least "k=\n", and within the data); else malformed
def mx_lsp(bad: Bool, +r: U64.U64, +m: Mx, +l: U64.U64) -> Mx:
  match bad:
    case False{}:
      mx_r(m, MKey{}, l, r, mx_dg(m), "")
    case True{}:
      mx_md(m, MSkip{}, l)

def mx_len(d: Bool, sp: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match d, sp:
    case True{}, s:
      mx_ldig(U32.is_lt(mx_dg(m), 18), c, m, l)
    case False{}, True{}:
      +dg = mx_dg(m)
      +rl = mx_rl(m)
      +r = U64.sub_u32(rl, (dg + 1 : U32))
      mx_lsp(U32.is_eq(dg, 0) || U64.lt(rl, U64.from_u32((dg + 4 : U32))) || U64.lt(l, r), r, m, l)
    case False{}, False{}:
      mx_md(m, MSkip{}, l)

# MKey: '=' ends the key; the value, r bytes with its newline, follows:
# path= (a value of at most 65536 bytes), size=, or another, skipped
def mx_val(p: Bool, z: Bool, long: Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match p, z, long:
    case True{}, k, True{}:
      mx_fail(m, 1)
    case True{}, k, False{}:
      mx_p(m, MPath{}, l, r, "", 0, False{})
    case False{}, True{}, k:
      mx_z(m, MSize{}, l, r, 0, U64.zero(), False{})
    case False{}, False{}, k:
      mx_r(m, MVal{}, l, r, mx_dg(m), mx_key(m))

def mx_eq(empty: Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match empty:
    case True{}:
      mx_md(m, MSkip{}, l)
    case False{}:
      +k = mx_key(m)
      mx_val(String.eq(k, "htap"), String.eq(k, "ezis"), U64.lt(U64.from_u32(65537), r), m, l, r)

# MKey: a key byte (the record ending in its key: malformed)
def mx_kb(eq: Bool, end: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match eq, end:
    case True{}, e:
      mx_eq(e, m, l, r)
    case False{}, True{}:
      mx_md(m, MSkip{}, l)
    case False{}, False{}:
      +k = mx_key(m)
      mx_r(m, MKey{}, l, r, mx_dg(m), Ustar.pick_s(U32.is_lt(Ustar.slen(k, 0), 5), SCon{Chr{c}, k}, k))

# MPath: a value byte; the last (its newline) sets the name, an empty one
# deletes it
def mx_pb(end: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match end:
    case True{}:
      +n = mx_pl(m)
      mx_rec(mx_p(m, MPath{}, l, r, mx_path(m), n, Bool.not(U32.is_eq(n, 0))), l)
    case False{}:
      mx_p(m, MPath{}, l, r, SCon{Chr{c}, mx_path(m)}, (mx_pl(m) + 1 : U32), False{})

# MSize: a value byte: a decimal digit (past 2^64: a bad size); the last
# (its newline) sets the size, an empty one deletes it
def mx_sd(r2: U64.U64 & Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  (v, ov) = r2
  match ov:
    case True{}:
      mx_fail(m, 2)
    case False{}:
      mx_z(m, MSize{}, l, r, (mx_dg(m) + 1 : U32), v, False{})

def mx_sb(end: Bool, d: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match end, d:
    case True{}, k:
      +g = mx_dg(m)
      mx_rec(mx_z(m, MSize{}, l, r, g, mx_size(m), Bool.not(U32.is_eq(g, 0))), l)
    case False{}, True{}:
      mx_sd(Ustar.undec(SCon{Chr{c}, SNil{}}, mx_size(m), False{}, True{}), m, l, r)
    case False{}, False{}:
      mx_fail(m, 2)

# MName: an L name's byte; a NUL ends it (the rest is skipped)
def mx_nb(nul: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match nul:
    case True{}:
      mx_md(m, MSkip{}, l)
    case False{}:
      mx_p(m, MName{}, l, mx_rl(m), SCon{Chr{c}, mx_path(m)}, (mx_pl(m) + 1 : U32), True{})

def mx_on(md: Md, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match md:
    case MLen{}:
      mx_len(dig10(c), U32.is_eq(c, 32), c, m, l)
    case MKey{}:
      mx_kb(U32.is_eq(c, 61), U64.is_zero(r), c, m, l, r)
    case MPath{}:
      mx_pb(U64.is_zero(r), c, m, l, r)
    case MSize{}:
      mx_sb(U64.is_zero(r), dig10(c), c, m, l, r)
    case MName{}:
      mx_nb(U32.is_eq(c, 0), c, m, l)
    case _:
      m

# one byte c of the data, read
def mx_byte(+m: Mx, +c: U32) -> Mx:
  mx_on(mx_md_of(m), c, m, U64.sub_u32(mx_left(m), 1), U64.sub_u32(mx_rl(m), 1))

# whether the read takes its next byte one at a time: a byte mode, data
# left, no error
def mx_bmode(md: Md, +on: Bool) -> Bool:
  match md:
    case MLen{}:
      on
    case MKey{}:
      on
    case MPath{}:
      on
    case MSize{}:
      on
    case MName{}:
      on
    case _:
      False{}

def mx_bytes(+m: Mx) -> Bool:
  mx_bmode(mx_md_of(m), Bool.not(U64.is_zero(mx_left(m))) && U32.is_eq(mx_err(m), 0))

# at most k bytes from t read one at a time
type Ms is Type:
  Ms{m: Mx, a: Array<U32>, go: Bool}

def ms_byte(r: Array<U32> & U32, +m: Mx) -> Ms:
  (a, c) = r
  +m2 = mx_byte(m, c)
  Ms{m2, a, mx_bytes(m2)}

def mx_scan(k: Nat, st: Ms, +t: U32) -> Ms & U32:
  match k, st:
    case 0n, s:
      (s, t)
    case 1n+p, Ms{m, a, go}:
      match go:
        case False{}:
          (Ms{m, a, False{}}, t)
        case True{}:
          mx_scan(p, ms_byte(Words.byte_at(a, t), m), (t + 1 : U32))

def mx_scanned(r: Ms & U32, src: Src) -> Act:
  (s, t) = r
  match s:
    case Ms{m, a, go}:
      AcWin{WMeta{m, t}, a, src}

# the member's header h under the read's name and size
def mt_member(+m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match m, h:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}:
      AcGo{wrap(walk_next(1n, Ustar.Hdr{a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, False{}}, n, x, v), src, f, o)}

# a header read in the stream: the end, another pax or GNU header (its
# data read from t + 512), or the member
def mt_kind(xh: Bool, sk: Bool, lh: Bool, +m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match xh, sk, lh, m, h:
    case True{}, s, l, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MLen{}, z, Ustar.padding(z), U64.zero(), 0, "", path, pl, hp, msize, hs, err}, (off + 512 : U32)}, a, src}
    case False{}, True{}, l, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MSkip{}, z, Ustar.padding(z), rl, dg, key, path, pl, hp, msize, hs, err}, (off + 512 : U32)}, a, src}
    case False{}, False{}, True{}, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MName{}, z, Ustar.padding(z), rl, dg, key, "", 0, True{}, msize, hs, Ustar.pick(U64.lt(U64.from_u32(65537), z), 1, 0)}, (off + 512 : U32)}, a, src}
    case False{}, False{}, False{}, r, hd:
      mt_member(r, hd, n, src, f, o, x, v)

def mt_hdr(+m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      match end:
        case True{}:
          AcWin{WEnd{}, a, src}
        case False{}:
          +k = kind
          mt_kind(U32.is_eq(k, 120), U32.is_eq(k, 103) || U32.is_eq(k, 75), U32.is_eq(k, 76), m, Ustar.Hdr{a, name, size, k, off, False{}}, n, src, f, o, x, v)

# MHead: the header at t, once the window holds 32 KiB past it (as
# hd_go), or at the input's end (short of 512 bytes there: the archive is
# cut); else the window refilled
def mt_head(far: Bool, eof: Bool, fits: Bool, +m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match far, eof, fits:
    case True{}, e, k:
      mt_hdr(m, Ustar.header_at(a, t, n), n, src, f, o, x, v)
    case False{}, True{}, True{}:
      mt_hdr(m, Ustar.header_at(a, t, n), n, src, f, o, x, v)
    case False{}, True{}, False{}:
      AcGo{die("tar: unexpected end of archive")}
    case False{}, False{}, k:
      refill(f, o, WMeta{m, t}, t, a, src, x, v)

# data left in the window (room bytes from t): skipped (MSkip, MVal: up
# to the record's end) or read a byte at a time
def mt_vadv(done: Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match done:
    case True{}:
      mx_rec(m, l)
    case False{}:
      mx_r(m, MVal{}, l, r, mx_dg(m), mx_key(m))

def mt_take(md: Md, +m: Mx, a: Array<U32>, src: Src, +t: U32, +room: U32) -> Act:
  match md:
    case MSkip{}:
      +k = U64.clamp(mx_left(m), room)
      AcWin{WMeta{mx_md(m, MSkip{}, U64.sub_u32(mx_left(m), k)), (t + k : U32)}, a, src}
    case MVal{}:
      +k = U64.clamp(mx_rl(m), room)
      +r2 = U64.sub_u32(mx_rl(m), k)
      AcWin{WMeta{mt_vadv(U64.is_zero(r2), m, U64.sub_u32(mx_left(m), k), r2), (t + k : U32)}, a, src}
    case _:
      mx_scanned(mx_scan(U32.to_nat(U64.clamp(mx_left(m), room)), Ms{m, a, True{}}, t), src)

# the header's data read (on to its padding and the next header), the
# window refilled, or the archive cut short
def mt_data(done: Bool, none: Bool, eof: Bool, +m: Mx, a: Array<U32>, src: Src, +t: U32, +room: U32, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match done, none, eof, m:
    case True{}, k1, k2, Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}:
      +p = pad
      AcWin{WMeta{Mx{MHead{}, left, p, rl, dg, key, path, pl, hp, size, hs, err}, (t + p : U32)}, a, src}
    case False{}, False{}, k2, r:
      mt_take(mx_md_of(r), r, a, src, t, room)
    case False{}, True{}, True{}, r:
      AcGo{die("tar: unexpected end of archive")}
    case False{}, True{}, False{}, r:
      refill(f, o, WMeta{r, t}, t, a, src, x, v)

def mt_err(e1: Bool, e2: Bool, md: Md, +m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, +room: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match e1, e2, md:
    case True{}, k, d:
      AcGo{die("tar: a name longer than 65536 bytes")}
    case False{}, True{}, d:
      AcGo{die("tar: bad pax size record")}
    case False{}, False{}, MHead{}:
      mt_head(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), eof, U32.is_lt(t, n) && U32.is_le(512, room), m, a, src, t, n, f, o, x, v)
    case False{}, False{}, d:
      mt_data(U64.is_zero(mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v)

# a look at the window in a pax or GNU header's read: stopped by an error,
# or on
def mt_go(+m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  +e = mx_err(m)
  mt_err(U32.is_eq(e, 1), U32.is_eq(e, 2), mx_md_of(m), m, a, src, t, n, room_at(t, n), eof, f, o, x, v)

# a member walk_next decides; a name past 65536 bytes (a pax path the
# window held whole) stops tar, as in a pax header's read
def hd_name(long: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match long:
    case True{}:
      AcGo{die("tar: a name longer than 65536 bytes")}
    case False{}:
      AcGo{wrap(walk_next(1n, Ustar.Hdr{a, name, size, kind, off, False{}}, n, x, v), src, f, o)}

# a member's header: a pax or GNU header read as a stream from its offset,
# or the member
def hd_kind(meta: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match meta:
    case True{}:
      AcWin{WMeta{mx_new(), off}, a, src}
    case False{}:
      hd_name(U32.is_lt(65536, Ustar.slen(name, 0)), a, name, size, kind, off, n, src, f, o, x, v)

# a header in the window: the archive's end, or a member walk_next decides
def hd_live(h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      match end:
        case True{}:
          AcWin{WEnd{}, a, src}
        case False{}:
          +k = kind
          hd_kind(meta_kind(k), a, name, size, k, off, n, src, f, o, x, v)

# a header read where the window holds 32 KiB past it: walked when it is
# the archive's end or the window holds its head whole; a head that runs
# past the window is read again after a refill when that moves it (t at
# least 32 KiB), else it is larger than the window
def hd_in(fits: Bool, far: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match fits, far:
    case True{}, k:
      hd_live(Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v)
    case False{}, True{}:
      refill(f, o, WHead{t}, t, a, src, x, v)
    case False{}, False{}:
      AcGo{die("tar: a header larger than the window")}

def hd_fit(h: Ustar.Hdr, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      +oo = off
      +e = end
      hd_in(e || (U32.is_lt(oo, 4294966784) && U32.is_le((oo + 512 : U32), n)), U32.is_le(32768, t), a, name, size, kind, oo, e, t, n, src, f, o, x, v)

# a header at t: read at the input's end, or where the window holds 32 KiB
# past it (every head tar c writes is shorter); else the window refilled
# (dropping at most t: the gzip source keeps 32 KiB of history anyway)
def hd_go(eof: Bool, room: Bool, a: Array<U32>, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match eof, room:
    case True{}, k:
      hd_live(Ustar.header_at_x(a, t, n), n, src, f, o, x, v)
    case False{}, True{}:
      hd_fit(Ustar.header_at_x(a, t, n), t, n, src, f, o, x, v)
    case False{}, False{}:
      refill(f, o, WHead{t}, t, a, src, x, v)

# data: done (the next header, after the pad), appended as far as the
# window holds it, cut short by the input's end, or the window refilled
def dt_go(done: Bool, none: Bool, eof: Bool, +name: String, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match done, none, eof:
    case True{}, k1, k2:
      AcWin{WHead{(t + pad : U32)}, a, src}
    case False{}, False{}, k2:
      AcGo{Go{QAppend{name, a, t, take}, SOArr{WData{name, U64.sub_u32(left, take), (t + take : U32), pad}, src, f, o, x, v}}}
    case False{}, True{}, True{}:
      AcGo{die("tar: unexpected end of archive")}
    case False{}, True{}, False{}:
      refill(f, o, WData{name, left, t, pad}, t, a, src, x, v)

# a member's data skipped (listed, or not written): the same, with no
# appends
def sk_go(done: Bool, none: Bool, eof: Bool, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match done, none, eof:
    case True{}, k1, k2:
      AcWin{WHead{(t + pad : U32)}, a, src}
    case False{}, False{}, k2:
      AcWin{WSkip{U64.sub_u32(left, take), (t + take : U32), pad}, a, src}
    case False{}, True{}, True{}:
      AcGo{die("tar: unexpected end of archive")}
    case False{}, True{}, False{}:
      refill(f, o, WSkip{left, t, pad}, t, a, src, x, v)

# the archive's end: gzip'd input is read on to its end (each member
# checked), a file's rest is not read
def end_src(a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match src:
    case CGz{s, n, eof, path}:
      +nn = n
      refill(f, o, WEnd{}, nn, a, CGz{s, nn, eof, path}, x, v)
    case _:
      AcGo{finish()}

def end_go(eof: Bool, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match eof:
    case True{}:
      AcGo{finish()}
    case False{}:
      end_src(a, src, f, o, x, v)

def win_want(w: Want, a: Array<U32>, src: Src, +n: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  match w:
    case WHead{t}:
      +tt = t
      hd_go(eof, U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32)), a, tt, n, src, f, o, x, v)
    case WData{name, left, t, pad}:
      +tt = t
      +l = left
      +take = U64.clamp(l, room_at(tt, n))
      dt_go(U64.is_zero(l), U32.is_eq(take, 0), eof, name, l, take, tt, pad, a, src, f, o, x, v)
    case WSkip{left, t, pad}:
      +tt = t
      +l = left
      +take = U64.clamp(l, room_at(tt, n))
      sk_go(U64.is_zero(l), U32.is_eq(take, 0), eof, l, take, tt, pad, a, src, f, o, x, v)
    case WEnd{}:
      end_go(eof, a, src, f, o, x, v)
    case WMeta{m, t}:
      mt_go(m, a, src, t, n, eof, f, o, x, v)

def win_go(r: Src & U32 & Bool, w: Want, a: Array<U32>, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Act:
  (src, n, eof) = r
  win_want(w, a, src, n, eof, f, o, x, v)

# the inner fuel spent: a yield, then xinner(o) more (one of o spent), or
# the step limit
def park_win(z: Bool, +o: U64.U64, w: Want, a: Array<U32>, src: Src, +x: Bool, +v: Bool) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      Go{QThreads{}, SOWin{w, a, src, U64.sub_u32(o, 1), x, v}}

def park_rd(z: Bool, +o: U64.U64, w: Want, q: Rr.Gq, +path: String, +x: Bool, +v: Bool) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      Go{QThreads{}, SORd{w, q, path, U64.sub_u32(o, 1), x, v}}

# the walk until its next request (or its inner fuel is spent)
def pl_go(f: Nat, +o: U64.U64, act: Act, +x: Bool, +v: Bool) -> Go:
  match f, act:
    case k, AcGo{g}:
      g
    case 0n, AcWin{w, a, src}:
      park_win(U64.is_zero(o), o, w, a, src, x, v)
    case 0n, AcRd{w, q, path}:
      park_rd(U64.is_zero(o), o, w, q, path, x, v)
    case 1n+(+p), AcWin{w, a, src}:
      pl_go(p, o, win_go(src_win(src), w, a, p, o, x, v), x, v)
    case 1n+(+p), AcRd{w, q, path}:
      pl_go(p, o, rd_step(p, o, w, q, path, x, v), x, v)

# a member's print or message answered: its data skipped, or the put
def so_in(st: St, src: Src, f: Nat, +o: U64.U64) -> Go:
  match st:
    case SWalk{p, a, off, size, n, x, v}:
      +xx = x
      +vv = v
      +sz = size
      pl_go(f, o, AcWin{WSkip{sz, (off + 512 : U32), Ustar.padding(sz)}, a, src}, xx, vv)
    case SXSay{p, a, name, off, size, n, x, v}:
      +oo = off
      cut(QPut{name, a, (oo + 512 : U32), 0}, oo, size, n, src, f, o, x, v)
    case s:
      die("tar: internal: a walk state expected")

# The start: gzip'd input (z, or gzip's magic, as bsdtar detects it) goes
# through the reader, with the first window as its input window; plain
# input is walked in that window
def x_gz(z: Bool, a: Array<U32>, +x: Bool, +v: Bool, +path: String, +size: U64.U64, +k: U32) -> Go:
  match z:
    case True{}:
      pl_go(xinner(size), size, AcRd{WHead{0}, Rr.gs_start(a, k, size, 1048576), path}, x, v)
    case False{}:
      pl_go(xinner(size), size, AcWin{WHead{0}, a, CFile{k, U64.zero(), size, path}}, x, v)

def x_first(r: Array<U32> & Bool, gz: Bool, +x: Bool, +v: Bool, +path: String, +size: U64.U64, +k: U32) -> Go:
  (a, magic) = r
  x_gz(gz || magic, a, x, v, path, size, k)

# the first window of a file of size bytes
def x_size(gz: Bool, +x: Bool, +v: Bool, +path: String, +size: U64.U64) -> Go:
  +k = U64.clamp(size, wcap())
  Go{QFill{path, U64.zero(), Array.new(U32, 18n, 0), 0, k}, SXFirst{gz, x, v, path, size, k}}

# tar x (extract) or tar t of the file path
def x_start(gz: Bool, +x: Bool, +v: Bool, +path: String) -> Go:
  Go{QSize{path}, SXSize{gz, x, v, path}}

# The standard input, read on in order (its size is known once a read
# comes back short): gzip'd, the reader is told 2^64 - 1 bytes until then
def in_go(z: Bool, +short: Bool, a: Array<U32>, +got: U32, +x: Bool, +v: Bool) -> Go:
  match z:
    case True{}:
      pl_go(xinner(u64_max()), u64_max(), AcRd{WHead{0}, Rr.gs_start(a, got, Bool.pick(U64.U64, short, U64.from_u32(got), u64_max()), 1048576), "/dev/stdin"}, x, v)
    case False{}:
      pl_go(xinner(u64_max()), u64_max(), AcWin{WHead{0}, a, CIn{got, U64.zero(), short, "/dev/stdin"}}, x, v)

def in_peek(r: Array<U32> & Bool, +got: U32, gz: Bool, +x: Bool, +v: Bool) -> Go:
  (a, magic) = r
  in_go(gz || magic, U32.is_lt(got, wcap()), a, got, x, v)

# the standard input's first window (gzip'd input is detected by its
# magic, as bsdtar does, with or without z)
def in_first(r: Array<U32> & U32, gz: Bool, +x: Bool, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  in_peek(Gzip.is_gzip(a), g, gz, x, v)

# tar x or tar t of file: streamed from a file, or from the standard input
def x_dash(dash: Bool, gz: Bool, +x: Bool, +v: Bool, +file: String) -> Go:
  match dash:
    case True{}:
      Go{QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, wcap()}, SXIn{gz, x, v}}
    case False{}:
      x_start(gz, x, v, file)

def x_in(gz: Bool, +x: Bool, +v: Bool, +file: String) -> Go:
  x_dash(String.eq(file, "-"), gz, x, v, file)

# A plain archive in a file is listed one header at a time: a 512-byte fill
# at each header's offset, so the payloads are never read. o bounds the
# headers read (the file's size and 4).
def ls_big(o: U64.U64, +off: U64.U64, +want: U32, +path: String, +n: U64.U64) -> Go:
  +take = U64.clamp(U64.sub_sat(n, off), umin(want, 16384))
  Go{QFill{path, off, Array.new(U32, 12n, 0), 0, take}, SLHdr{o, off, path, n, take}}

# A pax header ('x' or 'g') read in 512 bytes is read again with what
# follows it (up to 16 KiB), so that the member it names comes with it;
# hoff is the member's header within the bytes read.
# A pax or GNU header the 16 KiB do not resolve (more_kind, or a GNU long
# name) is listed by the streaming walk from its offset on (at), in
# windows of the file.
def ls_stream(+at: U64.U64, +path: String, +n: U64.U64) -> Go:
  +k = U64.clamp(U64.sub_sat(n, at), wcap())
  Go{QFill{path, at, Array.new(U32, 18n, 0), 0, k}, SOArr{WHead{0}, CFile{k, at, n, path}, xinner(n), n, False{}, False{}}}

def ls_print(long: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +path: String, +n: U64.U64) -> Go:
  match long:
    case True{}:
      die("tar: a name longer than 65536 bytes")
    case False{}:
      Go{QPrint{name}, SLNext{o, U64.add_u32(U64.add(U64.add_u32(off, (hoff + 512 : U32)), size), Ustar.padding(size)), path, n}}

def ls_live(end: Bool, pax: Bool, meta: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +path: String, +n: U64.U64) -> Go:
  match end, pax, meta:
    case True{}, x, y:
      finish()
    case False{}, True{}, y:
      ls_big(o, off, U64.clamp(U64.add_u32(size, (1024 + Ustar.padding(size) : U32)), 16384), path, n)
    case False{}, False{}, True{}:
      ls_stream(U64.add_u32(off, hoff), path, n)
    case False{}, False{}, False{}:
      ls_print(U32.is_lt(65536, Ustar.slen(name, 0)), o, name, size, off, hoff, path, n)

def ls_sum(bad: Bool, end: Bool, pax: Bool, meta: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +path: String, +n: U64.U64) -> Go:
  match bad:
    case True{}:
      die("tar: header checksum error")
    case False{}:
      ls_live(end, pax, meta, o, name, size, off, hoff, path, n)

def ls_go(z: Bool, +o: U64.U64, h: Ustar.Hdr, +off: U64.U64, +path: String, +n: U64.U64, +big: Bool) -> Go:
  match z:
    case True{}:
      finish()
    case False{}:
      match h:
        case Ustar.Hdr{a, name, size, kind, hoff, end}:
          +k = kind
          +pax = Bool.and(Bool.not(big), Bool.or(U32.is_eq(k, 120), U32.is_eq(k, 103)))
          ls_sum(U32.is_eq(k, Ustar.bad_kind()), end, pax, meta_kind(k), U64.sub_u32(o, 1), name, size, off, hoff, path, n)

def ls_next(+o: U64.U64, h: Ustar.Hdr, +off: U64.U64, +path: String, +n: U64.U64, +big: Bool) -> Go:
  ls_go(U64.is_zero(o), o, h, off, path, n, big)

# a header read: 512 bytes as they are, more (ls_big) pax-aware
def ls_hdr(big: Bool, +o: U64.U64, a: Array<U32>, +off: U64.U64, +path: String, +n: U64.U64, +got: U32) -> Go:
  match big:
    case True{}:
      ls_next(o, Ustar.header_at_x(a, 0, got), off, path, n, True{})
    case False{}:
      ls_next(o, Ustar.header_at(a, 0, got), off, path, n, False{})

def ls_fill(o: U64.U64, +off: U64.U64, +path: String, +n: U64.U64) -> Go:
  +take = U64.clamp(U64.sub_sat(n, off), 512)
  Go{QFill{path, off, Array.new(U32, 8n, 0), 0, take}, SLHdr{o, off, path, n, take}}

def ls_magic(magic: Bool, a: Array<U32>, +path: String, +n: U64.U64, +got: U32) -> Go:
  match magic:
    case True{}:
      x_start(True{}, False{}, False{}, path)
    case False{}:
      ls_next(U64.add_u32(n, 4), Ustar.header_at(a, 0, got), U64.zero(), path, n, False{})

def ls_first(r: Array<U32> & Bool, +path: String, +n: U64.U64, +got: U32) -> Go:
  (a, magic) = r
  ls_magic(magic, a, path, n, got)

def ls_start(+path: String, +n: U64.U64) -> Go:
  +take = U64.clamp(n, 512)
  Go{QFill{path, U64.zero(), Array.new(U32, 8n, 0), 0, take}, SLFirst{path, n, take}}

# the standard input's window refilled: the kept bytes, then got more
def in_more(r: Array<U32> & U32, w: Want, +base: U64.U64, +keep: U32, +want: U32, +path: String, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  pl_go(f, o, AcWin{w, a, CIn{(keep + g : U32), base, U32.is_lt(g, want), path}}, x, v)

# the gzip source's input read on from the standard input
def fed_in(r: Array<U32> & U32, w: Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  pl_go(f, o, AcRd{w, Rr.gs_fed(a, start, g, gs_sized(U32.is_lt(g, k), s, U64.add_u32(off, g))), path}, x, v)

# Start
# -----

def list_plain(+file: String, verbose: Bool, stream: Bool) -> Go:
  match stream:
    case True{}:
      Go{QSize{path_in(file)}, SLSize{path_in(file)}}
    case False{}:
      x_in(False{}, False{}, verbose, file)

def list_in(gz: Bool, +file: String, verbose: Bool) -> Go:
  match gz:
    case True{}:
      x_in(True{}, False{}, verbose, file)
    case False{}:
      list_plain(file, verbose, Bool.not(String.eq(file, "-")))

def run_mode(create: Bool, extract: Bool, list: Bool, gz: Bool, verbose: Bool, +file: String, +level: U32, members: List<&2, String>) -> Go:
  match create, extract, list:
    case True{}, k1, k2:
      create_start(members, gz, verbose, path_out(file), level)
    case False{}, True{}, k2:
      x_in(gz, True{}, verbose, file)
    case False{}, False{}, True{}:
      list_in(gz, file, verbose)
    case False{}, False{}, False{}:
      usage()

def start_opts(o: Opts, members: List<&2, String>) -> Go:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +m = mode
      run_mode(U32.is_eq(m, 1), U32.is_eq(m, 2), U32.is_eq(m, 3), gz, verbose, file, level, members)

def start(p: Opts & List<&2, String>) -> Go:
  (o, members) = p
  start_opts(o, members)

# the command line after the program's name, else TAR_ARGS's words
def args_got(args: List<String>) -> Go:
  match args:
    case Con{prog, Con{h, t}}:
      start(parse(args_list(h <> t)))
    case _:
      Go{QEnv{"TAR_ARGS"}, SEnv{}}

def env_got(r: Result<&1, &1, U32 & String, String>) -> Go:
  match r:
    case Done{line}:
      start(parse(words(line)))
    case Fail{e}:
      usage()

# the first request
def boot() -> Go:
  Go{QArgs{}, SArgs{}}

# a bound on a run's requests, for the loops that drive the machine: a
# run at depth d makes at most 2^d of them, so depth() allows 2^64 (an
# archive of up to 2^62 bytes takes fewer)
def depth() -> Nat:
  64n

# tar x and tar t: their fuel ((size + 1) 2^20 looks, size < 2^64) spends
# a unit per look at the window, each followed by at most 2 requests, and
# a yield every 2^20 looks, so 2^88 bounds them
def xdepth() -> Nat:
  88n

# a size as the effect answers it: (hi, lo)
def ans_size(r: U32 & U32) -> Ans:
  (hi, lo) = r
  ASize{U64.U64{hi, lo}}

# The step
# --------

def step(st: St, ans: Ans) -> Go:
  match st, ans:
    case SArgs{}, AArgs{args}:
      args_got(args)
    case SEnv{}, AEnv{r}:
      env_got(r)
    case SThreads{names, gz, verbose, out, level}, ANum{n}:
      create_cfg(names, gz, verbose, out, level, n)
    case SMan{name, rest, acc, +cfg}, ASize{size}:
      man_got(cfg_verbose(cfg), name, size, rest, acc, cfg)
    case SManSay{rest, acc, cfg}, AGo{}:
      man_next(rest, acc, cfg)
    case SCreated{members, +cfg}, AArr{a}:
      begin_body(cfg_gz(cfg), members, cfg)
    case SHead{members, cfg}, AArr{a}:
      first_batch(members, cfg)
    case SFillW{fuel, more, src, cap, pos, +dict, crc, total, +cfg}, AArr{a}:
      fill_next(fill_go(fuel, more, src, Words.Sink{a, cap, pos}, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)
    case SPlainW{src, done, cfg}, AArr{a}:
      plain_next(done, src, cfg)
    case SParts{parts, k, cfg}, AArr{a}:
      parts_next(parts, k, cfg)
    case SXIn{gz, x, v}, AData{r}:
      in_first(r, gz, x, v)
    case SXSize{gz, x, v, path}, ASize{n}:
      x_size(gz, x, v, path, n)
    case SXFirst{gz, x, v, path, size, k}, AArr{a}:
      x_first(Gzip.is_gzip(a), gz, x, v, path, size, k)
    case SOIn{inner, src, f, o}, AGo{}:
      so_in(inner, src, f, o)
    case SOArr{w, src, f, o, x, v}, AArr{a}:
      pl_go(f, o, AcWin{w, a, src}, x, v)
    case SOIn2{w, base, keep, want, path, f, o, x, v}, AData{r}:
      in_more(r, w, base, keep, want, path, f, o, x, v)
    case SOFeed{w, s, start, k, path, f, o, x, v}, AArr{a}:
      pl_go(f, o, AcRd{w, Rr.gs_fed(a, start, k, s), path}, x, v)
    case SOFeedIn{w, s, off, start, k, path, f, o, x, v}, AData{r}:
      fed_in(r, w, s, off, start, k, path, f, o, x, v)
    case SOYield{w, s, path, f, o, x, v}, ANum{k}:
      pl_go(f, o, AcRd{w, Rr.gs_go(s), path}, x, v)
    case SOWin{w, a, src, +o, x, v}, ANum{k}:
      pl_go(xinner(o), o, AcWin{w, a, src}, x, v)
    case SORd{w, q, path, +o, x, v}, ANum{k}:
      pl_go(xinner(o), o, AcRd{w, q, path}, x, v)
    case SLSize{path}, ASize{n}:
      ls_start(path, n)
    case SLFirst{path, n, got}, AArr{a}:
      ls_first(Gzip.is_gzip(a), path, n, got)
    case SLNext{o, off, path, n}, AGo{}:
      ls_fill(o, off, path, n)
    case SLHdr{o, off, path, n, +got}, AArr{a}:
      ls_hdr(U32.is_lt(512, got), o, a, off, path, n, got)
    case SEnd{}, x:
      finish()
    case s, x:
      die("tar: internal: an answer the machine did not ask for")

# A pure world
# ------------
# The same step against files given as (name, bytes): a size is the
# length, a fill writes the bytes into the array, an append collects the
# output. run_create is tar c (or cz) of names; run_extract is tar x of an
# archive's bytes, answering the files it writes, in order.

type Wf is Data:
  Wf{name: String, bytes: List<&2, U32>}

def lsel(c: Bool, x: List<&2, U32>, y: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}:
      x
    case False{}:
      y

# the bytes of the first file named name ([] for none)
def look(ws: List<&2, Wf>, +name: String) -> List<&2, U32>:
  match ws:
    case Nil{}:
      []
    case Con{Wf{n, b}, t}:
      lsel(String.eq(n, name), b, look(t, name))

def llen(xs: List<&2, U32>, +acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      llen(t, (acc + 1 : U32))

# whether a file is named name
def found(ws: List<&2, Wf>, +name: String) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Wf{n, b}, t}:
      String.eq(n, name) || found(t, name)

# one more, but 2^64 - 1 stays (the one value whose successor carries)
def inc_sat(+c: U64.U64) -> U64.U64:
  Bool.pick(U64.U64, U64.carry(c, U64.from_u32(1)), c, U64.add(c, U64.from_u32(1)))

# xs's length counted on from acc, at most 2^64 - 1
def len64(xs: List<&2, U32>, +acc: U64.U64) -> U64.U64:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      len64(t, inc_sat(acc))

# a file's size as tar is told it: its length (2^64 - 1 for a longer
# one; tar c refuses an archive over 2^62 bytes)
def fsize(+xs: List<&2, U32>) -> U64.U64:
  len64(xs, U64.zero())

# the byte at j set to b, in a's packed words
def wb_set(r: Array<U32> & U32, +q: U32, +sh: U32, +b: U32) -> Array<U32>:
  (a, w) = r
  Array.set(U32, a, q, ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32))

# the bytes xs into a from byte j
def wb_go(xs: List<&2, U32>, a: Array<U32>, +j: U32) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case Con{h, t}:
      wb_go(t, wb_set(Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), h), (j + 1 : U32))

# n bytes of a from byte j, reversed onto out
type Rb is Type:
  Rb{a: Array<U32>, out: List<&2, U32>}

def rb_cons(r: Array<U32> & U32, out: List<&2, U32>) -> Rb:
  (a, b) = r
  Rb{a, b <> out}

def rb_go(n: Nat, st: Rb, +j: U32) -> Rb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Rb{a, out}:
      rb_go(p, rb_cons(Words.byte_at(a, j), out), (j + 1 : U32))

# an answer, the output so far (reversed), and whether the run is over
type Wr is Type:
  Wr{ans: Ans, out: List<&2, U32>, stop: Bool}

type Wt is Type:
  Wt{st: St, r: Wr}

def wr_app(r: Rb) -> Wr:
  match r:
    case Rb{a, o}:
      Wr{AArr{a}, o, False{}}

# a size asked for: a missing file ends the run (the real tar dies)
def wc_size(here: Bool, +n: U64.U64, out: List<&2, U32>) -> Wr:
  match here:
    case True{}:
      Wr{ASize{n}, out, False{}}
    case False{}:
      Wr{AGo{}, out, True{}}

def wc_qsize(+world: List<&2, Wf>, +name: String, out: List<&2, U32>) -> Wr:
  wc_size(found(world, name), fsize(look(world, name)), out)

def wc_answer(q: Req, out: List<&2, U32>, +world: List<&2, Wf>, +threads: U32) -> Wr:
  match q:
    case QThreads{}:
      Wr{ANum{threads}, out, False{}}
    case QSize{name}:
      wc_qsize(world, name, out)
    case QFill{name, off, a, start, n}:
      Wr{AArr{wb_go(List.take(&2, U32, List.drop(&2, U32, look(world, name), U64.to_nat(off)), U32.to_nat(n)), a, start)}, out, False{}}
    case QAppend{name, a, start, n}:
      wr_app(rb_go(U32.to_nat(n), Rb{a, out}, start))
    case QPut{name, a, start, n}:
      Wr{AArr{a}, out, False{}}
    case QSay{line}:
      Wr{AGo{}, out, False{}}
    case QPrint{line}:
      Wr{AGo{}, out, False{}}
    case _:
      Wr{AGo{}, out, True{}}

def wc_turn(g: Go, out: List<&2, U32>, +world: List<&2, Wf>, +threads: U32) -> Wt:
  match g:
    case Go{q, st}:
      Wt{st, wc_answer(q, out, world, threads)}

# 2^d steps (one at d = 0), or fewer if the run stops first
def wc_run(+d: Nat, t: Wt, +world: List<&2, Wf>, +threads: U32) -> Wt:
  match d, t:
    case 0n, Wt{st, Wr{ans, out, True{}}}:
      Wt{st, Wr{ans, out, True{}}}
    case 0n, Wt{st, Wr{ans, out, False{}}}:
      wc_turn(step(st, ans), out, world, threads)
    case 1n+p, Wt{st, Wr{ans, out, True{}}}:
      Wt{st, Wr{ans, out, True{}}}
    case 1n+(+p), Wt{st, Wr{ans, out, False{}}}:
      wc_run(p, wc_run(p, Wt{st, Wr{ans, out, False{}}}, world, threads), world, threads)

# whether a run ended well: stopped at the end (not dead, not cut short)
def ended(stop: Bool, st: St) -> Bool:
  match stop, st:
    case True{}, SEnd{}:
      True{}
    case _, _:
      False{}

# the archive a run wrote: empty unless it ended well
def wc_keep(ok: Bool, out: List<&2, U32>) -> List<&2, U32>:
  match ok:
    case True{}:
      List.reverse(&2, U32, out)
    case False{}:
      []

def wc_out(t: Wt) -> List<&2, U32>:
  match t:
    case Wt{st, Wr{ans, out, stop}}:
      wc_keep(ended(stop, st), out)

# whether a run died (or was cut short)
def wc_died(t: Wt) -> Bool:
  match t:
    case Wt{st, Wr{ans, out, stop}}:
      Bool.not(ended(stop, st))

# the run one step at a time, for at most fuel steps
def wc_go(fuel: Nat, t: Wt, +world: List<&2, Wf>, +threads: U32) -> List<&2, U32>:
  match fuel, t:
    case 0n, Wt{st, Wr{ans, out, stop}}:
      wc_keep(ended(stop, st), out)
    case 1n+p, Wt{st, Wr{ans, out, True{}}}:
      wc_keep(ended(True{}, st), out)
    case 1n+p, Wt{st, Wr{ans, out, False{}}}:
      wc_go(p, wc_turn(step(st, ans), out, world, threads), world, threads)

# tar c, verbose (vb) or not, into the file out
def create_run_v(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, vb: Bool, +out: String, +level: U32, +threads: U32) -> Wt:
  wc_run(depth(), wc_turn(create_start(names, gz, vb, out, level), [], world, threads), world, threads)

def run_create_v(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, vb: Bool, +out: String, +level: U32, +threads: U32) -> List<&2, U32>:
  wc_out(create_run_v(world, names, gz, vb, out, level, threads))

def create_died_v(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, vb: Bool, +out: String, +level: U32, +threads: U32) -> Bool:
  wc_died(create_run_v(world, names, gz, vb, out, level, threads))

def create_run(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> Wt:
  create_run_v(world, names, gz, False{}, "out", level, threads)

# tar c (gz: tar cz at level) of the named files of world, with threads
# workers (the batch size follows it), as the archive's bytes (none if
# the run died)
def run_create(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> List<&2, U32>:
  run_create_v(world, names, gz, False{}, "out", level, threads)

# whether that run died
def create_died(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> Bool:
  create_died_v(world, names, gz, False{}, "out", level, threads)

# an answer, the files written so far (reversed), and whether the run is over
type Xr is Type:
  Xr{ans: Ans, files: List<&2, Wf>, stop: Bool}

# a run's state, its last answer, and the files it reads
type Xt is Type:
  Xt{st: St, r: Xr, world: List<&2, Wf>}

def xr_put(+name: String, r: Rb, files: List<&2, Wf>) -> Xr:
  match r:
    case Rb{a, o}:
      Xr{AArr{a}, Wf{name, List.reverse(&2, U32, o)} <> files, False{}}

# whether the latest file written is named name
def named(+name: String, fs: List<&2, Wf>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Wf{n, b}, t}:
      String.eq(n, name)

# bytes appended to the latest file named name (hit: the first of fs is)
def xr_app(fs: List<&2, Wf>, +name: String, +bytes: List<&2, U32>, hit: Bool) -> List<&2, Wf>:
  match fs, hit:
    case Nil{}, h:
      [Wf{name, bytes}]
    case Con{Wf{n, b}, t}, True{}:
      Wf{n, List.append(&2, U32, b, bytes)} <> t
    case Con{w, t}, False{}:
      +t2 = t
      w <> xr_app(t2, name, bytes, named(name, t2))

def xr_append(+name: String, r: Rb, +files: List<&2, Wf>) -> Xr:
  match r:
    case Rb{a, o}:
      Xr{AArr{a}, xr_app(files, name, List.reverse(&2, U32, o), named(name, files)), False{}}

# a size asked for: a missing file ends the run (the real tar dies)
def xr_size(here: Bool, +n: U64.U64, files: List<&2, Wf>) -> Xr:
  match here:
    case True{}:
      Xr{ASize{n}, files, False{}}
    case False{}:
      Xr{AGo{}, files, True{}}

# the bytes b read into a from byte start, and their count
def xr_in(+b: List<&2, U32>, a: Array<U32>, +start: U32, files: List<&2, Wf>) -> Xr:
  Xr{AData{(wb_go(b, a, start), llen(b, 0))}, files, False{}}

# the answer to q from the world's files; a put writes a file, an append
# extends the latest file of its name
def xr_answer(q: Req, +files: List<&2, Wf>, +world: List<&2, Wf>) -> Xr:
  match q:
    case QPut{name, a, start, n}:
      xr_put(name, rb_go(U32.to_nat(n), Rb{a, []}, start), files)
    case QAppend{name, a, start, n}:
      xr_append(name, rb_go(U32.to_nat(n), Rb{a, []}, start), files)
    case QSize{+name}:
      xr_size(found(world, name), fsize(look(world, name)), files)
    case QFill{name, off, a, start, n}:
      Xr{AArr{wb_go(List.take(&2, U32, List.drop(&2, U32, look(world, name), U64.to_nat(off)), U32.to_nat(n)), a, start)}, files, False{}}
    case QFillIn{name, off, a, start, n}:
      xr_in(List.take(&2, U32, List.drop(&2, U32, look(world, name), U64.to_nat(off)), U32.to_nat(n)), a, start, files)
    case QThreads{}:
      Xr{ANum{1}, files, False{}}
    case QSay{line}:
      Xr{AGo{}, files, False{}}
    case QPrint{line}:
      Xr{AGo{}, files, False{}}
    case _:
      Xr{AGo{}, files, True{}}

# a request answered from the world
def xt_turn_w(g: Go, files: List<&2, Wf>, +world: List<&2, Wf>) -> Xt:
  match g:
    case Go{q, st}:
      Xt{st, xr_answer(q, files, world), world}

# a request answered from an empty world
def xt_turn(g: Go, files: List<&2, Wf>) -> Xt:
  xt_turn_w(g, files, [])

# 2^d steps (one at d = 0), or fewer if the run stops first
def xt_run(+d: Nat, t: Xt) -> Xt:
  match d, t:
    case 0n, Xt{st, Xr{ans, files, True{}}, w}:
      Xt{st, Xr{ans, files, True{}}, w}
    case 0n, Xt{st, Xr{ans, files, False{}}, w}:
      xt_turn_w(step(st, ans), files, w)
    case 1n+p, Xt{st, Xr{ans, files, True{}}, w}:
      Xt{st, Xr{ans, files, True{}}, w}
    case 1n+(+p), Xt{st, Xr{ans, files, False{}}, w}:
      xt_run(p, xt_run(p, Xt{st, Xr{ans, files, False{}}, w}))

# the files written so far, in order
def xt_out(t: Xt) -> List<&2, Wf>:
  match t:
    case Xt{st, Xr{ans, files, stop}, w}:
      List.reverse(&2, Wf, files)

# the run one step at a time, for at most fuel steps
def xt_go(fuel: Nat, t: Xt) -> List<&2, Wf>:
  match fuel, t:
    case 0n, Xt{st, Xr{ans, files, stop}, w}:
      List.reverse(&2, Wf, files)
    case 1n+p, Xt{st, Xr{ans, files, True{}}, w}:
      List.reverse(&2, Wf, files)
    case 1n+p, Xt{st, Xr{ans, files, False{}}, w}:
      xt_go(p, xt_turn_w(step(st, ans), files, w))

def xt_done(t: Xt) -> Bool:
  match t:
    case Xt{st, Xr{ans, files, stop}, w}:
      stop

def st_dead(st: St) -> Bool:
  match st:
    case SDie{}:
      True{}
    case _:
      False{}

# whether a run died (its last request was QDie)
def xt_died(t: Xt) -> Bool:
  match t:
    case Xt{st, r, w}:
      st_dead(st)

# tar x (verbose: vb) of an archive's bytes, the file "in" of a world
def extract_run_v(+bytes: List<&2, U32>, gz: Bool, vb: Bool) -> Xt:
  xt_run(xdepth(), xt_turn_w(x_start(gz, True{}, vb, "in"), [], [Wf{"in", bytes}]))

def extract_run(+bytes: List<&2, U32>, gz: Bool) -> Xt:
  extract_run_v(bytes, gz, False{})

def run_extract_v(+bytes: List<&2, U32>, gz: Bool, vb: Bool) -> List<&2, Wf>:
  xt_out(extract_run_v(bytes, gz, vb))

# tar x (gz: tar xz; gzip'd input is detected either way) of an archive's
# bytes: the files it writes, in order, as (name, bytes)
def run_extract(+bytes: List<&2, U32>, gz: Bool) -> List<&2, Wf>:
  xt_out(extract_run(bytes, gz))

# whether that run ended (within its 2^32 requests)
def extract_done(+bytes: List<&2, U32>, gz: Bool) -> Bool:
  xt_done(extract_run(bytes, gz))

# whether that run died (damage found: a bad gzip member, a bad header, a
# cut archive)
def extract_died(+bytes: List<&2, U32>, gz: Bool) -> Bool:
  xt_died(extract_run(bytes, gz))

# The command line
# ----------------
# A run from its args (the program's name first): the machine's first
# answer is the args (boot's QArgs). tar c writes its archive into the
# world under the file the args name; tar x reads that file from the world.

# the args as the machine gets them
def strs(xs: List<&2, String>) -> List<String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> strs(t)

# tar c from args with threads workers
def cli_create_run(+world: List<&2, Wf>, +args: List<&2, String>, +threads: U32) -> Wt:
  wc_run(depth(), wc_turn(step(SArgs{}, AArgs{strs(args)}), [], world, threads), world, threads)

def opts_file(p: Opts & List<&2, String>) -> String:
  (o, ms) = p
  match o:
    case Opts{mode, gz, verbose, file, level}:
      path_out(file)

# the archive file the args name ("/dev/stdout" for "-")
def cli_file(args: List<&2, String>) -> String:
  match args:
    case Con{prog, Con{h, t}}:
      opts_file(parse(h <> t))
    case _:
      "/dev/stdout"

# the world after tar c from args: the archive written (none if the run
# died) as the file the args name, in front of the files there were
def cli_create(+world: List<&2, Wf>, +args: List<&2, String>, +threads: U32) -> List<&2, Wf>:
  Wf{cli_file(args), wc_out(cli_create_run(world, args, threads))} <> world

# whether that run died
def cli_create_died(+world: List<&2, Wf>, +args: List<&2, String>, +threads: U32) -> Bool:
  wc_died(cli_create_run(world, args, threads))

# tar x from args, reading the world: the files it writes, in order
def cli_extract(+world: List<&2, Wf>, args: List<&2, String>) -> List<&2, Wf>:
  xt_out(xt_run(xdepth(), xt_turn_w(step(SArgs{}, AArgs{strs(args)}), [], world)))
