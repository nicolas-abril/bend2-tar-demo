# tar x's two stops on bad input (LAWS' tar_gz_bad, tar_bad_header).
# gzip'd input whose trailer disagrees with the decoded bytes (Wo.gz_bad,
# with the textbook CRC Crc32.pure) fails Gzip.decode_verified's check
# (gralha-gzip-frame's law rejected) and dies before the walk, so tar x
# writes nothing (GZBAD). A header whose checksum fails reads as kind
# Ustar.bad_kind(), and the walk dies there with the files it wrote before
# it (BADH).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/gget.bend as G
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/byte-words/words.bend as Words
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP

# Bad gzip input
# --------------

# a stop with nothing written is the empty list, at any depth
def DEAD(d: Nat, st: Tar.St, ans: Tar.Ans) -> {Tar.xt_out(Tar.xt_run(d, Tar.Xt{st, Tar.Xr{ans, [], True{}}})) == [] : List<&2, Tar.Wf>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Bool.not(x) is True when x is False
def NOTT(x: Bool, +h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

# a verified decode that did not pass stops the walk with nothing written
def WCD(+d: Nat, g: Gzip.Gv, +h: {Gzip.passed(g) == False{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(g, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match g:
    case Gzip.GzOk{a, +m}:
      Arr.C1.Bool.clash.tf({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(Gzip.GzOk{a, m}, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)
    case Gzip.GzBadCrc{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})
    case Gzip.GzBadSize{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})

# the output's CRC r disagreeing with the trailer (Wo.gz_bad_crc) fails
# the check: gralha-gzip-frame's law rejected
def PR(+t: Arr.D.BT, +n: U32, +u: Arr.D.BT, +m: U32, +crc: U32, +isize: U32, +ed: {Gzip.decode_checked(Arr.AR.toArr(t), n) == Gzip.Dc{Arr.AR.toArr(u), m, crc, isize} : Gzip.Dc}, r: Array<U32> & U32, +er: {Crc32.pure(Arr.AR.toArr(u), 0, m, 0) == r : Array<U32> & U32}, +h: {Wo.gz_bad_crc(r, m, crc, isize) == True{} : Bool}) -> {Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), n)) == False{} : Bool}:
  match r:
    case (b2, +c):
      GzL.rejected(Arr.AR.toArr(t), n, Arr.AR.toArr(u), m, crc, isize, b2, c, ed, er, NOTT(Bool.and(U32.is_eq(c, crc), U32.is_eq(m, isize)), h))

# ... with the output array b as the array of a tree u
def PB2(+t: Arr.D.BT, +n: U32, -b: Array<U32>, +m: U32, +crc: U32, +isize: U32, +ed: {Gzip.decode_checked(Arr.AR.toArr(t), n) == Gzip.Dc{b, m, crc, isize} : Gzip.Dc}, sb: Sigma<&2, &2, Arr.D.BT, u => {Arr.AR.toArr(u) == b : Array<U32>}>, +h: {Wo.gz_bad_crc(Crc32.pure(b, 0, m, 0), m, crc, isize) == True{} : Bool}) -> {Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), n)) == False{} : Bool}:
  match sb:
    case (+u, +eu):
      +ed2 = Equal.trans(Gzip.Dc, Gzip.decode_checked(Arr.AR.toArr(t), n), Gzip.Dc{b, m, crc, isize}, Gzip.Dc{Arr.AR.toArr(u), m, crc, isize}, ed,
        Equal.cong(Array<U32>, Gzip.Dc, x => Gzip.Dc{x, m, crc, isize}, b, Arr.AR.toArr(u), Equal.sym(Array<U32>, Arr.AR.toArr(u), b, eu)))
      +h2 = Equal.trans(Bool, Wo.gz_bad_crc(Crc32.pure(Arr.AR.toArr(u), 0, m, 0), m, crc, isize), Wo.gz_bad_crc(Crc32.pure(b, 0, m, 0), m, crc, isize), True{},
        Equal.cong(Array<U32>, Bool, x => Wo.gz_bad_crc(Crc32.pure(x, 0, m, 0), m, crc, isize), Arr.AR.toArr(u), b, eu), h)
      PR(t, n, u, m, crc, isize, ed2, Crc32.pure(Arr.AR.toArr(u), 0, m, 0), {==}, h2)

# a decode whose output disagrees with its trailer (Wo.gz_bad_dc) fails
# the check
def PB(+t: Arr.D.BT, +n: U32, dd: Gzip.Dc, +ed: {Gzip.decode_checked(Arr.AR.toArr(t), n) == dd : Gzip.Dc}, +h: {Wo.gz_bad_dc(dd) == True{} : Bool}) -> {Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), n)) == False{} : Bool}:
  match dd:
    case Gzip.Dc{b, +m, +crc, +isize}:
      PB2(t, n, b, m, crc, isize, ed, G.TOFS(b), h)

# the input as the array of a tree t (every array is one, TOFS)
def BD(+d: Nat, -a: Array<U32>, +n: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +h: {Wo.gz_bad_dc(Gzip.decode_checked(a, n)) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(Gzip.decode_verified(a, n), True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match sa:
    case (+t, +et):
      +h2 = Equal.trans(Bool, Wo.gz_bad_dc(Gzip.decode_checked(Arr.AR.toArr(t), n)), Wo.gz_bad_dc(Gzip.decode_checked(a, n)), True{},
        Equal.cong(Array<U32>, Bool, x => Wo.gz_bad_dc(Gzip.decode_checked(x, n)), Arr.AR.toArr(t), a, et), h)
      %et : {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(Gzip.decode_verified(_, n), True{}, False{}), []))) == [] : List<&2, Tar.Wf>}
      WCD(d, Gzip.decode_verified(Arr.AR.toArr(t), n), PB(t, n, Gzip.decode_checked(Arr.AR.toArr(t), n), {==}, h2))

def BZ(+d: Nat, z: Bool, a: Array<U32>, +n: U32, +h: {Wo.gz_bad_z(z, a, n) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(z, a, n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match z:
    case True{}:
      BD(d, a, n, G.TOFS(a), h)
    case False{}:
      Arr.C1.Bool.clash.ft({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(False{}, a, n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)

def BP(+d: Nat, r: Array<U32> & Bool, +n: U32, gz: Bool, +h: {Wo.gz_bad_peek(r, n, gz) == True{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_peek(r, n, gz, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match r:
    case (a, m):
      BZ(d, gz || m, a, n, h)

# Exported: tar x of bad gzip input writes nothing
def GZBAD(+bytes: List<&2, U32>, gz: Bool, +bad: {Wo.gz_bad(bytes, gz) == True{} : Bool}) -> {Tar.run_extract(bytes, gz) == [] : List<&2, Tar.Wf>}:
  BP(Tar.depth(), Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((Tar.llen(bytes, 0) >> 2n) + 4 : U32)), 0), 0)), Tar.llen(bytes, 0), gz, bad)

# A bad header
# ------------

# Exported: the walk at a header whose checksum fails stops there, with
# the files written before it
def BADH(fuel: Nat, +f: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32, +extract: Bool, +verbose: Bool, +files: List<&2, Tar.Wf>) -> {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      {==}
