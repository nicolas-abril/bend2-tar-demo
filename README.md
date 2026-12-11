# tar

Standalone repository: [nicolas-abril/bend2-tar-demo](https://github.com/nicolas-abril/bend2-tar-demo).
Extracted from `bend3-demos/tar` with its Git history.

Requires Bend 2.0.40 or newer (the `bend` CLI on `PATH`; tested on
bendlang/bend main 3d5bf43d) and a C compiler.
With a neighboring `bend2-core` checkout, use
`make BEND="bun ../bend2-core/bend2/main.ts"`.

A bsdtar-style archiver in Bend: create, list and extract ustar archives,
gzip'd or not, with a DEFLATE encoder (dynamic Huffman over LZ77) and
decoder written in Bend. All of it is a pure step machine, `core.bend`,
which imports the byte, CRC, DEFLATE, gzip and ustar layers of
[bend2-libs](https://github.com/nicolas-abril/bend2-libs) by relative path:
build with a `bend2-libs` checkout next to this directory.
`tar.bend` is only the driver: it performs each request of the
machine (a file's size, a fill of file bytes into an array, an append of
array bytes to the output, a print, ...) as one effect and feeds the
answer back. `Tar.run_create` and `Tar.run_extract` run the same step
against a pure world, so proofs about them are about the code this binary
runs. `tar.c` is the C twin: the same layout, container,
inflate and deflate. Plain archives are byte-identical; gzip archives are
byte-identical while the tar stream fits one 248 KiB compression task, and
past that the twin's 256 KiB chunks split the DEFLATE stream elsewhere.

The command line is bsdtar's spelling. With no arguments, it is read from
the `TAR_ARGS` environment variable instead:

    ./tar -czvf out.tgz a.txt b.txt
    ./tar -tzf out.tgz
    TAR_ARGS="-xvf in.tar" ./tar
    bend tar.bend -- -tzf out.tgz    # `--` ends bend's own options

Flags: `c` create, `x` extract, `t` list, `f FILE` (`-` for stdin/stdout),
`z` gzip, `v` verbose, `0`-`9` the gzip level (6 by default). Bytes ride
packed word arrays through `byte-words/io.bend`'s foreign effects. There is
no mkdir or readdir, so an archive holds the files named on the command
line and directory entries are skipped (nor are parent directories made
on extract). A name over 100 bytes, or a first name starting with gzip's
magic, goes in a pax extended header (one `path=` record), as bsdtar
writes; names are at most 4096 bytes. A file of 8 GiB or more gets a pax
`size=` record, as bsdtar writes.

tar x and tar t read pax extended headers (`x`) and GNU long-name
entries (`L`) of any size, streaming them through the window: a `path=`
record or an `L` entry names the next member, a `size=` record sizes it,
and every other record, global pax headers (`g`) and GNU long-link
entries (`K`) are skipped. A name is kept up to 65536 bytes; a longer one
stops tar with "tar: a name longer than 65536 bytes" and exit 1, as does a
`size=` record that is not a decimal number below 2^64 ("tar: bad pax
size record"). Size fields may be octal with leading spaces or NULs and a
space or NUL terminator, or GNU base-256 (high bit set, a 64-bit big-endian
value), so GNU tar's archives of files of 8 GiB or more read without pax.
Headers that end past the window are read after a refill; an archive cut
inside one is "tar: unexpected end of archive" (exit 1), never a silent
end. The `TAR_ARGS` parser accepts up to
4096 words and stops as soon as the environment string ends. Bend's runtime
options go between `+RTS` and `-RTS` or in `BENDRTS`:
`./tar +RTS --threads 8 -RTS -czf out.tgz a b` or
`BENDRTS="--threads 8" ./tar -czf out.tgz a b`.

Creation first takes every member's size, then builds the logical tar
stream in bounded batches: member contents enter a batch by fills (pread
into the array) and leave by appends, so no whole-archive array is built.
A plain batch is written as it is; a gzip'd one is checked and compressed.
Base's `IO.thread_count` reads the effective native worker count (`+RTS --threads N`, or its detected
default; one in JavaScript). Each compression task owns at most
248 KiB, so incompressible output fits in its initial 256 KiB Array. The task
count is four times the worker count (capped at sixty), keeping an eight-worker
batch near 8 MiB while leaving enough independent work to balance uneven files
and heterogeneous cores. Bend writes a completed batch before allocating and
producing the next one and carries only the preceding 32 KiB dictionary between
batches.
The LZ77 matcher (gralha-deflate 0.1.0.1) chains on 4-byte hashes with a one-entry
3-byte table beside them, and extends a candidate only when its four bytes at the
start and at the best length both agree.
CRC-32 is updated incrementally in pure Bend (`crc32.bend`'s `fast`:
slicing-by-4 tables, four interleaved streams joined by a GF(2) shift), with
no foreign code.

Extraction and gzip'd listing stream, in one pass, like bsdtar: the archive
is read through a 1 MiB window (filled from the file a window at a time),
and gzip'd input is decoded into a 1 MiB output window by gzip-frame's
one-pass reader (`reader.bend`, over deflate's sliding-window inflater
`window.bend`), any number of members, each checked against its trailer as
it ends. A member's data is written as far as the window holds it, then
appended window by window; peak memory is a few MB whatever the archive's
size. Damage (a bad CRC32 or ISIZE, bytes that are not gzip, a bad header,
a cut archive) is reported when it is read, with exit 1; files written
before it stay (a member's CRC is only known at its end). Plain listing of a
file fills one 512-byte header at a time and skips the payloads. Stdin
streams the same way, a window at a time (pipes cannot seek, so skipped
payloads are read and dropped). The inflater copies stored data and
backreferences four bytes at a time where possible, and uses a nine-bit
primary Huffman table with a canonical fallback for longer codes.
`tests/stream.sh TAR` extracts 2500 members of assorted sizes, archived by
bsdtar (pax) and by tar, plain, gzip'd and in 64 KiB gzip members.

Speed, ratio and memory on the Silesia corpus against gzip, pigz and libdeflate
are in [BENCHMARKS.md](BENCHMARKS.md): gzip's ratio, zlib's speed on one thread,
4.8x gzip on 10 threads and 1.19x behind pigz at -6.

`make` builds `tar`; `make smoke` builds both, archives two files with each,
compares the archives byte for byte (the inputs fit one task), lists, extracts and compares the files.

## The pure core

`core.bend` imports only pure files (`byte-words/words.bend`,
`crc32/crc32.bend`, `deflate/deflate.bend`, `gzip-frame/gzip.bend`,
`ustar/ustar.bend`), so proofs may import it.

- `step(st, ans) -> Go{q, st}`: the answer to the last request in, the next
  request and state out. `boot()` is the first `Go`; a run at `depth()`
  makes at most 2^32 requests (depth d + 1 is depth d twice).
- Requests (`Req`), each one effect: `QArgs`, `QEnv`, `QThreads`, `QSize`,
  `QRead` (a whole file), `QFill` (n bytes of a file at an offset into an
  array), `QPut` (an array's bytes as a whole file), `QAppend` (an array's
  bytes appended to the output), `QSay`/`QPrint` (a line to stderr/stdout),
  `QDie`, `QDone`. Answers (`Ans`): `AGo`, `AArgs`, `AEnv`, `ANum`, `AData`,
  `AArr` (the array handed back).
- `run_create(world, names, gz, level, threads)`: the same step against a
  pure world (a list of `Wf{name, bytes}`), answering the archive's bytes.
- `run_extract(bytes, gz)`: tar x of an archive's bytes, answering the files
  it writes, in order. `cli_create` and `cli_extract` run from a command
  line instead.

`world.bend` holds the pure world's checks the laws speak of (`create_ok`,
`gz_bad`, `safe_all`, the command lines `c_args` and `x_args`).

## Laws

`LAWS.bend` states the tool's laws in full; `PROOF.bend` proves them from
the files in `proof/`, over the real `core.bend` (not a model), with
gralha-ustar's archive model (`T`) as the specification of the bytes.
tar c checks the world before writing anything (`Wo.create_ok`: each name
safe, relative, not empty, no `..`, at most 4096 bytes and named once; each
archive, members and its two zero blocks, at most 2^62 bytes); the one remaining
condition is that the world's files are byte strings (`T.xmembers_ok`).

- `tar_real`: tar c (cf, or czf at any level and thread count) that did not
  die, then tar x, gives the world back:
  `{Tar.run_extract(Tar.run_create(world, Wo.names(world), gz, level, threads), gz) == world : List<&2, Tar.Wf>}`
  given `T.xmembers_ok(Wo.members(world))` and
  `Tar.create_died(world, Wo.names(world), gz, level, threads) == False{}`.
- `tar_dies`: tar c dies exactly when the check fails:
  `{Tar.create_died(world, Wo.names(world), gz, level, threads) == Bool.not(Wo.create_ok(world)) : Bool}`.
- `tar_check`: when the check fails it dies, for any world:
  `{Tar.create_died(world, Wo.names(world), gz, level, threads) == True{} : Bool}` given `Wo.create_ok(world) == False{}`.
- `tar_dead_empty`: a tar c that died wrote nothing:
  `{Tar.run_create(world, names, gz, level, threads) == [] : List<&2, U32>}`.
- `tar_total`: tar x of any bytes stops within its 2^32 requests:
  `{Tar.extract_done(bytes, gz) == True{} : Bool}`.
- `tar_safe`: every file tar x writes has a safe relative name:
  `{Wo.safe_all(Tar.run_extract(bytes, gz)) == True{} : Bool}`.
- `tar_gz_bad`: gzip'd input that gralha-gzip-frame's SPEC calls damaged
  (`G.Damaged`: a member whose CRC-32 or ISIZE disagrees with its data, or
  bytes that cannot begin a member, or a member whose CM is not 8 or whose
  FLG sets a reserved bit, or one with FHCRC set whose header CRC16 is not
  its header's) makes tar x die, reporting it with exit
  1: `{Tar.extract_died(bytes, gz) == True{} : Bool}` given
  `G.Damaged<bytes, out>` (bytes and out at most 1 GiB, bytes are bytes)
  and `Wo.gz_in(bytes, gz) == True{}`. Files written before the damage was
  read may remain.
- `tar_bad_header`: a member whose header checksum fails (read as kind
  `Ustar.bad_kind()`) stops the walk there with the files written before it:
  `{Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}`.
- `tar_cli`: from the command line, `tar -c[z][v][0-9]f F names` then
  `tar -x[z][v]f F` on that world gives the world back:
  `{Tar.cli_extract(Tar.cli_create(world, Wo.c_args(z, cv, k, f, Wo.names(world)), threads), Wo.x_args(z, xv, f)) == world : List<&2, Tar.Wf>}`
  (F a file of its own, not `-` or `/dev/stdout`; tar_real's conditions).

gralha-crc32 and gralha-gzip-frame are reached only through their laws
(their `LAWS.bend`, filled by their `PROOF.bend`): crc32's `fast`,
`segment` and `append` give tar cz's CRC across its batches
(`proof/crcb.bend`) and `keeps` the array it hands back (`gzb.bend`); gzip-frame's `member` gives
the gzip stream tar cz writes (`gzl6.bend`), and `gzip`, `verified_at`,
`rejected` and `size` the reading side (`tgz.bend`, `gx.bend`,
`xb.bend`). gralha-deflate is reached only through its laws too:
`compress_depth` (compress reads only the packed bytes, at any depth with
room: `gzm.bend`), `compress_parts` (a batch of at most 60 chunks gives
fewer than 64 parts: `pg5.bend`) and `stream_cons` (the stream's bytes,
batch by batch: `gzl4.bend`). gralha-ustar is reached only through its
laws as well: `read_header`, `read_pax` and `read_end` (header_at_x and
header_at read each member's header and the trailer back from the packed
archive: `wkx.bend`, `wk1.bend`), `head_len`, `record_len`, `padding` and
`padded` (a member's head and padding sizes: `wkx.bend`, `xm.bend`),
`head_bytes` (the head is bytes: `pd4.bend`, `xm.bend`), `head_magic`
(the archive does not start with gzip's magic: `xm.bend`), and `archive`
and `archive_bytes` (the model's tgz round trip: `tgz.bend`). No proof
here imports a library's `proof/` files. Generic Nat/list lemmas come from
gralha-proof-kit (a lemma library by design); `proof/md.bend` is the
members as Data, for the walk's inductions.
`proof/tgz.bend` also proves the model's tgz round trip from
gralha-gzip-frame's law `gzip`.

Check:

    make proofs                      # bend PROOF.bend: ALL PROOFS CHECK
    # on the cluster, from ../bend2-libs:
    BEND2=<stock bend2> bun tools/rchk.ts ../bend2-tar-demo/PROOF.bend

On BendHub the tool is `gralha-tar-tool`, published from `PACKAGE.bend` (the
proofs plus the IO driver `tar.bend`) by bend2-libs'
`tools/publish-proved.sh`, which rewrites the `../bend2-libs/<dir>/`
imports into the gralha packages; `import gralha-tar-tool@0.2.0.0/core.bend as
Tar` gives the pure core. Its proofs need a Bend whose Base has
`Nat.mod.go` (bendlang/bend#2173, 2026-11-18; `bend update`).

Tests: `make smoke` (above), `make integrity` (corrupted archives make
tar x and tar t exit 1), and `tests/compare.sh TAR_BINARY`, which archives a
three-file world (two gzip batches at one worker) with the binary and with
`run_create` (`tests/check.bend`), compares the archives byte for byte, and
checks that `run_extract` gives the world back.
