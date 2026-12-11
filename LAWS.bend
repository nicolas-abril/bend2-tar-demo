# The tar tool's laws: the round trip and the checks of the real tool
# (core.bend, run against world.bend's pure world), over gralha-ustar's
# archive model (T.xmembers_ok) and header reader. PROOF.bend proves each
# with a def of the same name; `bend PROOF.bend` prints ALL PROOFS CHECK
# once all of them hold.
import Base
import ../bend2-libs/ustar/tar.bend as T
import ../bend2-libs/ustar/ustar.bend as Ustar
import ./core.bend as Tar
import ./world.bend as Wo
import ../bend2-libs/gzip-frame/SPEC.bend as G
import ../bend2-libs/deflate/SPEC.bend as Sp
import ../bend2-libs/byte-words/lists.bend as BL
import ../bend2-libs/proof-kit/packed.bend as Pk
import ../bend2-libs/u64/u64.bend as U64

# tar c / tar x, the real tool (core.bend). Before writing anything,
# tar c checks the world's names (Wo.create_ok, world.bend): each name
# is safe (relative, not empty, no ".." component), at most 4096 bytes and
# named once; and the archive is at most 2^62 bytes (files of any size
# below that; sizes and offsets are 64-bit). A name over 100 bytes, or one that starts with gzip's magic (which
# tar x would take for a gzip'd archive), goes in a pax 'x' header before
# its member. If the check fails, tar c dies with a message, having
# written nothing. The one remaining condition is that the world's files
# are byte strings (T.xmembers_ok: no NUL in a name, every character and
# data byte below 256). tar x checks every header's checksum and, for
# gzip'd input, the trailer's CRC32 and ISIZE; tar c's archives pass both.
#
# tar c (cf, or czf at any level and thread count) that did not die, then
# tar x (xf, xzf), gives the world back ...
law tar_real:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
  for alive: {Tar.create_died(world, Wo.names(world), gz, level, threads) == False{} : Bool}
  {Tar.run_extract(Tar.run_create(world, Wo.names(world), gz, level, threads), gz) == world : List<&2, Tar.Wf>}

# ... tar c dies exactly when the check fails ...
law tar_dies:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
  {Tar.create_died(world, Wo.names(world), gz, level, threads) == Bool.not(Wo.create_ok(world)) : Bool}

# ... and when it fails, for any world, with no other condition ...
law tar_check:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for bad: {Wo.create_ok(world) == False{} : Bool}
  {Tar.create_died(world, Wo.names(world), gz, level, threads) == True{} : Bool}

# ... and a tar c that died wrote nothing, for any world and names.
law tar_dead_empty:
  for world: List<&2, Tar.Wf>
  for names: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for dead: {Tar.create_died(world, names, gz, level, threads) == True{} : Bool}
  {Tar.run_create(world, names, gz, level, threads) == [] : List<&2, U32>}

# tar x of any bytes, plain or gzip'd (gz; gzip'd input is detected by its
# magic either way), stops within its 2^88 requests (the walk's fuel is
# (size + 1) 2^20 looks at the window: a Nat of at most 2^20 looks between
# yields, and a U64 count of yields set to the input's size) ...
law tar_total:
  for bytes: List<&2, U32>
  for gz: Bool
  {Tar.extract_done(bytes, gz) == True{} : Bool}

# ... and every file it writes has a safe relative name (Tar.name_ok: no
# leading '/', not empty, no ".." component). tar x drops leading '/'s,
# skips (with a message) names that are then empty or have a ".."
# component, and skips every entry that is not a regular file.
law tar_safe:
  for bytes: List<&2, U32>
  for gz: Bool
  {Wo.safe_all(Tar.run_extract(bytes, gz)) == True{} : Bool}

# tar x checks what it reads. gzip'd input (z, or gzip's magic: Wo.gz_in)
# is decoded in one pass as the walk reads it, each gzip member checked
# against its own trailer as it ends: input that gralha-gzip-frame's
# SPEC.bend calls damaged (G.Damaged: no bytes; members, perhaps none, then
# bytes that cannot begin a member; members then one whose CM is not 8
# or FLG sets a reserved bit; members then one with FHCRC set whose header
# CRC16 is not its header's; or members then one whose CRC32 or
# ISIZE is not its data's, then anything), it and what its members up to
# the damage decompress to below 2^64 bytes, makes tar x die (it reports the
# damage and exits 1). Files written before the damage was read may
# remain; nothing is claimed about them (a member's CRC is only known at
# its end) ...
# (Restated for streaming, approved by Nico: it was "dies having written
# nothing", when tar x decoded the whole input before writing.)
law tar_gz_bad:
  for bytes: List<&2, U32>
  for gz: Bool
  for out: List<&2, U32>
  for v: G.Damaged<bytes, out>
  for isb: {Sp.is_bytes(bytes) == True{} : Bool}
  for hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for gin: {Wo.gz_in(bytes, gz) == True{} : Bool}
  {Tar.extract_died(bytes, gz) == True{} : Bool}

# ... and a member whose header checksum fails (Ustar.header_at reads it as
# kind Ustar.bad_kind(), no type byte being that large) stops the walk at
# that member, as GNU tar does: the run, at any fuel, ends with the files
# written before it, and nothing of it or after it.
law tar_bad_header:
  for fuel: Nat
  for f: Nat
  for a: Array<U32>
  for name: String
  for size: U64.U64
  for off: U32
  for n: U32
  for extract: Bool
  for verbose: Bool
  for files: List<&2, Tar.Wf>
  {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}

# The command line: tar -c[z][v][0-9]f F names (z gzip, v verbose, a level
# digit, the world's names), run from boot's args, writes its archive into
# the world as the file F; tar -x[z][v]f F, run from its args on that world,
# writes the world's files back, verbose or not. F is a file of its own (not
# "-" or the standard output). The conditions are tar_real's: byte strings,
# and a tar c that did not die (it dies exactly when the check fails).
law tar_cli:
  for z: Bool
  for cv: Bool
  for k: Nat
  for xv: Bool
  for world: List<&2, Tar.Wf>
  for threads: U32
  for f: String
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
  for dash: {String.eq(f, "-") == False{} : Bool}
  for out: {String.eq(f, "/dev/stdout") == False{} : Bool}
  for alive: {Tar.cli_create_died(world, Wo.c_args(z, cv, k, f, Wo.names(world)), threads) == False{} : Bool}
  {Tar.cli_extract(Tar.cli_create(world, Wo.c_args(z, cv, k, f, Wo.names(world)), threads), Wo.x_args(z, xv, f)) == world : List<&2, Tar.Wf>}
