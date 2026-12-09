# tar x's two stops on bad input (LAWS' tar_gz_bad, tar_bad_header).
# Damaged gzip'd input: tar x dies (GZBAD), streaming in lockstep with
# gzip-frame's drive, which the library's law source_rejected says ends
# bad on that input (gb1-gb5, mg). A header whose checksum fails reads as
# kind Ustar.bad_kind(), and the walk dies there with the files it wrote
# before it (BADH).
import Base
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/byte-words/lists.bend as BL
import ../core.bend as Tar
import ../world.bend as Wo
import ./gb4.bend as Gb4
import ./gb5.bend as Gb5

# Bad gzip input
# --------------

# gzip-frame's law source_rejected (LAWS.bend), stated on the library's
# stream branch and not yet proved there: a TODO until it lands, then
# GzL.source_rejected (import gzip-frame's LAWS.bend and PROOF.bend)
def SRJ() -> Gb4.REJ():
  ?TODO

# Exported: tar x of damaged gzip'd input dies
def GZBAD(+bytes: List<&2, U32>, gz: Bool, +out: List<&2, U32>, v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +okz: {BL.large(bytes) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +gin: {Wo.gz_in(bytes, gz) == True{} : Bool}) -> {Tar.extract_died(bytes, gz) == True{} : Bool}:
  Gb5.GZB(SRJ(), bytes, gz, out, v, isb, okz, ok, gin)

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
