# tar x's stop at a bad header (LAWS' tar_bad_header): a header whose
# checksum fails reads as kind Ustar.bad_kind(), and the walk dies there
# with the files it wrote before it (BADH). (tar_gz_bad, restated for
# streaming, is to be proved over gzip-frame's source_rejected; the
# whole-input proof it had is git show 56c0238:proof/xb.bend.)
import Base
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../core.bend as Tar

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
