# tar x of the world's plain archive: px16's XPN (the create side's
# runs are rcc.bend's).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./wk1.bend as W1
import ./px16.bend as P16

# tar x of the world's plain archive (below 2^63 bytes) gives the world back
def XPW(+xv: Bool, +W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool}, +hL: {Nat.is_lt(Pk.lenn(T.xarchive(Wo.members(W))), Arr.AR.P2(63n)) == True{} : Bool})
    -> {Tar.run_extract_v(T.xarchive(Wo.members(W)), False{}, xv) == W : List<&2, Tar.Wf>}:
  P16.XPN(xv, W, ok, nl, sn, hL)
