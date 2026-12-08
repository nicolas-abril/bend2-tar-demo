# tar cz's CRC: the CRC32 tar cz writes in the trailer is the CRC-32 of
# the archive's bytes, Crc32.list (crcb's CF, the fold over the batches,
# and gralha-crc32's crcp LST).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../core.bend as Tar
import ../world.bend as Wo
import ./crcb.bend as CB
import ./gzl2.bend as GZ2
import ./gzl6.bend as G6
import ./cf.bend as CFm
import ./pc.bend as PC
import ../../bend2-libs/crc32/proof/crcp.bend as Cp

# Exported: the CRC tar cz writes is the archive's CRC-32 (Crc32.list,
# the register fold over its bytes)
def CRT(+W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {GZ2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool}) -> {G6.crcT(nb, W, th) == Crc32.list(0, T.xarchive(Wo.members(W))) : U32}:
  +e = Equal.trans(U32, G6.crcT(nb, W, th), U32.xor(Cp.clm(U32.xor(0, 4294967295), R.all_bytes(G6.bsT(nb, W, th))), 4294967295), U32.xor(Cp.clm(U32.xor(0, 4294967295), T.xarchive(Wo.members(W))), 4294967295),
    CB.CF(nb, G6.d0(W, th), PC.g0(W), [], 0, Cp.tl2(0), {==}, 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), CFm.hd(th), CFm.h2(th), {==}, hk),
    Equal.cong(List<&2, U32>, U32, x => U32.xor(Cp.clm(U32.xor(0, 4294967295), x), 4294967295), R.all_bytes(G6.bsT(nb, W, th)), T.xarchive(Wo.members(W)), G6.GZA(W, th, nb, hk, hW)))
  Equal.trans(U32, G6.crcT(nb, W, th), U32.xor(Cp.clm(U32.xor(0, 4294967295), T.xarchive(Wo.members(W))), 4294967295), Crc32.list(0, T.xarchive(Wo.members(W))), e, Cp.LST(0, T.xarchive(Wo.members(W))))
