# tar cz's CRC: the CRC32 tar cz writes in the trailer is the CRC-32 of
# the archive's bytes, Crc32.list (crcb's CF, over the batches).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../world.bend as Wo
import ./crcb.bend as CB
import ./gzl2.bend as GZ2
import ./gzl6.bend as G6
import ./cf.bend as CFm
import ./pc.bend as PC
import ./fm.bend as M
import ./gzl1.bend as G1
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Exported: the CRC tar cz writes is the archive's CRC-32 (Crc32.list,
# the register fold over its bytes)
def CRT(+W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {GZ2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool}) -> {G6.crcT(nb, W, th) == Crc32.list(0, T.xarchive(Wo.members(W))) : U32}:
  Equal.trans(U32, G6.crcT(nb, W, th), Crc32.list(0, R.all_bytes(G6.bsT(nb, W, th))), Crc32.list(0, T.xarchive(Wo.members(W))),
    CB.CF(nb, G6.d0(W, th), PC.g0(W), [], 0, CB.tl2(0), {==}, 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), CFm.hd(th), CFm.h2(th), {==}, hk),
    Equal.cong(List<&2, U32>, U32, x => Crc32.list(0, x), R.all_bytes(G6.bsT(nb, W, th)), T.xarchive(Wo.members(W)), G6.GZA(W, th, nb, hk, hW)))

# The gzip stream tar cz writes is a gzip of the archive
# -----------------------------------------------------

# at most nb batches
def PBC(d: Bool, x: List<&1, List<&2, U32>>, +n: Nat, +h: {Nat.is_lt(Bt.batch_count(x), 1n+n) == True{} : Bool}) -> {Nat.is_lt(Bt.batch_count(GZ2.pick_bs(d, x)), 1n+n) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      h

def BCN(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> {Nat.is_lt(Bt.batch_count(GZ2.bsF(nb, g, H, dc, pay, W)), 1n+nb) == True{} : Bool}:
  match nb:
    case 0n:
      {==}
    case 1n+(+n):
      PBC(M.pf.done(G1.fr(g, H, dc, pay, W)), GZ2.bsF(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, pay, W), n, BCN(n, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, pay, W))

# the relation carried over equal bytes and CRC (all abstract)
def TRV(+level: U32, -bs: List<&1, List<&2, U32>>, -a: List<&2, U32>, -X: List<&2, U32>, +e: {a == X : List<&2, U32>}, -c: U32, +ec: {Crc32.list(0, X) == c : U32},
    v: G.Gzip<GR.gz_stream(level, Crc32.list(0, a), bs, U32.from_nat(Pk.lenn(a))), BL.bytes(a)>) -> G.Gzip<GR.gz_stream(level, c, bs, U32.from_nat(Pk.lenn(X))), BL.bytes(X)>:
  %ec : G.Gzip<GR.gz_stream(level, _, bs, U32.from_nat(Pk.lenn(X))), BL.bytes(X)>
  %e : G.Gzip<GR.gz_stream(level, Crc32.list(0, _), bs, U32.from_nat(Pk.lenn(_))), BL.bytes(_)>
  v

# Exported: tar cz's stream is a gzip (gralha-gzip-frame's SPEC) of the
# archive's bytes, its ISIZE the archive's size mod 2^32 (the law
# conforms_u64; no bound on the size or the batch count)
def GZV(+level: U32, +W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {GZ2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W))))), BL.bytes(T.xarchive(Wo.members(W)))>:
  TRV(level, G6.bsT(nb, W, th), R.all_bytes(G6.bsT(nb, W, th)), T.xarchive(Wo.members(W)), G6.GZA(W, th, nb, hk, hW), G6.crcT(nb, W, th), Equal.sym(U32, G6.crcT(nb, W, th), Crc32.list(0, T.xarchive(Wo.members(W))), CRT(W, th, nb, hk, hW)),
    GzL.conforms_u64(level, G6.bsT(nb, W, th), G6.GZF(W, th, nb, hk), G6.GZN(W, th, nb, hk)))
