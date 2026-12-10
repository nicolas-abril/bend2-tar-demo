# tar cz's stream is below 2^64 bytes (the bound gralha-gzip-frame's
# source_complete reads): the law size_any (2|gz| <= 3N + 183J + 36) with
# the archive at most 2^62 bytes (N <= P = 2^62, pd4's LA) and at most 2^44
# batches (J < K = 2^54, gxk's BCN). gexp's FIT wants N < P; at most P is
# enough here (FITE: 2|gz| < 4 + 4P + P <= 8P). Every 2^k stays a U64.up
# whose exponent is related to another only through Nx.upa and a small
# equation between exponents, so no closed big Nat is ever expanded.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/proof/nat.bend as Nx
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/deflate/proof/ssz.bend as Sz
import ../../bend2-libs/deflate/proof/stl2.bend as St2
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/proof/gexp.bend as Gx
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../core.bend as Tar
import ../world.bend as Wo
import ./pc.bend as PC
import ./gzl2.bend as G2
import ./gzl6.bend as G6
import ./gxk.bend as GK
import ./pd4.bend as PD4

# Powers of two
# -------------

def P2U(k: Nat) -> {Arr.AR.P2(k) == U64.up(k, 1n) : Nat}:
  Equal.sym(Nat, U64.up(k, 1n), Arr.C4.Nat.up(k, 1n), Nx.upE(k, 1n))

def DUB(+y: Nat) -> {Nat.is_lt(y, 1n+Nat.double(y)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(y, 1n+Nat.double(y)), Nat.is_lt(y, 1n+Nat.add(y, y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(y, 1n+z), Nat.double(y), Nat.add(y, y), Nt.dbl.add(y)), Nt.le.addr(y, y))

# x <= 2^d x
def GEU(d: Nat, +x: Nat) -> {Nat.is_lt(x, 1n+U64.up(d, x)) == True{} : Bool}:
  match d:
    case 0n:
      Nt.le.refl(x)
    case 1n+(+p):
      Nt.le.trans(x, U64.up(p, x), Nat.double(U64.up(p, x)), GEU(p, x), DUB(U64.up(p, x)))

# 0 < x: x < 2^(1+d) x
def LTU(+d: Nat, +x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(x, U64.up(1n+d, x)) == True{} : Bool}:
  Nt.lt.s.dbl(x, U64.up(d, x), GEU(d, x), Nt.lt.le(x, 0n, U64.up(d, x), h, GEU(d, x)))

def ONEU(+k: Nat) -> {Nat.is_lt(1n, U64.up(1n+k, 1n)) == True{} : Bool}:
  Nt.lt.s.dbl(1n, U64.up(k, 1n), Nx.pos0(k), Nx.pos0(k))

# The bound
# ---------

# 1 < P: 4 + P <= 4P
def F5(P: Nat, +h: {Nat.is_lt(1n, P) == True{} : Bool}) -> {Nat.is_lt(4n+P, 1n+U64.up(2n, P)) == True{} : Bool}:
  match P:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(4n, 1n+U64.up(2n, 0n)) == True{} : Bool}, h)
    case 1n+P1:
      match P1:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(5n, 1n+U64.up(2n, 1n)) == True{} : Bool}, h)
        case 1n+(+p):
          Nt.lt.succ(p, 2n+U64.up(2n, p), Nt.lt.succ(p, 1n+U64.up(2n, p), GEU(2n, p)))

# (4 + U) + P <= 2U, from 4 + P <= U
def F4(+U: Nat, +P: Nat, +h: {Nat.is_lt(4n+P, 1n+U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n+U, P), 1n+Nat.double(U)) == True{} : Bool}:
  +v = Nat.add(U, 4n+P)
  +e = Equal.trans(Nat, v, Nat.add(4n+P, U), 4n+Nat.add(U, P), Arr.C4.Nat.add_comm(U, 4n+P), Equal.cong(Nat, Nat, z => 4n+z, Nat.add(P, U), Nat.add(U, P), Arr.C4.Nat.add_comm(P, U)))
  +h1 = Nt.add.le.r(U, 4n+P, U, h)
  +h2 = Nt.le.rw(Nat.add(4n+U, P), v, Nat.add(U, U), Equal.sym(Nat, v, 4n+Nat.add(U, P), e), h1)
  Nt.le.rwb(Nat.add(4n+U, P), Nat.add(U, U), Nat.double(U), Equal.sym(Nat, Nat.double(U), Nat.add(U, U), Nt.dbl.add(U)), h2)

# 2 G <= 3 N + 183 J + 36, N <= P, J < K, 256 K = P, 4 P = T, 1 < P: G < T
def FITE(+G: Nat, +N: Nat, +J: Nat, +P: Nat, +K: Nat, +T: Nat, +hT: {U64.up(2n, P) == T : Nat}, +hK: {U64.up(8n, K) == P : Nat}, +hP: {Nat.is_lt(1n, P) == True{} : Bool},
    +hG: {Nat.is_lt(Nat.double(G), 1n+Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n)) == True{} : Bool},
    +hN: {Nat.is_lt(N, 1n+P) == True{} : Bool}, +hJ: {Nat.is_lt(J, K) == True{} : Bool}) -> {Nat.is_lt(G, T) == True{} : Bool}:
  +dG = Nat.double(G)
  +dN = Nat.double(Nat.double(N))
  +uJ = U64.up(8n, J)
  +U = U64.up(2n, P)
  +S = Nat.add(Nat.add(St2.tri(N), St2.CB(J, 183n)), 36n)
  +S2 = Nat.add(Nat.add(dN, uJ), 36n)
  +X = Nat.add(4n+dN, Nat.add(256n, uJ))
  +Y = Nat.add(4n+U, P)
  +eS = Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n), Nat.add(Nat.add(St2.tri(N), Nat.mul(J, 183n)), 36n), S,
    Equal.cong(Nat, Nat, k => Nat.add(Nat.add(k, Nat.mul(J, 183n)), 36n), Nat.mul(3n, N), St2.tri(N), Sz.M3(N)),
    Equal.cong(Nat, Nat, k => Nat.add(Nat.add(St2.tri(N), k), 36n), Nat.mul(J, 183n), St2.CB(J, 183n), Sz.MC(J, 183n)))
  +h1 = Nt.le.rwb(dG, Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n), S, eS, hG)
  +h2 = Nt.add.le.l(Nat.add(St2.tri(N), St2.CB(J, 183n)), Nat.add(dN, uJ), 36n, Nt.add.le(St2.tri(N), St2.CB(J, 183n), dN, uJ, Gx.TRI4(N), Gx.CB8(J)))
  +hx = Nt.le.lt(dG, S2, X, Nt.le.trans(dG, S, S2, h1, h2), Gx.L36(dN, uJ))
  +a1 = Gx.UPLE(2n, N, P, hN)
  +e2 = Equal.trans(Nat, Nat.add(256n, uJ), Nat.add(U64.up(8n, 1n), uJ), U64.up(8n, 1n+J), {==}, Equal.sym(Nat, U64.up(8n, 1n+J), Nat.add(U64.up(8n, 1n), uJ), Nx.up1(8n, J)))
  +a2 = Nt.le.rw(Nat.add(256n, uJ), U64.up(8n, 1n+J), P, e2, Nt.le.rwb(U64.up(8n, 1n+J), U64.up(8n, K), P, hK, Gx.UPLE(8n, 1n+J, K, Gx.SUC(J, K, hJ))))
  +h4 = Nt.add.le(4n+dN, Nat.add(256n, uJ), 4n+U, P, a1, a2)
  +h5 = Nt.LTLE(dG, X, Y, hx, h4)
  +h6 = Nt.LTLE(dG, Y, Nat.double(U), h5, F4(U, P, F5(P, hP)))
  +h7 = Equal.trans(Bool, Nat.is_lt(G, U), Nat.is_lt(dG, Nat.double(U)), True{}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(G, U), Nat.cmp(dG, Nat.double(U)), Equal.sym(Cmp, Nat.cmp(dG, Nat.double(U)), Nat.cmp(G, U), Nt.dbl.cmp(G, U))), h6)
  Nt.lt.rw(G, G, T, {==}, Equal.trans(Bool, Nat.is_lt(G, T), Nat.is_lt(G, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(G, z), T, U, Equal.sym(Nat, U, T, hT)), h7))

# 4 2^62 = 2^64, 256 2^54 = 2^62, 2^54 = 2^10 2^44
def ET() -> {U64.up(2n, U64.up(1n+61n, 1n)) == U64.up(64n, 1n) : Nat}:
  Equal.trans(Nat, U64.up(2n, U64.up(1n+61n, 1n)), U64.up(Nat.add(2n, 1n+61n), 1n), U64.up(64n, 1n), Nx.upa(2n, 1n+61n, 1n), Equal.cong(Nat, Nat, k => U64.up(k, 1n), Nat.add(2n, 1n+61n), 64n, {==}))

def EK() -> {U64.up(8n, U64.up(1n+9n, U64.up(44n, 1n))) == U64.up(1n+61n, 1n) : Nat}:
  +Q = U64.up(44n, 1n)
  Equal.trans(Nat, U64.up(8n, U64.up(1n+9n, Q)), U64.up(Nat.add(8n, 1n+9n), Q), U64.up(1n+61n, 1n), Nx.upa(8n, 1n+9n, Q),
    Equal.trans(Nat, U64.up(Nat.add(8n, 1n+9n), Q), U64.up(Nat.add(Nat.add(8n, 1n+9n), 44n), 1n), U64.up(1n+61n, 1n), Nx.upa(Nat.add(8n, 1n+9n), 44n, 1n),
      Equal.cong(Nat, Nat, k => U64.up(k, 1n), Nat.add(Nat.add(8n, 1n+9n), 44n), 1n+61n, {==})))

# tar cz's stream at a batch bound nb = 2^44, nb kept abstract (bsT
# matches on it: a closed 2^44 would be expanded)
def GZHg(+level: U32, +W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +nb: Nat, +enb: {nb == U64.up(44n, 1n) : Nat},
    +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W)))))), U64.up(64n, 1n)) == True{} : Bool}:
  +n = U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W))))
  +G = Pk.lenn(GR.gz_stream(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), n))
  +A = T.xarchive(Wo.members(W))
  +N = Pk.lenn(R.all_bytes(G6.bsT(nb, W, th)))
  +J = Bt.batch_count(G6.bsT(nb, W, th))
  +P = U64.up(1n+61n, 1n)
  +Q = U64.up(44n, 1n)
  +K = U64.up(1n+9n, Q)
  +sa = GzL.size_any(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), n, G6.GZF(W, th, nb, hk))
  +eA = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), R.all_bytes(G6.bsT(nb, W, th)), A, G6.GZA(W, th, nb, hk, PD4.hW(W, ok)))
  +hA = Nt.le.rwb(Pk.lenn(A), Arr.AR.P2(1n+61n), P, P2U(1n+61n), PD4.LA(W, ok))
  +hN = Nt.le.rw(N, Pk.lenn(A), P, eA, hA)
  +hJ0 = Nt.le.rwb(J, nb, Q, enb, GK.BCN(nb, PC.g0(W), [], 0, PC.pay(th), W))
  +hJ = Nt.le.lt(J, Q, K, hJ0, LTU(9n, Q, Nx.pos0(44n)))
  FITE(G, N, J, P, K, U64.up(64n, 1n), ET(), EK(), ONEU(61n), sa, hN, hJ)

# Exported: tar cz's stream of a world that passed the check (its 2^44
# batches) is below 2^64 bytes
def GZH(+level: U32, +W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool},
    +hk: {G2.gzok(Arr.AR.P2(44n), PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, G6.crcT(Arr.AR.P2(44n), W, th), G6.bsT(Arr.AR.P2(44n), W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W)))))), U64.up(64n, 1n)) == True{} : Bool}:
  GZHg(level, W, th, ok, Arr.AR.P2(44n), P2U(44n), hk)
