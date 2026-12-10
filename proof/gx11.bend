# tar x -z of good input: the numbers. The walk's first budget is
# bud(xinner(S), S) = 2^20 (|z| + 1) (S = |z|); it must exceed the
# invariant's potential 4 (2 G + H) at the source's fuel G = 4 |z| + 2^20
# (law source_complete's) and the archive's H members. FUEL: so it does
# for |z| >= 16 (Z16: a gzip member's 10-byte header and 8-byte trailer)
# and H <= 2^6 |z| (HB6: each member is 512 bytes or more of the archive,
# MN9, and the archive is at most 2^15 |z| bytes, gralha-gzip-frame's law
# output_bound). BUD: 2^20 (|z| + 1) is the budget.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/proof/nat.bend as Nx
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../core.bend as Tar
import ../world.bend as Wo
import ./fi.bend as Fi
import ./sf.bend as Sf
import ./px1.bend as P1
import ./px14.bend as P14
import ./px16.bend as P16
import ./pd4.bend as PD
import ./gxs.bend as Gxs
import ./gx1.bend as GX1

# Arithmetic
# ----------

def ADDZ(x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(p, 0n), p, ADDZ(p))

# 4 x as a product
def M4(+x: Nat) -> {Nat.mul(4n, x) == P1.q4(x) : Nat}:
  +d = Nat.double(x)
  Equal.trans(Nat, Nat.mul(4n, x), Nat.add(x, Nat.add(x, Nat.add(x, x))), P1.q4(x),
    Equal.cong(Nat, Nat, y => Nat.add(x, Nat.add(x, Nat.add(x, y))), Nat.add(x, 0n), x, ADDZ(x)),
    Equal.trans(Nat, Nat.add(x, Nat.add(x, Nat.add(x, x))), Nat.add(Nat.add(x, x), Nat.add(x, x)), P1.q4(x),
      Equal.sym(Nat, Nat.add(Nat.add(x, x), Nat.add(x, x)), Nat.add(x, Nat.add(x, Nat.add(x, x))), Arr.C4.Nat.add_assoc(x, x, Nat.add(x, x))),
      Equal.trans(Nat, Nat.add(Nat.add(x, x), Nat.add(x, x)), Nat.add(d, d), P1.q4(x),
        Equal.cong(Nat, Nat, y => Nat.add(y, y), Nat.add(x, x), d, Equal.sym(Nat, d, Nat.add(x, x), Nt.dbl.add(x))),
        Equal.sym(Nat, Nat.double(d), Nat.add(d, d), Nt.dbl.add(d)))))

# N >= k: N = k + M
def SUBK.k(+k: Nat, +N: Nat, r: Sigma<&1, &1, Nat, M => {N == Nat.add(k, M) : Nat}>) -> Sigma<&1, &1, Nat, M => {1n+N == Nat.add(1n+k, M) : Nat}>:
  match r:
    case (+M, +e):
      (M, Equal.cong(Nat, Nat, y => 1n+y, N, Nat.add(k, M), e))

def SUBK(k: Nat, N: Nat, +h: {Nat.is_lt(N, k) == False{} : Bool}) -> Sigma<&1, &1, Nat, M => {N == Nat.add(k, M) : Nat}>:
  match k, N:
    case 0n, N:
      (N, {==})
    case 1n+j, 0n:
      Arr.C1.Bool.clash.tf(Sigma<&1, &1, Nat, M => {0n == Nat.add(1n+j, M) : Nat}>, h)
    case 1n+(+j), 1n+(+m):
      SUBK.k(j, m, SUBK(j, m, h))

# 2 x <= 2 y gives x <= y
def DINV(+x: Nat, +y: Nat, +h: {Nat.is_lt(Nat.double(x), 1n+Nat.double(y)) == True{} : Bool}) -> {Nat.is_lt(x, 1n+y) == True{} : Bool}:
  Nt.nlt.le(x, y, Equal.trans(Bool, Nat.is_lt(y, x), Nat.is_lt(Nat.double(y), Nat.double(x)), False{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(y, x), Nat.cmp(Nat.double(y), Nat.double(x)), Equal.sym(Cmp, Nat.cmp(Nat.double(y), Nat.double(x)), Nat.cmp(y, x), Nt.dbl.cmp(y, x))),
    Nt.le.flip(Nat.double(x), Nat.double(y), h)))

# n 1 == n
def MUL1(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 1n+y, Nat.mul(p, 1n), p, MUL1(p))

# n (2 x) == 2 (n x)
def MULD(n: Nat, +x: Nat) -> {Nat.mul(n, Nat.double(x)) == Nat.double(Nat.mul(n, x)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(Nat.double(x), Nat.mul(p, Nat.double(x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(p, x))), Nat.double(Nat.add(x, Nat.mul(p, x))),
        Equal.cong(Nat, Nat, y => Nat.add(Nat.double(x), y), Nat.mul(p, Nat.double(x)), Nat.double(Nat.mul(p, x)), MULD(p, x)),
        Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(p, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(p, x))), Arr.C4.Nat.double_add(x, Nat.mul(p, x))))

# n 2^k == 2^k n
def MUP(k: Nat, +n: Nat) -> {Nat.mul(n, U64.up(k, 1n)) == U64.up(k, n) : Nat}:
  match k:
    case 0n:
      MUL1(n)
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(n, Nat.double(U64.up(p, 1n))), Nat.double(Nat.mul(n, U64.up(p, 1n))), Nat.double(U64.up(p, n)),
        MULD(n, U64.up(p, 1n)),
        Equal.cong(Nat, Nat, y => Nat.double(y), Nat.mul(n, U64.up(p, 1n)), U64.up(p, n), MUP(p, n)))

# 2^a 2^b v == 2^c v, a + b = c
def UPA(+a: Nat, +b: Nat, +c: Nat, +ec: {Nat.add(a, b) == c : Nat}, +v: Nat) -> {U64.up(a, U64.up(b, v)) == U64.up(c, v) : Nat}:
  Equal.trans(Nat, U64.up(a, U64.up(b, v)), U64.up(Nat.add(a, b), v), U64.up(c, v), Nx.upa(a, b, v), Equal.cong(Nat, Nat, k => U64.up(k, v), Nat.add(a, b), c, ec))

# 2^a 2^b x == 2^b 2^a x
def USW(+a: Nat, +b: Nat, +x: Nat) -> {U64.up(a, U64.up(b, x)) == U64.up(b, U64.up(a, x)) : Nat}:
  Equal.trans(Nat, U64.up(a, U64.up(b, x)), U64.up(Nat.add(a, b), x), U64.up(b, U64.up(a, x)), Nx.upa(a, b, x),
    Equal.trans(Nat, U64.up(Nat.add(a, b), x), U64.up(Nat.add(b, a), x), U64.up(b, U64.up(a, x)),
      Equal.cong(Nat, Nat, k => U64.up(k, x), Nat.add(a, b), Nat.add(b, a), Nt.add.comm(a, b)),
      Equal.sym(Nat, U64.up(b, U64.up(a, x)), U64.up(Nat.add(b, a), x), Nx.upa(b, a, x))))

# 2^d a <= 2^d b gives a <= b
def UPINV(d: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(U64.up(d, a), 1n+U64.up(d, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n+(+p):
      UPINV(p, a, b, DINV(U64.up(p, a), U64.up(p, b), h))

# 2^(2+e) as 2^e grown (e a variable: no closed power is compared)
def QQU(+e: Nat, +k: Nat, +ek: {k == Nat.add(2n, e) : Nat}) -> {Arr.AR.P2(k) == U64.up(2n, U64.up(e, 1n)) : Nat}:
  %Equal.sym(Nat, k, Nat.add(2n, e), ek) : {Arr.AR.P2(_) == U64.up(2n, U64.up(e, 1n)) : Nat}
  Gxs.P2U(Nat.add(2n, e))

# The fuel
# --------

# the source's fuel 4 N + P20 and H members against 2^20 (N + 1), for
# N = 16 + M and H <= 2^6 N (c = 2^18, P20 = 4 c, 2^11 < c)
def FUELG(+c: Nat, +N: Nat, +H: Nat, +M: Nat, +eN: {N == Nat.add(U64.up(4n, 1n), M) : Nat}, +hH: {Nat.is_lt(H, 1n+U64.up(6n, N)) == True{} : Bool},
    +P20: Nat, +e20: {P20 == U64.up(2n, c) : Nat}, +e18: {U64.up(18n, 1n) == c : Nat}, +e164: {U64.up(18n, U64.up(4n, 1n)) == U64.up(4n, c) : Nat},
    +h11: {Nat.is_lt(U64.up(7n, U64.up(4n, 1n)), c) == True{} : Bool})
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), P20), H, 0n), U64.up(20n, Nat.add(N, 1n))) == True{} : Bool}:
  -Nn = Nat
  +K = U64.up(4n, 1n)
  +G0 = Nat.add(Nat.mul(4n, N), P20)
  +dG = Nat.double(G0)
  +p = U64.up(3n, N)
  +p6 = U64.up(6n, N)
  +p7 = U64.up(7n, N)
  +c3 = U64.up(3n, c)
  +c4 = U64.up(4n, c)
  +p18 = U64.up(18n, M)
  +s = Nat.add(dG, H)
  +y = U64.up(18n, Nat.add(N, 1n))
  +X = Nat.add(c, p18)
  +eG = Equal.trans(Nn, dG, Nat.double(Nat.add(P1.q4(N), U64.up(2n, c))), Nat.add(p, c3),
    Equal.trans(Nn, dG, Nat.double(Nat.add(P1.q4(N), P20)), Nat.double(Nat.add(P1.q4(N), U64.up(2n, c))),
      Equal.cong(Nn, Nn, x => Nat.double(Nat.add(x, P20)), Nat.mul(4n, N), P1.q4(N), M4(N)),
      Equal.cong(Nn, Nn, x => Nat.double(Nat.add(P1.q4(N), x)), P20, U64.up(2n, c), e20)),
    Arr.C4.Nat.double_add(P1.q4(N), U64.up(2n, c)))
  +h1 = Equal.trans(Bool, Nat.is_lt(s, 1n+Nat.add(Nat.add(p, c3), p6)), Nat.is_lt(s, 1n+Nat.add(dG, p6)), True{},
    Equal.cong(Nn, Bool, x => Nat.is_lt(s, 1n+Nat.add(x, p6)), Nat.add(p, c3), dG, Equal.sym(Nn, dG, Nat.add(p, c3), eG)), Nt.add.le.r(dG, H, p6, hH))
  +eR = Equal.trans(Nn, Nat.add(Nat.add(p, c3), p6), Nat.add(Nat.add(c3, p), p6), Nat.add(c3, Nat.add(p, p6)),
    Equal.cong(Nn, Nn, x => Nat.add(x, p6), Nat.add(p, c3), Nat.add(c3, p), Nt.add.comm(p, c3)),
    Arr.C4.Nat.add_assoc(c3, p, p6))
  +h2 = Nt.le.rwb(s, Nat.add(Nat.add(p, c3), p6), Nat.add(c3, Nat.add(p, p6)), eR, h1)
  +hp = Nt.le.rwb(p, U64.up(3n, p), p6, UPA(3n, 3n, 6n, {==}, N), Gxs.GEU(3n, p))
  +h3 = Nt.le.rwb(Nat.add(p, p6), Nat.add(p6, p6), p7, Equal.sym(Nn, p7, Nat.add(p6, p6), Nt.dbl.add(p6)), Nt.add.le.l(p, p6, p6, hp))
  +q7 = Nat.add(U64.up(7n, K), U64.up(7n, M))
  +e7 = Equal.trans(Nn, p7, U64.up(7n, Nat.add(K, M)), q7, Equal.cong(Nn, Nn, x => U64.up(7n, x), N, Nat.add(K, M), eN), Nx.upadd(7n, K, M))
  +hm = Nt.le.rwb(U64.up(7n, M), U64.up(11n, U64.up(7n, M)), p18, UPA(11n, 7n, 18n, {==}, M), Gxs.GEU(11n, U64.up(7n, M)))
  +h4 = Nt.lt.rw(p7, q7, X, e7, Nt.lt.add2(U64.up(7n, K), c, U64.up(7n, M), p18, h11, hm))
  +h5 = Nt.le.lt(Nat.add(p, p6), p7, X, h3, h4)
  +h6 = Nt.lt.addl(c3, Nat.add(p, p6), X, h5)
  +h7 = Nt.le.lt(s, Nat.add(c3, Nat.add(p, p6)), Nat.add(c3, X), h2, h6)
  +h8 = Nt.lt.le(Nat.add(c3, X), s, Nat.add(c4, X), h7, Nt.add.le.l(c3, c4, X, Gxs.DUB(c3)))
  +e18N = Equal.trans(Nn, U64.up(18n, N), U64.up(18n, Nat.add(K, M)), Nat.add(c4, p18),
    Equal.cong(Nn, Nn, x => U64.up(18n, x), N, Nat.add(K, M), eN),
    Equal.trans(Nn, U64.up(18n, Nat.add(K, M)), Nat.add(U64.up(18n, K), p18), Nat.add(c4, p18), Nx.upadd(18n, K, M),
      Equal.cong(Nn, Nn, x => Nat.add(x, p18), U64.up(18n, K), c4, e164)))
  +ey = Equal.trans(Nn, y, Nat.add(U64.up(18n, N), U64.up(18n, 1n)), Nat.add(c4, X), Nx.upadd(18n, N, 1n),
    Equal.trans(Nn, Nat.add(U64.up(18n, N), U64.up(18n, 1n)), Nat.add(Nat.add(c4, p18), c), Nat.add(c4, X),
      Equal.trans(Nn, Nat.add(U64.up(18n, N), U64.up(18n, 1n)), Nat.add(Nat.add(c4, p18), U64.up(18n, 1n)), Nat.add(Nat.add(c4, p18), c),
        Equal.cong(Nn, Nn, x => Nat.add(x, U64.up(18n, 1n)), U64.up(18n, N), Nat.add(c4, p18), e18N),
        Equal.cong(Nn, Nn, x => Nat.add(Nat.add(c4, p18), x), U64.up(18n, 1n), c, e18)),
      Equal.trans(Nn, Nat.add(Nat.add(c4, p18), c), Nat.add(c4, Nat.add(p18, c)), Nat.add(c4, X), Arr.C4.Nat.add_assoc(c4, p18, c),
        Equal.cong(Nn, Nn, x => Nat.add(c4, x), Nat.add(p18, c), X, Nt.add.comm(p18, c)))))
  +hs = Sf.LTR(s, Nat.add(c4, X), y, Equal.sym(Nn, y, Nat.add(c4, X), ey), h8)
  Nt.le.lt(P1.q4(s), Nat.add(P1.q4(s), 1n), P1.q4(y), Nt.le.addr(P1.q4(s), 1n), P16.QF(s, y, hs))

def FUEL.k(+N: Nat, +H: Nat, +hH: {Nat.is_lt(H, 1n+U64.up(6n, N)) == True{} : Bool}, r: Sigma<&1, &1, Nat, M => {N == Nat.add(U64.up(4n, 1n), M) : Nat}>)
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), Arr.AR.P2(20n)), H, 0n), U64.up(20n, Nat.add(N, 1n))) == True{} : Bool}:
  match r:
    case (+M, +eN):
      FUELG(U64.up(18n, 1n), N, H, M, eN, hH, Arr.AR.P2(20n), QQU(18n, 20n, {==}), {==}, USW(18n, 4n, 1n), {==})

# Exported: |z| = N >= 16 and H <= 2^6 N members fit 2^20 (N + 1)
def FUEL(+N: Nat, +H: Nat, +hN: {Nat.is_lt(N, U64.up(4n, 1n)) == False{} : Bool}, +hH: {Nat.is_lt(H, 1n+U64.up(6n, N)) == True{} : Bool})
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), Arr.AR.P2(20n)), H, 0n), U64.up(20n, Nat.add(N, 1n))) == True{} : Bool}:
  FUEL.k(N, H, hH, SUBK(U64.up(4n, 1n), N, hN))

# Exported: 2^20 (N + 1) is the walk's first budget, S of N bytes
def BUD(+S: U64.U64, +N: Nat, +eS: {U64.to_nat(S) == N : Nat}, +x: Nat, +h: {Nat.is_lt(x, U64.up(20n, Nat.add(N, 1n))) == True{} : Bool}) -> {Nat.is_lt(x, P1.bud(Tar.xinner(S), S)) == True{} : Bool}:
  +So = U64.to_nat(S)
  +e3 = Equal.cong(Nat, Nat, z => U64.up(20n, Nat.add(z, 1n)), N, So, Equal.sym(Nat, So, N, eS))
  +e2 = Nx.upadd(20n, So, 1n)
  +e2b = Arr.C4.Nat.add_comm(U64.up(20n, So), U64.up(20n, 1n))
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, U64.up(20n, So)), U64.up(20n, 1n), Tar.xinner(S), Equal.sym(Nat, Tar.xinner(S), U64.up(20n, 1n), P14.XI(S)))
  +R = Nat.add(Tar.xinner(S), U64.up(20n, So))
  +R2 = Nat.add(U64.up(20n, So), U64.up(20n, 1n))
  +R1 = Nat.add(U64.up(20n, 1n), U64.up(20n, So))
  +e = Equal.trans(Nat, U64.up(20n, Nat.add(N, 1n)), U64.up(20n, Nat.add(So, 1n)), R, e3, Equal.trans(Nat, U64.up(20n, Nat.add(So, 1n)), R2, R, e2, Equal.trans(Nat, R2, R1, R, e2b, e1)))
  Sf.LTR(x, U64.up(20n, Nat.add(N, 1n)), R, e, h)

# The members
# -----------

# 512 bytes or more a member
def MN9(W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(U64.up(9n, P1.mn(Wo.members(W))), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +xo = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = Fi.andl(T.nchars_ok(n), BL.bytes_ok(b), Fi.andl(xo, T.xmembers_ok(Wo.members(t)), ok))
      +hmt = Fi.andr(xo, T.xmembers_ok(Wo.members(t)), ok)
      +hbn = Fi.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +hnt = Fi.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +A = T.xarchive(Wo.members(t))
      +L = Pk.lenn(BL.app(T.xmember_bytes(n, b), A))
      +P9 = U64.up(9n, P1.mn(Wo.members(t)))
      Nt.le.trans(Nat.add(512n, P9), Nat.add(512n, Pk.lenn(A)), L, Nt.add.le.r(512n, P9, Pk.lenn(A), MN9(t, hmt, hnt)), PD.MBA(n, b, A, hc, hbn))

# Exported: H <= 2^6 N members, the archive at most 2^15 N bytes
def HB6(+W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +N: Nat,
    +hA: {Nat.is_lt(Pk.lenn(T.xarchive(Wo.members(W))), 1n+Nat.mul(N, U64.up(15n, 1n))) == True{} : Bool})
    -> {Nat.is_lt(P1.mn(Wo.members(W)), 1n+U64.up(6n, N)) == True{} : Bool}:
  +X = T.xarchive(Wo.members(W))
  +B = U64.up(9n, U64.up(6n, N))
  +eB = Equal.trans(Nat, Nat.mul(N, U64.up(15n, 1n)), U64.up(15n, N), B, MUP(15n, N), Equal.sym(Nat, B, U64.up(15n, N), UPA(9n, 6n, 15n, {==}, N)))
  +h15 = Nt.le.rwb(Pk.lenn(X), Nat.mul(N, U64.up(15n, 1n)), B, eB, hA)
  UPINV(9n, P1.mn(Wo.members(W)), U64.up(6n, N), Nt.le.trans(U64.up(9n, P1.mn(Wo.members(W))), Pk.lenn(X), B, MN9(W, ok, nl), h15))

# Exported: x < 2^63 gives x < 2^64
def LT64(+x: Nat, +h: {Nat.is_lt(x, Arr.AR.P2(63n)) == True{} : Bool}) -> {Nat.is_lt(x, U64.up(64n, 1n)) == True{} : Bool}:
  +B = U64.up(64n, 1n)
  Nt.le.lt(x, Nat.add(x, 1n), B, Nt.le.addr(x, 1n), P16.D64(63n, x, B, Equal.cong(Nat, Nat, k => U64.up(k, 1n), 1n+63n, 64n, {==}), h))

# The stream
# ----------

def LAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, a, b)) == Nat.add(Pk.lenn(a), Pk.lenn(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(List.append(&2, U32, t, b)), Nat.add(Pk.lenn(t), Pk.lenn(b)), LAPP(t, b))

# a gzip member is 18 bytes or more
def Z16.g(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32) -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), U64.up(4n, 1n)) == False{} : Bool}:
  -Ls = List<&2, U32>
  +eh = Equal.cong(Ls, Nat, x => Pk.lenn(x), BL.sink_onto(Gz.header(Words.sink_new(), level), []), [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3], GzL.header(level))
  +et = Equal.cong(Ls, Nat, x => Pk.lenn(x), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []), [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(n, 255), U32.and(U32.shrn(n, 8n), 255), U32.and(U32.shrn(n, 16n), 255), U32.and(U32.shrn(n, 24n), 255)], GzL.trailer(crc, n))
  +e1 = Equal.trans(Nat, Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Pk.lenn(List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))),
    Equal.cong(Ls, Nat, x => Pk.lenn(x), GR.gz_stream(level, crc, Lk.up(c), n), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), GzL.member(level, crc, Lk.up(c), n)), LAPP(BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))))
  +e2 = Equal.trans(Nat, Nat.add(Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))),
    Equal.trans(Nat, Nat.add(Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))),
      Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), 10n, eh),
      Equal.cong(Nat, Nat, x => Nat.add(10n, x), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), LAPP(R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))),
    Equal.trans(Nat, Nat.add(10n, Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), 8n)), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))),
      Equal.cong(Nat, Nat, x => Nat.add(10n, Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), x)), Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])), 8n, et),
      Equal.cong(Nat, Nat, x => Nat.add(10n, x), Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), 8n), Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c)))), Nt.add.comm(Pk.lenn(R.stream_bytes(level, Lk.up(c))), 8n))))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), U64.up(4n, 1n)), Nat.is_lt(Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), U64.up(4n, 1n)), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, U64.up(4n, 1n)), Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), Equal.trans(Nat, Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Nat.add(Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), e1, e2)),
    {==})

def Z16.d(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>)
    -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), U64.up(4n, 1n)) == False{} : Bool}:
  match r:
    case (+c, +ec):
      %ec : {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, _, n)), U64.up(4n, 1n)) == False{} : Bool}
      Z16.g(level, crc, c, n)

# Exported: a gzip member is 18 bytes or more
def Z16(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +n: U32) -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), U64.up(4n, 1n)) == False{} : Bool}:
  Z16.d(level, crc, bs, n, Lk.DUP(bs))
