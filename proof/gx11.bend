# tar x -z of good input: the numbers. The source's fuel (law
# source_complete's, 4 |z| + 2^20) and the archive's members (at most
# 2^21: each is 512 bytes or more of an archive of at most 2^30) fit the
# run's fuel xfuel_at(|z|) = 2^20 (|z| + 1) for |z| >= 16 (FUEL), as a
# gzip member's 10-byte header and 8-byte trailer make every gz_stream
# (Z16).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../core.bend as Tar
import ../world.bend as Wo
import ./fi.bend as Fi
import ./px1.bend as P1
import ./px16.bend as P16
import ./pd4.bend as PD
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

def DADD(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 2n+y, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), DADD(p, b))

def PADD(d: Nat, +a: Nat, +b: Nat) -> {Tar.pow2v(d, Nat.add(a, b)) == Nat.add(Tar.pow2v(d, a), Tar.pow2v(d, b)) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(Tar.pow2v(p, Nat.add(a, b))), Nat.double(Nat.add(Tar.pow2v(p, a), Tar.pow2v(p, b))), Nat.add(Nat.double(Tar.pow2v(p, a)), Nat.double(Tar.pow2v(p, b))),
        Equal.cong(Nat, Nat, y => Nat.double(y), Tar.pow2v(p, Nat.add(a, b)), Nat.add(Tar.pow2v(p, a), Tar.pow2v(p, b)), PADD(p, a, b)),
        DADD(Tar.pow2v(p, a), Tar.pow2v(p, b)))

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

def PINV(d: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Tar.pow2v(d, a), 1n+Tar.pow2v(d, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n+(+p):
      PINV(p, a, b, DINV(Tar.pow2v(p, a), Tar.pow2v(p, b), h))

# a < b carried along a = a2, b = b2
def LTE(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: {Nat.is_lt(a2, b2) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), a, a2, ea),
    Equal.trans(Bool, Nat.is_lt(a2, b), Nat.is_lt(a2, b2), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(a2, y), b, b2, eb), h))

# Powers of 2
# -----------
# (closed big numbers are only ever met syntactically equal: the checker
# expands them, so every equation between two of them is an instance of
# a lemma over a variable)

def UPV(k: Nat, +v: Nat) -> {Arr.C4.Nat.up(k, v) == Tar.pow2v(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => Nat.double(y), Arr.C4.Nat.up(p, v), Tar.pow2v(p, v), UPV(p, v))

def PCOMP(a: Nat, +b: Nat, +x: Nat) -> {Tar.pow2v(a, Tar.pow2v(b, x)) == Tar.pow2v(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => Nat.double(y), Tar.pow2v(p, Tar.pow2v(b, x)), Tar.pow2v(Nat.add(p, b), x), PCOMP(p, b, x))

def PSW(+a: Nat, +b: Nat, +x: Nat) -> {Tar.pow2v(a, Tar.pow2v(b, x)) == Tar.pow2v(b, Tar.pow2v(a, x)) : Nat}:
  Equal.trans(Nat, Tar.pow2v(a, Tar.pow2v(b, x)), Tar.pow2v(Nat.add(a, b), x), Tar.pow2v(b, Tar.pow2v(a, x)), PCOMP(a, b, x),
    Equal.trans(Nat, Tar.pow2v(Nat.add(a, b), x), Tar.pow2v(Nat.add(b, a), x), Tar.pow2v(b, Tar.pow2v(a, x)),
      Equal.cong(Nat, Nat, y => Tar.pow2v(y, x), Nat.add(a, b), Nat.add(b, a), Nt.add.comm(a, b)),
      Equal.sym(Nat, Tar.pow2v(b, Tar.pow2v(a, x)), Tar.pow2v(Nat.add(b, a), x), PCOMP(b, a, x))))

# 2^(2+e) and 2^(12+e), as 2^e grown
def QQ(+e: Nat, +k: Nat, +ek: {k == Nat.add(2n, e) : Nat}) -> {Arr.AR.P2(k) == Tar.pow2v(2n, Tar.pow2v(e, 1n)) : Nat}:
  %Equal.sym(Nat, k, Nat.add(2n, e), ek) : {Arr.AR.P2(_) == Tar.pow2v(2n, Tar.pow2v(e, 1n)) : Nat}
  UPV(Nat.add(2n, e), 1n)

def QR(+e: Nat, +k: Nat, +ek: {k == Nat.add(12n, e) : Nat}) -> {Arr.AR.P2(k) == Tar.pow2v(9n, Tar.pow2v(3n, Tar.pow2v(e, 1n))) : Nat}:
  %Equal.sym(Nat, k, Nat.add(12n, e), ek) : {Arr.AR.P2(_) == Tar.pow2v(9n, Tar.pow2v(3n, Tar.pow2v(e, 1n))) : Nat}
  UPV(Nat.add(12n, e), 1n)

# The fuel
# --------

# the source's fuel 4 N + P20 and H members against 2^20 (N + 1), for
# N >= 16 and c = 2^18 (P20 = 4 c, H <= 8 c)
def FUELG(+c: Nat, +N: Nat, +H: Nat, +M: Nat, +eN: {N == Nat.add(Tar.pow2v(4n, 1n), M) : Nat}, +hH: {Nat.is_lt(H, 1n+Tar.pow2v(3n, c)) == True{} : Bool},
    +P20: Nat, +e20: {P20 == Tar.pow2v(2n, c) : Nat}, +e18: {Tar.pow2v(18n, 1n) == c : Nat}, +e164: {Tar.pow2v(18n, Tar.pow2v(4n, 1n)) == Tar.pow2v(4n, c) : Nat},
    +h7: {Nat.is_lt(Tar.pow2v(3n, Tar.pow2v(4n, 1n)), c) == True{} : Bool})
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), P20), H, 0n), Tar.pow2v(20n, Nat.add(N, 1n))) == True{} : Bool}:
  -Nn = Nat
  +K = Tar.pow2v(4n, 1n)
  +G0 = Nat.add(Nat.mul(4n, N), P20)
  +dG = Nat.double(G0)
  +p = Tar.pow2v(3n, N)
  +c3 = Tar.pow2v(3n, c)
  +c4 = Tar.pow2v(4n, c)
  +P7 = Tar.pow2v(3n, K)
  +p3 = Tar.pow2v(3n, M)
  +p18 = Tar.pow2v(18n, M)
  +s = Nat.add(dG, H)
  +y = Tar.pow2v(18n, Nat.add(N, 1n))
  +eG = Equal.trans(Nn, dG, Nat.double(Nat.add(P1.q4(N), Tar.pow2v(2n, c))), Nat.add(p, c3),
    Equal.trans(Nn, dG, Nat.double(Nat.add(P1.q4(N), P20)), Nat.double(Nat.add(P1.q4(N), Tar.pow2v(2n, c))),
      Equal.cong(Nn, Nn, x => Nat.double(Nat.add(x, P20)), Nat.mul(4n, N), P1.q4(N), M4(N)),
      Equal.cong(Nn, Nn, x => Nat.double(Nat.add(P1.q4(N), x)), P20, Tar.pow2v(2n, c), e20)),
    DADD(P1.q4(N), Tar.pow2v(2n, c)))
  +h1 = Equal.trans(Bool, Nat.is_lt(s, 1n+Nat.add(Nat.add(p, c3), c3)), Nat.is_lt(s, 1n+Nat.add(dG, c3)), True{},
    Equal.cong(Nn, Bool, x => Nat.is_lt(s, 1n+Nat.add(x, c3)), Nat.add(p, c3), dG, Equal.sym(Nn, dG, Nat.add(p, c3), eG)), Nt.add.le.r(dG, H, c3, hH))
  +eQ = Equal.trans(Nn, Nat.add(Nat.add(p, c3), c3), Nat.add(p, Nat.add(c3, c3)), Nat.add(p, c4), Arr.C4.Nat.add_assoc(p, c3, c3),
    Equal.cong(Nn, Nn, x => Nat.add(p, x), Nat.add(c3, c3), c4, Equal.sym(Nn, c4, Nat.add(c3, c3), Nt.dbl.add(c3))))
  +h2 = Equal.trans(Bool, Nat.is_lt(s, 1n+Nat.add(p, c4)), Nat.is_lt(s, 1n+Nat.add(Nat.add(p, c3), c3)), True{},
    Equal.cong(Nn, Bool, x => Nat.is_lt(s, 1n+x), Nat.add(p, c4), Nat.add(Nat.add(p, c3), c3), Equal.sym(Nn, Nat.add(Nat.add(p, c3), c3), Nat.add(p, c4), eQ)), h1)
  +ep = Equal.trans(Nn, p, Tar.pow2v(3n, Nat.add(K, M)), Nat.add(P7, p3), Equal.cong(Nn, Nn, x => Tar.pow2v(3n, x), N, Nat.add(K, M), eN), PADD(3n, K, M))
  +e18N = Equal.trans(Nn, Tar.pow2v(18n, N), Tar.pow2v(18n, Nat.add(K, M)), Nat.add(c4, p18),
    Equal.cong(Nn, Nn, x => Tar.pow2v(18n, x), N, Nat.add(K, M), eN),
    Equal.trans(Nn, Tar.pow2v(18n, Nat.add(K, M)), Nat.add(Tar.pow2v(18n, K), p18), Nat.add(c4, p18), PADD(18n, K, M),
      Equal.cong(Nn, Nn, x => Nat.add(x, p18), Tar.pow2v(18n, K), c4, e164)))
  +ey = Equal.trans(Nn, y, Nat.add(Tar.pow2v(18n, N), Tar.pow2v(18n, 1n)), Nat.add(c4, Nat.add(c, p18)), PADD(18n, N, 1n),
    Equal.trans(Nn, Nat.add(Tar.pow2v(18n, N), Tar.pow2v(18n, 1n)), Nat.add(Nat.add(c4, p18), c), Nat.add(c4, Nat.add(c, p18)),
      Equal.trans(Nn, Nat.add(Tar.pow2v(18n, N), Tar.pow2v(18n, 1n)), Nat.add(Nat.add(c4, p18), Tar.pow2v(18n, 1n)), Nat.add(Nat.add(c4, p18), c),
        Equal.cong(Nn, Nn, x => Nat.add(x, Tar.pow2v(18n, 1n)), Tar.pow2v(18n, N), Nat.add(c4, p18), e18N),
        Equal.cong(Nn, Nn, x => Nat.add(Nat.add(c4, p18), x), Tar.pow2v(18n, 1n), c, e18)),
      Equal.trans(Nn, Nat.add(Nat.add(c4, p18), c), Nat.add(c4, Nat.add(p18, c)), Nat.add(c4, Nat.add(c, p18)), Arr.C4.Nat.add_assoc(c4, p18, c),
        Equal.cong(Nn, Nn, x => Nat.add(c4, x), Nat.add(p18, c), Nat.add(c, p18), Nt.add.comm(p18, c)))))
  +c1 = Nt.lt.add2(P7, c, p3, p18, h7, P16.GE(15n, p3))
  +c2 = LTE(p, Nat.add(P7, p3), Nat.add(c, p18), Nat.add(c, p18), ep, {==}, c1)
  +c3l = LTE(Nat.add(p, c4), Nat.add(c4, p), y, Nat.add(c4, Nat.add(c, p18)), Nt.add.comm(p, c4), ey, Nt.lt.addl(c4, p, Nat.add(c, p18), c2))
  +hs = Nt.le.lt(s, Nat.add(p, c4), y, h2, c3l)
  Nt.le.lt(P1.q4(s), Nat.add(P1.q4(s), 1n), P1.q4(y), Nt.le.addr(P1.q4(s), 1n), P16.QF(s, y, hs))

def FUEL.k(+N: Nat, +H: Nat, +hH: {Nat.is_lt(H, 1n+Tar.pow2v(3n, Tar.pow2v(18n, 1n))) == True{} : Bool}, r: Sigma<&1, &1, Nat, M => {N == Nat.add(Tar.pow2v(4n, 1n), M) : Nat}>)
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), Arr.AR.P2(20n)), H, 0n), Tar.pow2v(20n, Nat.add(N, 1n))) == True{} : Bool}:
  match r:
    case (+M, +eN):
      FUELG(Tar.pow2v(18n, 1n), N, H, M, eN, hH, Arr.AR.P2(20n), QQ(18n, 20n, {==}), {==}, PSW(18n, 4n, 1n), {==})

# Exported: |z| = N >= 16 and H <= 2^21 members fit the run's fuel
def FUEL(+N: Nat, +H: Nat, +hN: {Nat.is_lt(N, Tar.pow2v(4n, 1n)) == False{} : Bool}, +hH: {Nat.is_lt(H, 1n+Tar.pow2v(3n, Tar.pow2v(18n, 1n))) == True{} : Bool})
    -> {Nat.is_lt(GX1.gph(Nat.add(Nat.mul(4n, N), Arr.AR.P2(20n)), H, 0n), Tar.pow2v(20n, Nat.add(N, 1n))) == True{} : Bool}:
  FUEL.k(N, H, hH, SUBK(Tar.pow2v(4n, 1n), N, hN))

# The members
# -----------

# 512 bytes or more a member
def MN9(W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(Tar.pow2v(9n, P1.mn(Wo.members(W))), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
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
      +P9 = Tar.pow2v(9n, P1.mn(Wo.members(t)))
      Nt.le.trans(Nat.add(512n, P9), Nat.add(512n, Pk.lenn(A)), L, Nt.add.le.r(512n, P9, Pk.lenn(A), MN9(t, hmt, hnt)), PD.MBA(n, b, A, hc, hbn))

# Exported: at most 2^21 members (512 bytes each, at most 2^30 bytes)
def HB21(+W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool})
    -> {Nat.is_lt(P1.mn(Wo.members(W)), 1n+Tar.pow2v(3n, Tar.pow2v(18n, 1n))) == True{} : Bool}:
  +X = T.xarchive(Wo.members(W))
  +B = Tar.pow2v(9n, Tar.pow2v(3n, Tar.pow2v(18n, 1n)))
  +h30 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(X), 1n+B), Nat.is_lt(Pk.lenn(X), 1n+Arr.AR.P2(1n+29n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(X), 1n+x), B, Arr.AR.P2(1n+29n), Equal.sym(Nat, Arr.AR.P2(1n+29n), B, QR(18n, 1n+29n, {==}))),
    Lk.large.bd(29n, {==}, {==}, {==}, X, big))
  PINV(9n, P1.mn(Wo.members(W)), Tar.pow2v(3n, Tar.pow2v(18n, 1n)), Nt.le.trans(Tar.pow2v(9n, P1.mn(Wo.members(W))), Pk.lenn(X), B, MN9(W, ok, nl), h30))

# The stream
# ----------

def LAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, a, b)) == Nat.add(Pk.lenn(a), Pk.lenn(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(List.append(&2, U32, t, b)), Nat.add(Pk.lenn(t), Pk.lenn(b)), LAPP(t, b))

# a gzip member is 18 bytes or more
def Z16.g(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32) -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Tar.pow2v(4n, 1n)) == False{} : Bool}:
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
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Tar.pow2v(4n, 1n)), Nat.is_lt(Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), Tar.pow2v(4n, 1n)), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Tar.pow2v(4n, 1n)), Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), Equal.trans(Nat, Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Nat.add(Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])), Pk.lenn(List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))), Nat.add(10n, Nat.add(8n, Pk.lenn(R.stream_bytes(level, Lk.up(c))))), e1, e2)),
    {==})

def Z16.d(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>)
    -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), Tar.pow2v(4n, 1n)) == False{} : Bool}:
  match r:
    case (+c, +ec):
      %ec : {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, _, n)), Tar.pow2v(4n, 1n)) == False{} : Bool}
      Z16.g(level, crc, c, n)

# Exported: a gzip member is 18 bytes or more
def Z16(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +n: U32) -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), Tar.pow2v(4n, 1n)) == False{} : Bool}:
  Z16.d(level, crc, bs, n, Lk.DUP(bs))
