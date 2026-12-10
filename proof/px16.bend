# tar x of the world's plain archive gives the world back, through the
# streaming walk: the run's first two steps (the size, the first window,
# with no gzip magic in it) reach px1's invariant (START), px14's IXD keeps
# it over the rest of the 2^55 steps, the run stops (TOTALv: sf's FIN for
# any verbosity), and a stopped run with the invariant wrote the world
# (px14's XOUT).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./fu.bend as Fu
import ./fi.bend as Fi
import ./rf.bend as RF
import ./ap.bend as AP
import ./mgw.bend as Mg
import ./td.bend as TD
import ./sf.bend as Sf
import ./pd4.bend as PD
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px3.bend as P3
import ./px14.bend as P14
import ./px15.bend as P15

# Numbers
# -------

def NS(N: Nat) -> {Nat.is_lt(N, Nat.add(N, 1n)) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n+p:
      NS(p)

# s < y gives 4 s + 1 < 4 y
def QF(s: Nat, y: Nat, +h: {Nat.is_lt(s, y) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P1.q4(s), 1n), P1.q4(y)) == True{} : Bool}:
  match s, y:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(P1.q4(0n), 1n), P1.q4(0n)) == True{} : Bool}, h)
    case 0n, 1n+q:
      {==}
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(P1.q4(1n+p), 1n), P1.q4(0n)) == True{} : Bool}, h)
    case 1n+p, 1n+q:
      QF(p, q, h)

def DUB(+y: Nat) -> {Nat.is_lt(y, 1n+Nat.double(y)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(y, 1n+Nat.double(y)), Nat.is_lt(y, 1n+Nat.add(y, y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(y, 1n+z), Nat.double(y), Nat.add(y, y), Nt.dbl.add(y)), Nt.le.addr(y, y))

# x <= 2^d x
def GE(d: Nat, +x: Nat) -> {Nat.is_lt(x, 1n+Tar.pow2v(d, x)) == True{} : Bool}:
  match d:
    case 0n:
      Nt.le.refl(x)
    case 1n+(+p):
      Nt.le.trans(x, Tar.pow2v(p, x), Nat.double(Tar.pow2v(p, x)), GE(p, x), DUB(Tar.pow2v(p, x)))

# H <= N: the first window's potential is below the run's fuel
def FB(+N: Nat, +H: Nat, +hH: {Nat.is_lt(H, 1n+N) == True{} : Bool}) -> {Nat.is_lt(P1.ph(N, H, 1n), Tar.pow2v(20n, Nat.add(N, 1n))) == True{} : Bool}:
  +v = Nat.add(N, 1n)
  +h1 = Nt.add.le.r(N, H, N, hH)
  +hv = NS(N)
  +h2 = Nt.lt.add2(N, v, N, v, hv, Nt.lt.succ(N, v, hv))
  +h3 = Nt.le.lt(Nat.add(N, H), Nat.add(N, N), Nat.add(v, v), h1, h2)
  +h4 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, H), Nat.double(v)), Nat.is_lt(Nat.add(N, H), Nat.add(v, v)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(N, H), z), Nat.double(v), Nat.add(v, v), Nt.dbl.add(v)), h3)
  +h5 = QF(Nat.add(N, H), Nat.double(v), h4)
  Nt.lt.le(Tar.pow2v(3n, v), P1.ph(N, H, 1n), Tar.pow2v(20n, v), h5, GE(17n, Tar.pow2v(3n, v)))

# The world's members
# -------------------

def MOKW(W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool}) -> {P1.mok(Wo.members(W)) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +xo = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = Fi.andl(T.nchars_ok(n), BL.bytes_ok(b), Fi.andl(xo, T.xmembers_ok(Wo.members(t)), ok))
      +hbd = Fi.andr(T.nchars_ok(n), BL.bytes_ok(b), Fi.andl(xo, T.xmembers_ok(Wo.members(t)), ok))
      +hmt = Fi.andr(xo, T.xmembers_ok(Wo.members(t)), ok)
      +hbn = Fi.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +hnt = Fi.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +hnm = Fi.andl(Tar.name_ok(n), W1.nm_ok(Wo.members(t)), sn)
      +hst = Fi.andr(Tar.name_ok(n), W1.nm_ok(Wo.members(t)), sn)
      +r4 = Fi.andI(Nat.is_lt(String.length(n), 4097n), P1.mok(Wo.members(t)), hbn, MOKW(t, hmt, hnt, hst))
      +r3 = Fi.andI(Tar.name_ok(n), Bool.and(Nat.is_lt(String.length(n), 4097n), P1.mok(Wo.members(t))), hnm, r4)
      +r2 = Fi.andI(BL.bytes_ok(b), Bool.and(Tar.name_ok(n), Bool.and(Nat.is_lt(String.length(n), 4097n), P1.mok(Wo.members(t)))), hbd, r3)
      Fi.andI(T.nchars_ok(n), Bool.and(BL.bytes_ok(b), Bool.and(Tar.name_ok(n), Bool.and(Nat.is_lt(String.length(n), 4097n), P1.mok(Wo.members(t))))), hc, r2)

# fewer members than archive bytes
def MNL(W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(P1.mn(Wo.members(W)), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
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
      Nt.le.lt(P1.mn(Wo.members(t)), Pk.lenn(A), L, MNL(t, hmt, hnt), Nt.lt.k(511n, Pk.lenn(A), L, PD.MBA(n, b, A, hc, hbn)))

# The first window
# ----------------

def DZ(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, U32.to_nat(0)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def EN(+X: List<&2, U32>, +S: U32, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}) -> {U32.to_nat(S) == Pk.lenn(List.drop(&2, U32, X, U32.to_nat(0))) : Nat}:
  Equal.trans(Nat, U32.to_nat(S), Pk.lenn(X), Pk.lenn(List.drop(&2, U32, X, U32.to_nat(0))), hS2, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), X, List.drop(&2, U32, X, U32.to_nat(0)), Equal.sym(List<&2, U32>, List.drop(&2, U32, X, U32.to_nat(0)), X, DZ(X))))

def ED(+X: List<&2, U32>, +S: U32, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}) -> {U32.to_nat((S - 0 : U32)) == Pk.lenn(List.drop(&2, U32, X, U32.to_nat(0))) : Nat}:
  P2.SUBD(X, S, 0, hS2, Nt.lt0(Pk.lenn(X)))

# the window's array: k bytes of Y, all there
def WNK(+Y: List<&2, U32>, +hY: {BL.bytes_ok(Y) == True{} : Bool}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +k: U32, +hK0: {Nat.is_lt(Pk.lenn(Y), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(k), Lk.Bd(18n)) == True{} : Bool}) -> RF.Wn(Tar.wb_go(List.take(&2, U32, Y, U32.to_nat(k)), Arr.AR.toArr(tr), 0), Y, U32.to_nat(k)):
  RF.RFK(Y, hY, tr, hp, k, U32.to_nat(k), {==}, Fi.LT0(Y, U32.to_nat(k), hK0), hb)

# all of the file fits: S < W, the window is S bytes, at its end
def PFS(+X: List<&2, U32>, +S: U32, +W: U32, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hlt: {Nat.is_lt(U32.to_nat(S), U32.to_nat(W)) == True{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(S)), Arr.AR.toArr(tr), 0), S, 0, S, "in", X):
  +Y = List.drop(&2, U32, X, U32.to_nat(0))
  +D = Pk.lenn(Y)
  +N = U32.to_nat(S)
  +eN = EN(X, S, hS2)
  +eD = ED(X, S, hS2)
  +hNN = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat((S - 0 : U32))), Nat.is_lt(D, U32.to_nat((S - 0 : U32))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat((S - 0 : U32))), N, D, eN), Equal.trans(Bool, Nat.is_lt(D, U32.to_nat((S - 0 : U32))), Nat.is_lt(D, D), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(D, z), U32.to_nat((S - 0 : U32)), D, eD), Fi.lerefl(D)))
  +h5 = P2.ULE((S - 0 : U32), S, False{}, hNN)
  +h6 = Equal.trans(Bool, U32.is_le(S, Tar.wcap()), U32.is_le(S, W), True{}, Equal.cong(U32, Bool, z => U32.is_le(S, z), Tar.wcap(), W, Equal.sym(U32, W, Tar.wcap(), hWc)), P2.ULE(S, W, False{}, Arr.V.Lt.asym(N, U32.to_nat(W), hlt)))
  +hK0 = Equal.trans(Bool, Nat.is_lt(D, N), Nat.is_lt(D, D), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(D, z), N, D, eN), Fi.lerefl(D))
  +hY = RF.BOD(X, U32.to_nat(0), hX)
  ({==}, (hS1, (hS2, (Nt.lt0(Pk.lenn(X)), (hX, (True{}, (h5, (eN, (h6, WNK(Y, hY, tr, hp, S, hK0, Nt.le.lt(U32.to_nat(S), U32.to_nat(W), Lk.Bd(18n), Nt.lt.succ(U32.to_nat(S), U32.to_nat(W), hlt), hW)))))))))))

# the file is longer than a window: W < S, the window is W bytes, not at
# its end
def PFL(+X: List<&2, U32>, +S: U32, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hgt: {Nat.is_lt(U32.to_nat(W), U32.to_nat(S)) == True{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(W)), Arr.AR.toArr(tr), 0), W, 0, S, "in", X):
  +Y = List.drop(&2, U32, X, U32.to_nat(0))
  +D = Pk.lenn(Y)
  +N = U32.to_nat(S)
  +K = U32.to_nat(W)
  +eN = EN(X, S, hS2)
  +eD = ED(X, S, hS2)
  +lt = Equal.trans(Bool, Nat.is_lt(K, D), Nat.is_lt(K, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), D, N, Equal.sym(Nat, N, D, eN)), hgt)
  +lt2 = Equal.trans(Bool, Nat.is_lt(K, U32.to_nat((S - 0 : U32))), Nat.is_lt(K, D), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), U32.to_nat((S - 0 : U32)), D, eD), lt)
  +h5 = P2.ULE((S - 0 : U32), W, True{}, lt2)
  +h6 = Equal.trans(Bool, U32.is_le(W, Tar.wcap()), U32.is_le(Tar.wcap(), Tar.wcap()), True{}, Equal.cong(U32, Bool, z => U32.is_le(z, Tar.wcap()), W, Tar.wcap(), hWc), {==})
  +hY = RF.BOD(X, U32.to_nat(0), hX)
  ({==}, (hS1, (hS2, (Nt.lt0(Pk.lenn(X)), (hX, (False{}, (h5, ((q, (hq, (h32, lt))), (h6, WNK(Y, hY, tr, hp, W, Arr.V.Lt.asym(K, D, lt), hW))))))))))

# the file is a window long: W = S, the window is W bytes, at its end
def PFE(+X: List<&2, U32>, +S: U32, +W: U32, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hge: {Nat.is_lt(U32.to_nat(S), U32.to_nat(W)) == False{} : Bool}, +hle: {Nat.is_lt(U32.to_nat(W), U32.to_nat(S)) == False{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(W)), Arr.AR.toArr(tr), 0), W, 0, S, "in", X):
  +Y = List.drop(&2, U32, X, U32.to_nat(0))
  +D = Pk.lenn(Y)
  +N = U32.to_nat(S)
  +K = U32.to_nat(W)
  +eN = EN(X, S, hS2)
  +eD = ED(X, S, hS2)
  +kd = Equal.trans(Bool, Nat.is_lt(K, D), Nat.is_lt(K, N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), D, N, Equal.sym(Nat, N, D, eN)), hle)
  +dk = Equal.trans(Bool, Nat.is_lt(D, K), Nat.is_lt(N, K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), D, N, Equal.sym(Nat, N, D, eN)), hge)
  +ks = Equal.trans(Bool, Nat.is_lt(K, U32.to_nat((S - 0 : U32))), Nat.is_lt(K, D), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), U32.to_nat((S - 0 : U32)), D, eD), kd)
  +h5 = P2.ULE((S - 0 : U32), W, False{}, ks)
  +h6 = Equal.trans(Bool, U32.is_le(W, Tar.wcap()), U32.is_le(Tar.wcap(), Tar.wcap()), True{}, Equal.cong(U32, Bool, z => U32.is_le(z, Tar.wcap()), W, Tar.wcap(), hWc), {==})
  +hY = RF.BOD(X, U32.to_nat(0), hX)
  ({==}, (hS1, (hS2, (Nt.lt0(Pk.lenn(X)), (hX, (True{}, (h5, (Nt.antisym(K, D, kd, dk), (h6, WNK(Y, hY, tr, hp, W, dk, hW))))))))))

def PFN(+X: List<&2, U32>, +S: U32, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hge: {Nat.is_lt(U32.to_nat(S), U32.to_nat(W)) == False{} : Bool}, d: Bool, +ed: {U32.is_lt(W, S) == d : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(W)), Arr.AR.toArr(tr), 0), W, 0, S, "in", X):
  match d:
    case True{}:
      PFL(X, S, W, q, hq, hW, h32, hWc, tr, hp, hS1, hS2, hX, P2.UNT(W, S, True{}, ed))
    case False{}:
      PFE(X, S, W, hW, hWc, tr, hp, hS1, hS2, hX, hge, P2.UNT(W, S, False{}, ed))

# the fill from 0: umin(S, W) bytes
def PF0(+X: List<&2, U32>, +S: U32, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hX: {BL.bytes_ok(X) == True{} : Bool}, c: Bool, +ec: {U32.is_lt(S, W) == c : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.pick(c, S, W))), Arr.AR.toArr(tr), 0), Tar.pick(c, S, W), 0, S, "in", X):
  match c:
    case True{}:
      PFS(X, S, W, hW, hWc, tr, hp, hS1, hS2, hX, P2.UNT(S, W, True{}, ec))
    case False{}:
      PFN(X, S, W, q, hq, hW, h32, hWc, tr, hp, hS1, hS2, hX, P2.UNT(S, W, False{}, ec), U32.is_lt(W, S), {==})

# The magic test
# --------------

def mgb(r: Array<U32> & Bool) -> Bool:
  match r:
    case (a, m):
      m

# X's packed array has no magic in its first words
def MXB(+X: List<&2, U32>, +big: {BL.large(X) == True{} : Bool}, +hm: {P15.mg(X) == False{} : Bool}) -> {Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1)) == False{} : Bool}:
  +hB = Mg.HBz(X, big)
  +g = P15.ISG(Mg.Dz(X), TD.D4.e(X, 29n, {==}, hB), X, TD.D4.lt(X, 29n, {==}, hB), hm)
  +e = Equal.trans(Array<U32> & Bool, (Arr.AR.toArr(Mg.tb(X)), Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1))), Gz.is_gzip(Arr.AR.toArr(Mg.tb(X))), (Arr.AR.toArr(Mg.tb(X)), False{}), Equal.sym(Array<U32> & Bool, Gz.is_gzip(Arr.AR.toArr(Mg.tb(X))), (Arr.AR.toArr(Mg.tb(X)), Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1))), AP.ISM(Mg.tb(X))), g)
  Equal.cong(Array<U32> & Bool, Bool, mgb, (Arr.AR.toArr(Mg.tb(X)), Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1))), (Arr.AR.toArr(Mg.tb(X)), False{}), e)

# the first window, as the run reads it (gb5's IS)
def IS(+X: List<&2, U32>) -> {Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0)) == (Arr.AR.toArr(Mg.ts(X)), Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1))) : Array<U32> & Bool}:
  +e0 = Equal.cong(List<&2, U32>, Array<U32>, xs => Tar.wb_go(List.take(&2, U32, xs, U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, X, U32.to_nat(0)), X, DZ(X))
  +e1 = Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, X, U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Mg.ts(X)), e0, Mg.ES(X))
  Equal.trans(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), Gz.is_gzip(Arr.AR.toArr(Mg.ts(X))), (Arr.AR.toArr(Mg.ts(X)), Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1))), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gz.is_gzip(a), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Mg.ts(X)), e1), AP.ISM(Mg.ts(X)))

# the first window has no magic
def MG0(+X: List<&2, U32>, +big: {BL.large(X) == True{} : Bool}, +hm: {P15.mg(X) == False{} : Bool}) -> {Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0)) == (Arr.AR.toArr(Mg.ts(X)), False{}) : Array<U32> & Bool}:
  +mx = Equal.trans(Bool, Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1)), Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1)), False{}, Mg.MW(X, big), MXB(X, big, hm))
  Equal.trans(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), (Arr.AR.toArr(Mg.ts(X)), Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1))), (Arr.AR.toArr(Mg.ts(X)), False{}), IS(X), Equal.cong(Bool, Array<U32> & Bool, b => (Arr.AR.toArr(Mg.ts(X)), b), Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1)), False{}, mx))

# the window's array, from a fresh tree
def EA(+X: List<&2, U32>) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Arr.AR.toArr(Pk.Zt(18n)), 0) == Arr.AR.toArr(Mg.ts(X)) : Array<U32>}:
  +e0 = Equal.cong(Array<U32>, Array<U32>, a => Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), a, 0), Arr.AR.toArr(Pk.Zt(18n)), Array.new(U32, 18n, 0), Equal.sym(Array<U32>, Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.Zt(18n)), Pk.Zt.new(18n)))
  +e1 = Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, X, U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Mg.ts(X)), Equal.cong(List<&2, U32>, Array<U32>, xs => Tar.wb_go(List.take(&2, U32, xs, U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, X, U32.to_nat(0)), X, DZ(X)), Mg.ES(X))
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Arr.AR.toArr(Pk.Zt(18n)), 0), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(X), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Mg.ts(X)), e0, e1)

# The start
# ---------

# the input's size is its length
def HS2(+X: List<&2, U32>, +big: {BL.large(X) == True{} : Bool}) -> {U32.to_nat(Tar.fsize(X)) == Pk.lenn(X) : Nat}:
  Equal.trans(Nat, U32.to_nat(Tar.fsize(X)), U32.to_nat(BL.len(X)), Pk.lenn(X), Equal.cong(U32, Nat, u => U32.to_nat(u), Tar.fsize(X), BL.len(X), Mg.FSLm(X, big)), Equal.trans(Nat, U32.to_nat(BL.len(X)), Pk.lenn(Lk.rev_onto(X, [])), Pk.lenn(X), Lk.len.v(X, 29n, {==}, Mg.HBz(X, big)), Lk.ro.len0(X)))

# the first window
def PWN(+X: List<&2, U32>, +big: {BL.large(X) == True{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(Tar.wcap()) : Nat}) -> P1.pwin(Arr.AR.toArr(Mg.ts(X)), Tar.umin(Tar.fsize(X), Tar.wcap()), 0, Tar.fsize(X), "in", X):
  %EA(X) : P1.pwin(_, Tar.umin(Tar.fsize(X), Tar.wcap()), 0, Tar.fsize(X), "in", X)
  PF0(X, Tar.fsize(X), Tar.wcap(), q, hq, Mg.BD18(), {==}, {==}, Pk.Zt(18n), Pk.Zt.perf(18n), Mg.FSLm(X, big), HS2(X, big), hX, U32.is_lt(Tar.fsize(X), Tar.wcap()), {==})

# the whole archive to read, at fuel F
def PWK(+W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> P1.pwant(Tar.WHead{0}, [], List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), Tar.xfuel_at(Tar.fsize(T.xarchive(Wo.members(W)))), W):
  +X = T.xarchive(Wo.members(W))
  +H = P1.mn(Wo.members(W))
  +hd = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), U32.to_nat(0)), List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), X, DZ(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), DZ(X))
  +hH = Equal.trans(Bool, Nat.is_lt(H, 1n+Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)))), Nat.is_lt(H, 1n+Pk.lenn(X)), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(H, 1n+Pk.lenn(z)), List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), X, DZ(X)), MNL(W, ok, nl))
  +eN = EN(X, Tar.fsize(T.xarchive(Wo.members(W))), HS2(X, big))
  +hF = Equal.trans(Bool, Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), H, 1n), Tar.pow2v(20n, Nat.add(U32.to_nat(Tar.fsize(T.xarchive(Wo.members(W)))), 1n))), Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), H, 1n), Tar.pow2v(20n, Nat.add(Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), 1n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), H, 1n), Tar.pow2v(20n, Nat.add(z, 1n))), U32.to_nat(Tar.fsize(T.xarchive(Wo.members(W)))), Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), eN), FB(Pk.lenn(List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0))), H, hH))
  P3.MKH(0, [], List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), Tar.xfuel_at(Tar.fsize(T.xarchive(Wo.members(W)))), W, Wo.members(W), Wo.members(W), {==}, hd, P15.WM(W), MOKW(W, ok, nl, sn), H, {==}, 0n, {==}, hF)

def PW1(+W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool}, wc: Sigma<&1, &1, Nat, q => {P1.q4(q) == U32.to_nat(Tar.wcap()) : Nat}>)
    -> P1.pwi(Tar.WHead{0}, Arr.AR.toArr(Mg.ts(T.xarchive(Wo.members(W)))), Tar.CFile{Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), 0, Tar.fsize(T.xarchive(Wo.members(W))), "in"}, Tar.xfuel_at(Tar.fsize(T.xarchive(Wo.members(W)))), [], T.xarchive(Wo.members(W)), W):
  match wc:
    case (+q, +hq):
      (PWN(T.xarchive(Wo.members(W)), big, PD.BOKW(W, ok, nl), q, hq), PWK(W, ok, big, nl, sn))

# the run's first two steps: the size, then the first window (no magic)
def START(+xv: Bool, +W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> P14.XP(Tar.xt_run(0n, Tar.xt_run(0n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}]))), T.xarchive(Wo.members(W)), W):
  %Equal.sym(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, T.xarchive(Wo.members(W)), U32.to_nat(0)), U32.to_nat(Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), (Arr.AR.toArr(Mg.ts(T.xarchive(Wo.members(W)))), False{}), MG0(T.xarchive(Wo.members(W)), big, P15.HMXW(W, ok, nl))) : P14.XP(Tar.xt_turn_w(Tar.x_first(_, False{}, True{}, xv, "in", Tar.fsize(T.xarchive(Wo.members(W))), Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap())), [], P1.wz(T.xarchive(Wo.members(W)))), T.xarchive(Wo.members(W)), W)
  P14.TGX(Tar.pl_go(Tar.xfuel_at(Tar.fsize(T.xarchive(Wo.members(W)))), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(Mg.ts(T.xarchive(Wo.members(W)))), Tar.CFile{Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), 0, Tar.fsize(T.xarchive(Wo.members(W))), "in"}}, True{}, xv), [], T.xarchive(Wo.members(W)), W, P14.PLX(Tar.xfuel_at(Tar.fsize(T.xarchive(Wo.members(W)))), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(Mg.ts(T.xarchive(Wo.members(W)))), Tar.CFile{Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), 0, Tar.fsize(T.xarchive(Wo.members(W))), "in"}}, [], T.xarchive(Wo.members(W)), W, big, xv, (Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(Mg.ts(T.xarchive(Wo.members(W)))), Tar.CFile{Tar.umin(Tar.fsize(T.xarchive(Wo.members(W))), Tar.wcap()), 0, Tar.fsize(T.xarchive(Wo.members(W))), "in"}}, ({==}, PW1(W, ok, big, nl, sn, P1.WC4())))))

# The run
# -------

# sf's FIN, at any verbosity
def FINv(+bytes: List<&2, U32>, +gz: Bool, +xv: Bool, s: Sigma<&1, &1, Nat, r => {Arr.C4.Nat.up(55n, 1n) == 1n+r : Nat}>) -> {Sf.fin(Tar.extract_run_v(bytes, gz, xv)) == True{} : Bool}:
  match s:
    case (+r, +e):
      Sf.RUN(Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}]), Equal.trans(Bool, Sf.fin(Fu.xst(Arr.C4.Nat.up(55n, 1n), Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}]))), Sf.fin(Fu.xst(1n+r, Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}]))), True{}, Equal.cong(Nat, Bool, z => Sf.fin(Fu.xst(z, Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}]))), Arr.C4.Nat.up(55n, 1n), 1n+r, e), Sf.FS1(r, Arr.C4.Nat.up(52n, 1n), n => Sf.VLE(n), gz, True{}, xv, "in", Tar.ANum{Tar.fsize(bytes)}, [], [Tar.Wf{"in", bytes}], {==}, Sf.LTR(3n+Nat.double(Arr.C4.Nat.up(52n, 1n)), Arr.C4.Nat.up(55n, 1n), 1n+r, e, Sf.BIGX()))))

def TOTALv(+bytes: List<&2, U32>, +gz: Bool, +xv: Bool) -> {Tar.xt_done(Tar.extract_run_v(bytes, gz, xv)) == True{} : Bool}:
  Sf.FD(Tar.extract_run_v(bytes, gz, xv), FINv(bytes, gz, xv, Sf.SUC(Arr.C4.Nat.up(55n, 1n), Sf.POS(55n))))

# the invariant carried along an equation
def PXT(-t1: Tar.Xt, -t2: Tar.Xt, +X: List<&2, U32>, +W: List<&2, Tar.Wf>, e: {t1 == t2 : Tar.Xt}, h: P1.pxi(t2, X, W)) -> P1.pxi(t1, X, W):
  %Equal.sym(Tar.Xt, t1, t2, e) : P1.pxi(_, X, W)
  h

# 1 < 2^(1+k), so 2^55 = 2 + r (gb5's)
def ONE(+k: Nat) -> {Nat.is_lt(1n, Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  Nt.lt.s.dbl(1n, Arr.C4.Nat.up(k, 1n), Sf.POS(k), Sf.POS(k))

def SUC2(Y: Nat, +hY: {Nat.is_lt(1n, Y) == True{} : Bool}) -> Sigma<&1, &1, Nat, r => {Y == 2n+r : Nat}>:
  match Y:
    case 0n:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, r => {0n == 2n+r : Nat}>, hY)
    case 1n+Y1:
      match Y1:
        case 0n:
          Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, r => {1n == 2n+r : Nat}>, hY)
        case 1n+r:
          (r, {==})

# the run, unfolded
def RUNE(+xv: Bool, +W: List<&2, Tar.Wf>) -> {Tar.extract_run_v(T.xarchive(Wo.members(W)), False{}, xv) == Tar.xt_run(Tar.xdepth(), Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])) : Tar.Xt}:
  {==}

# the run, 2 + r steps: the start, then r steps with the invariant
def XPR(+xv: Bool, +W: List<&2, Tar.Wf>, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +r: Nat, +e: {Arr.C4.Nat.up(55n, 1n) == 2n+r : Nat}, st: P14.XP(Tar.xt_run(0n, Tar.xt_run(0n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}]))), T.xarchive(Wo.members(W)), W))
    -> {Tar.run_extract_v(T.xarchive(Wo.members(W)), False{}, xv) == W : List<&2, Tar.Wf>}:
  match st:
    case (y, c):
      match c:
        case (h, hy):
          +e1 = Equal.trans(Tar.Xt, Tar.extract_run_v(T.xarchive(Wo.members(W)), False{}, xv), Tar.xt_run(Tar.xdepth(), Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Tar.xt_run(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), RUNE(xv, W), Equal.cong(Nat, Tar.Xt, d => Tar.xt_run(d, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Tar.xdepth(), 55n, {==}))
          +ee = Equal.trans(Tar.Xt, Tar.xt_run(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.xst(Arr.C4.Nat.up(55n, 1n), Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.xst(2n+r, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.XRE(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}]), Fu.XR(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}]))), Equal.cong(Nat, Tar.Xt, k => Fu.xst(k, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Arr.C4.Nat.up(55n, 1n), 2n+r, e))
          +eY = Equal.trans(Tar.Xt, Tar.xt_run(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.xst(2n+r, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.xst(r, y), ee, Equal.cong(Tar.Xt, Tar.Xt, u => Fu.xst(r, u), Tar.xt_run(0n, Tar.xt_run(0n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}]))), y, h))
          P14.XOUT(Tar.extract_run_v(T.xarchive(Wo.members(W)), False{}, xv), T.xarchive(Wo.members(W)), W, PXT(Tar.extract_run_v(T.xarchive(Wo.members(W)), False{}, xv), Fu.xst(r, y), T.xarchive(Wo.members(W)), W, Equal.trans(Tar.Xt, Tar.extract_run_v(T.xarchive(Wo.members(W)), False{}, xv), Tar.xt_run(55n, Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", T.xarchive(Wo.members(W))}])), Fu.xst(r, y), e1, eY), P14.IXD(r, y, T.xarchive(Wo.members(W)), W, big, hy)), TOTALv(T.xarchive(Wo.members(W)), False{}, xv))

def XPS(+xv: Bool, +W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool}, s: Sigma<&1, &1, Nat, r => {Arr.C4.Nat.up(55n, 1n) == 2n+r : Nat}>)
    -> {Tar.run_extract_v(T.xarchive(Wo.members(W)), False{}, xv) == W : List<&2, Tar.Wf>}:
  match s:
    case (+r, +e):
      XPR(xv, W, big, r, e, START(xv, W, ok, big, nl, sn))

# tar x of the world's plain archive gives the world back
def XPN(+xv: Bool, +W: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.run_extract_v(T.xarchive(Wo.members(W)), False{}, xv) == W : List<&2, Tar.Wf>}:
  XPS(xv, W, ok, big, nl, sn, SUC2(Arr.C4.Nat.up(55n, 1n), ONE(54n)))
