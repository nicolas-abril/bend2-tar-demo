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
