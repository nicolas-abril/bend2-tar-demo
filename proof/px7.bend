# The plain round trip: a member's data appended from the window (dt_go's
# QAppend), as a walk step: rb_go reads the window's bytes t .. t + k - 1
# (RW.RBT), which are the first k bytes of the data left (RW.WIN), so the
# latest file grows by them (xr_app: it is the member's, GL.seq); the
# phase goes from 4 to 2 (all appended) or 3 (the window's end).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fi.bend as Fi
import ./fs1.bend as F1
import ./gl.bend as GL
import ./rw.bend as RW
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px6.bend as P6

# Numbers
# -------

def U0L(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, 0), Nat.is_lt(U32.to_nat(x), U32.to_nat(0)), False{}, Arr.AR.u32.lt(x, 0),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(0)), Nat.is_lt(U32.to_nat(x), 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Nt.lt0(U32.to_nat(x))))

def UMZ(+x: U32) -> {Tar.umin(x, 0) == 0 : U32}:
  Equal.cong(Bool, U32, c => Tar.pick(c, x, 0), U32.is_lt(x, 0), False{}, U0L(x))

def ULT0(+n: U32) -> {U32.is_lt(n, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, n), Nat.is_lt(U32.to_nat(n), U32.to_nat(n)), False{}, Arr.AR.u32.lt(n, n), Fi.lerefl(U32.to_nat(n)))

def SXX(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+r:
      SXX(r)

def SUBS(+x: U32) -> {(x - x : U32) == 0 : U32}:
  Nt.uinj((x - x : U32), 0, Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(x)), U32.to_nat(0), Arr.BP.U.sub(x, x, Fi.lerefl(U32.to_nat(x))),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), U32.to_nat(x)), 0n, U32.to_nat(0), SXX(U32.to_nat(x)), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero()))))

def D3(b: Bool) -> {Nat.is_lt(P1.dph2(b, True{}), 4n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a data want at the window's end (t = n): phase below 4
def DPN(+x: U32, +n: U32) -> {Nat.is_lt(P1.dph(x, n, n), 4n) == True{} : Bool}:
  +U = Tar.umin(x, Tar.pick(U32.is_lt(n, n), (n - n : U32), 0))
  +eU = Equal.trans(U32, U, Tar.umin(x, 0), 0, Equal.cong(Bool, U32, c => Tar.umin(x, Tar.pick(c, (n - n : U32), 0)), U32.is_lt(n, n), False{}, ULT0(n)), UMZ(x))
  +eN = Equal.cong(U32, Bool, z => U32.is_eq(z, 0), U, 0, eU)
  Equal.trans(Bool, Nat.is_lt(P1.dph2(U32.is_eq(x, 0), U32.is_eq(U, 0)), 4n), Nat.is_lt(P1.dph2(U32.is_eq(x, 0), True{}), 4n), True{},
    Equal.cong(Bool, Bool, z => Nat.is_lt(P1.dph2(U32.is_eq(x, 0), z), 4n), U32.is_eq(U, 0), True{}, eN), D3(U32.is_eq(x, 0)))

# all appended: phase 2
def DPZ(+t: U32, +n: U32) -> {Nat.is_lt(P1.dph(0, t, n), 4n) == True{} : Bool}:
  {==}

# the take k: at most left, the window holds it (t + k <= n), the next phase below 4
def TKP(+left: U32, +t: U32, +n: U32, +k: U32) -> Type:
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(left), U32.to_nat(k)) == False{} : Bool}, a => Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, b => {Nat.is_lt(P1.dph((left - k : U32), (t + k : U32), n), 4n) == True{} : Bool}>>

def NT(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}:
  Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), P2.UNT(t, n, True{}, h))

def ETN(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == True{} : Bool}) -> {Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))) == U32.to_nat(n) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))), Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), U32.to_nat(n),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(t), z), U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Arr.BP.U.sub(n, t, NT(t, n, h))),
    Arr.V.Sub.back(U32.to_nat(n), U32.to_nat(t), NT(t, n, h)))

# the take is all that is left
def TKL(+left: U32, +t: U32, +n: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +ec: {U32.is_lt(left, (n - t : U32)) == True{} : Bool}) -> TKP(left, t, n, left):
  +L = U32.to_nat(left)
  +Tt = U32.to_nat(t)
  +lt1 = Nt.lt.addl(Tt, L, U32.to_nat((n - t : U32)), P2.UNT(left, (n - t : U32), True{}, ec))
  +lt2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Tt, L), U32.to_nat(n)), Nat.is_lt(Nat.add(Tt, L), Nat.add(Tt, U32.to_nat((n - t : U32)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Tt, L), z), U32.to_nat(n), Nat.add(Tt, U32.to_nat((n - t : U32))), Equal.sym(Nat, Nat.add(Tt, U32.to_nat((n - t : U32))), U32.to_nat(n), ETN(t, n, ed))), lt1)
  (Fi.lerefl(L), (Arr.V.Lt.asym(Nat.add(Tt, L), U32.to_nat(n), lt2),
    Equal.trans(Bool, Nat.is_lt(P1.dph((left - left : U32), (t + left : U32), n), 4n), Nat.is_lt(P1.dph(0, (t + left : U32), n), 4n), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(P1.dph(z, (t + left : U32), n), 4n), (left - left : U32), 0, SUBS(left)), DPZ((t + left : U32), n))))

# the take is the rest of the window
def TKR(+left: U32, +t: U32, +n: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +ec: {U32.is_lt(left, (n - t : U32)) == False{} : Bool}) -> TKP(left, t, n, (n - t : U32)):
  +N = U32.to_nat(n)
  +E = ETN(t, n, ed)
  +ev = Nt.uinj((t + (n - t : U32) : U32), n, Equal.trans(Nat, U32.to_nat((t + (n - t : U32) : U32)), Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))), N, Arr.BP.U.add(t, (n - t : U32), Nt.lt.sub(Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))), N, Arr.C4.Nat.up(32n, 1n), E, Nt.u.val(n))), E))
  (P2.UNT(left, (n - t : U32), False{}, ec), (Equal.trans(Bool, Nat.is_lt(N, Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32)))), Nat.is_lt(N, N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))), N, E), Fi.lerefl(N)),
    Equal.trans(Bool, Nat.is_lt(P1.dph((left - (n - t : U32) : U32), (t + (n - t : U32) : U32), n), 4n), Nat.is_lt(P1.dph((left - (n - t : U32) : U32), n, n), 4n), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(P1.dph((left - (n - t : U32) : U32), z, n), 4n), (t + (n - t : U32) : U32), n, ev), DPN((left - (n - t : U32) : U32), n))))

def TKc(c: Bool, +left: U32, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +ec: {U32.is_lt(left, (n - t : U32)) == c : Bool}, +ek: {Tar.pick(c, left, (n - t : U32)) == k : U32}) -> TKP(left, t, n, k):
  match c:
    case True{}:
      %ek : TKP(left, t, n, _)
      TKL(left, t, n, ed, ec)
    case False{}:
      %ek : TKP(left, t, n, _)
      TKR(left, t, n, ed, ec)

# dt_go's take k (not 0)
def TK(d: Bool, +left: U32, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == d : Bool}, +ek: {Tar.umin(left, Tar.pick(d, (n - t : U32), 0)) == k : U32}, +hk: {U32.is_eq(k, 0) == False{} : Bool}) -> TKP(left, t, n, k):
  match d:
    case True{}:
      TKc(U32.is_lt(left, (n - t : U32)), left, t, n, k, ed, {==}, ek)
    case False{}:
      Arr.C1.Bool.clash.tf(TKP(left, t, n, k), Equal.trans(Bool, True{}, U32.is_eq(k, 0), False{}, Equal.trans(Bool, True{}, U32.is_eq(Tar.umin(left, 0), 0), U32.is_eq(k, 0), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 0, Tar.umin(left, 0), Equal.sym(U32, Tar.umin(left, 0), 0, UMZ(left))), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), Tar.umin(left, 0), k, ek)), hk))

# appending: phase 4
def DP4(+left: U32, +t: U32, +n: U32, +k: U32, +ek: {Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)) == k : U32}, +hl: {U32.is_eq(left, 0) == False{} : Bool}, +hk: {U32.is_eq(k, 0) == False{} : Bool}) -> {P1.dph(left, t, n) == 4n : Nat}:
  +U = Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0))
  +e1 = Equal.trans(Bool, U32.is_eq(U, 0), U32.is_eq(k, 0), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), U, k, ek), hk)
  Equal.trans(Nat, P1.dph2(U32.is_eq(left, 0), U32.is_eq(U, 0)), P1.dph2(False{}, U32.is_eq(U, 0)), 4n,
    Equal.cong(Bool, Nat, z => P1.dph2(z, U32.is_eq(U, 0)), U32.is_eq(left, 0), False{}, hl),
    Equal.cong(Bool, Nat, z => P1.dph2(False{}, z), U32.is_eq(U, 0), False{}, e1))

# the potential: from phase 4 to one below, a unit of fuel spent
def PH4(+D: Nat, +H: Nat, +c: Nat, +p: Nat, +hc: {Nat.is_lt(c, 4n) == True{} : Bool}, +h: {Nat.is_lt(P1.ph(D, H, 4n), 1n+p) == True{} : Bool}) -> {Nat.is_lt(P1.ph(D, H, c), p) == True{} : Bool}:
  Nt.lt.le(Nat.add(P1.q4(Nat.add(D, H)), 4n), Nat.add(P1.q4(Nat.add(D, H)), c), p, Nt.lt.addl(P1.q4(Nat.add(D, H)), c, 4n, hc), h)

# a window's size bound (n <= wcap): t + k too
def BND(+N: Nat, +X: Nat, +h: {Nat.is_lt(N, X) == False{} : Bool}, +hn: {Nat.is_lt(N, Lk.Bd(18n)) == True{} : Bool}) -> {Nat.is_lt(X, Lk.Bd(18n)) == True{} : Bool}:
  Nt.ltB(X, N, Lk.Bd(18n), Nt.nlt.le(X, N, h), hn)

# Lists
# -----

def TDS(xs: List<&2, U32>, k: Nat) -> {BL.app(List.take(&2, U32, xs, k), List.drop(&2, U32, xs, k)) == xs : List<&2, U32>}:
  match xs, k:
    case Nil{}, 0n:
      {==}
    case Nil{}, 1n+q:
      {==}
    case Con{x, t}, 0n:
      {==}
    case Con{+x, t}, 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, BL.app(List.take(&2, U32, t, q), List.drop(&2, U32, t, q)), t, TDS(t, q))

def APL(xs: List<&2, U32>, +ys: List<&2, U32>) -> {BL.app(xs, ys) == List.append(&2, U32, xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, BL.app(t, ys), List.append(&2, U32, t, ys), APL(t, ys))

# The append
# ----------

# rb_go reads the slice t .. t + k - 1
def RBQ(+tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +t: U32, +k: U32, +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(k)), Lk.Bd(18n)) == True{} : Bool})
    -> {Tar.rb_go(U32.to_nat(k), Tar.Rb{Arr.AR.toArr(tr), []}, t) == Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(RW.SL(18n, tr, U32.to_nat(t), U32.to_nat(k), []), [])} : Tar.Rb}:
  RW.RBT(18n, {==}, {==}, tr, hp, U32.to_nat(k), U32.to_nat(t), [], t, {==}, hb)

def APD.k(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +v: Bool, +tr: Arr.D.BT,
    pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X),
    +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>},
    +name: String, +left: U32, +t: U32, +next: U32, +k: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +Z: List<&2, U32>,
    +hZ: {Z == BL.app(BL.zeros(P), T.xarchive(R)) : List<&2, U32>},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, Z) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 4n), 1n+p) == True{} : Bool},
    +ha: {Nat.is_lt(U32.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph((left - k : U32), (t + k : U32), n), 4n) == True{} : Bool},
    +er: {Tar.rb_go(U32.to_nat(k), Tar.Rb{Arr.AR.toArr(tr), []}, t) == Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(RW.SL(18n, tr, U32.to_nat(t), U32.to_nat(k), []), [])} : Tar.Rb})
    -> P1.pgi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CFile{n, B, S, "in"}, p, True{}, v}}, files, X, W):
  -L = List<&2, U32>
  -Fs = List<&2, Tar.Wf>
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Tt = U32.to_nat(t)
  +Kk = U32.to_nat(k)
  +Nn = U32.to_nat(n)
  +SLc = RW.SL(18n, tr, Tt, Kk, [])
  +D2 = List.drop(&2, U32, Dr, Kk)
  +hDK = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Dr), Kk), Nat.is_lt(U32.to_nat(left), Kk), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Kk), Pk.lenn(Dr), U32.to_nat(left), h2), ha)
  +eL = P2.LDT(Dr, Kk, hDK)
  +eTK = Arr.BP.U.add(t, k, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))
  +Rr = Nat.sub(Nn, Nat.add(Tt, Kk))
  +M = Nat.add(Nat.add(Tt, Kk), Rr)
  +eNr = Equal.sym(Nat, M, Nn, Arr.V.Sub.back(Nn, Nat.add(Tt, Kk), hb))
  +hw = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, Nn), Lk.UL(18n, tr, M, []),
    Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, Nn, Equal.sym(Nat, Nn, M, eNr)),
    Equal.trans(L, List.take(&2, U32, Y, Nn), Lk.UL(18n, tr, Nn, []), Lk.UL(18n, tr, M, []), hu, Equal.cong(Nat, L, z => Lk.UL(18n, tr, z, []), Nn, M, eNr)))
  +eS = Equal.trans(L, SLc, List.take(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.take(&2, U32, Dr, Kk),
    RW.WIN(18n, tr, Y, Tt, Kk, Rr, hw),
    Equal.trans(L, List.take(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.take(&2, U32, BL.app(Dr, Z), Kk), List.take(&2, U32, Dr, Kk),
      Equal.cong(L, L, z => List.take(&2, U32, z, Kk), List.drop(&2, U32, Y, Tt), BL.app(Dr, Z), h1),
      RW.TAP(Dr, Kk, Z, hDK)))
  +h1n = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat((t + k : U32))), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
    Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK),
    Equal.trans(L, List.drop(&2, U32, Y, Nat.add(Tt, Kk)), List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
      Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), F1.dd(Y, Tt, Kk)),
      Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
        Equal.cong(L, L, z => List.drop(&2, U32, z, Kk), List.drop(&2, U32, Y, Tt), BL.app(Dr, Z), h1),
        Equal.trans(L, List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, Z), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))), RW.DAP(Dr, Kk, Z, hDK),
          Equal.cong(L, L, z => BL.app(D2, z), Z, BL.app(BL.zeros(P), T.xarchive(R)), hZ)))))
  +h2n = Equal.trans(Nat, Pk.lenn(D2), Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), U32.to_nat((left - k : U32)),
    Equal.sym(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Pk.lenn(D2), Arr.V.Sub.add(Kk, Pk.lenn(D2))),
    Equal.trans(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Nat.sub(U32.to_nat(left), Kk), U32.to_nat((left - k : U32)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Kk), Nat.add(Kk, Pk.lenn(D2)), U32.to_nat(left), Equal.trans(Nat, Nat.add(Kk, Pk.lenn(D2)), Pk.lenn(Dr), U32.to_nat(left), Equal.sym(Nat, Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL), h2)),
      Equal.sym(Nat, U32.to_nat((left - k : U32)), Nat.sub(U32.to_nat(left), Kk), Arr.BP.U.sub(left, k, ha))))
  +hnt = Equal.trans(Bool, Nat.is_lt(Nn, U32.to_nat((t + k : U32))), Nat.is_lt(Nn, Nat.add(Tt, Kk)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nn, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK), hb)
  +eA = Equal.trans(L, BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, BL.app(SLc, D2)), BL.app(Dp, Dr), Lk.app.assoc(Dp, SLc, D2),
    Equal.cong(L, L, z => BL.app(Dp, z), BL.app(SLc, D2), Dr, Equal.trans(L, BL.app(SLc, D2), BL.app(List.take(&2, U32, Dr, Kk), D2), Dr, Equal.cong(L, L, z => BL.app(z, D2), SLc, List.take(&2, U32, Dr, Kk), eS), TDS(Dr, Kk))))
  +h3n = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(BL.app(Dp, SLc), D2)}, W1.wfs(R)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W,
    Equal.cong(L, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, z}, W1.wfs(R)}), BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, Dr), eA), h3)
  +h5n = Equal.trans(Nat, U32.to_nat(next), Nat.add(Nat.add(Tt, Pk.lenn(Dr)), P), Nat.add(Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)), P), h5,
    Equal.cong(Nat, Nat, z => Nat.add(z, P), Nat.add(Tt, Pk.lenn(Dr)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
      Equal.trans(Nat, Nat.add(Tt, Pk.lenn(Dr)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
        Equal.cong(Nat, Nat, z => Nat.add(Tt, z), Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL),
        Equal.trans(Nat, Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
          Equal.sym(Nat, Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Arr.C4.Nat.add_assoc(Tt, Kk, Pk.lenn(D2))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(D2)), Nat.add(Tt, Kk), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK))))))
  +hFn = PH4(Pk.lenn(Y), H, P1.dph((left - k : U32), (t + k : U32), n), p, hc, hF)
  +BB = List.reverse(&2, U32, Lk.rev_onto(SLc, []))
  +Cf : List<&2, Tar.Wf> = Con{Tar.Wf{name, Dp}, F0}
  +h0n = Equal.trans(Fs, Tar.xr_app(files, name, BB, Tar.named(name, files)), Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
    Equal.cong(Fs, Fs, z => Tar.xr_app(z, name, BB, Tar.named(name, z)), files, Cf, h0),
    Equal.trans(Fs, Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Tar.xr_app(Cf, name, BB, True{}), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
      Equal.cong(Bool, Fs, c => Tar.xr_app(Cf, name, BB, c), Tar.named(name, Cf), True{}, GL.seq(name)),
      Equal.cong(L, Fs, z => Con{Tar.Wf{name, z}, F0}, List.append(&2, U32, Dp, BB), BL.app(Dp, SLc),
        Equal.trans(L, List.append(&2, U32, Dp, BB), List.append(&2, U32, Dp, SLc), BL.app(Dp, SLc), Equal.cong(L, L, z => List.append(&2, U32, Dp, z), BB, SLc, W1.RVD(SLc)), Equal.sym(L, BL.app(Dp, SLc), List.append(&2, U32, Dp, SLc), APL(Dp, SLc))))))
  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : P1.pxi(Tar.Xt{Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CFile{n, B, S, "in"}, p, True{}, v}, Tar.xr_append(name, _, files), P1.wz(X)}, X, W)
  ({==}, ({==}, (pw, (BL.app(Dp, SLc), (D2, (P, (R, (F0, (h0n, (h1n, (h2n, (hnt, (h3n, (h4, (H, (hH, (h5n, (q, (hq, hFn)))))))))))))))))))
