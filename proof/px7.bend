# The plain round trip: a member's data appended from the window (dt_go's
# QAppend), as a walk step: rb_go reads the window's bytes t .. t + k - 1
# (RW.RBT), which are the first k bytes of the data left (RW.WIN), so the
# latest file grows by them (xr_app: it is the member's, GL.seq); the
# phase goes from 4 to 2 (all appended) or 3 (the window's end). The take
# k = min(left, room_at(t, n)) (left a U64).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/LAWS.bend as UL
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./fi.bend as Fi
import ./fs1.bend as F1
import ./gl.bend as GL
import ./rw.bend as RW
import ./mgw.bend as Mg
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px4.bend as P4

# Numbers
# -------

def ULT0(+n: U32) -> {U32.is_lt(n, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, n), Nat.is_lt(U32.to_nat(n), U32.to_nat(n)), False{}, Arr.AR.u32.lt(n, n), Fi.lerefl(U32.to_nat(n)))

def MIN0(x: Nat) -> {Nat.min(x, 0n) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+r:
      {==}

# a clamp to no room is 0
def CZ(+x: U64.U64) -> {U64.clamp(x, 0) == 0 : U32}:
  Nt.uinj(U64.clamp(x, 0), 0, Equal.trans(Nat, U32.to_nat(U64.clamp(x, 0)), Nat.min(U64.to_nat(x), U32.to_nat(0)), U32.to_nat(0), Mg.CLAMP(x, 0),
    Equal.trans(Nat, Nat.min(U64.to_nat(x), U32.to_nat(0)), Nat.min(U64.to_nat(x), 0n), U32.to_nat(0), Equal.cong(Nat, Nat, z => Nat.min(U64.to_nat(x), z), U32.to_nat(0), 0n, Arr.BP.U.zero()),
      Equal.trans(Nat, Nat.min(U64.to_nat(x), 0n), 0n, U32.to_nat(0), MIN0(U64.to_nat(x)), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero())))))

def D3(b: Bool) -> {Nat.is_lt(P1.dph2(b, True{}), 4n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a data want at the window's end (t = n): phase below 4
def DPN(+x: U64.U64, +n: U32) -> {Nat.is_lt(P1.dph(x, n, n), 4n) == True{} : Bool}:
  +U = U64.clamp(x, Tar.room_at(n, n))
  +eU = Equal.trans(U32, U, U64.clamp(x, 0), 0, Equal.cong(Bool, U32, c => U64.clamp(x, Tar.pick(c, (n - n : U32), 0)), U32.is_lt(n, n), False{}, ULT0(n)), CZ(x))
  +eN = Equal.cong(U32, Bool, z => U32.is_eq(z, 0), U, 0, eU)
  Equal.trans(Bool, Nat.is_lt(P1.dph2(U64.is_zero(x), U32.is_eq(U, 0)), 4n), Nat.is_lt(P1.dph2(U64.is_zero(x), True{}), 4n), True{},
    Equal.cong(Bool, Bool, z => Nat.is_lt(P1.dph2(U64.is_zero(x), z), 4n), U32.is_eq(U, 0), True{}, eN), D3(U64.is_zero(x)))

# nothing left: phase 2
def DPZ(+x: U64.U64, +t: U32, +n: U32, +h: {U64.to_nat(x) == 0n : Nat}) -> {Nat.is_lt(P1.dph(x, t, n), 4n) == True{} : Bool}:
  +c = U32.is_eq(U64.clamp(x, Tar.room_at(t, n)), 0)
  +ez = Equal.trans(Bool, U64.is_zero(x), Nat.is_eq(U64.to_nat(x), 0n), True{}, UL.is_zero(x), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U64.to_nat(x), 0n, h))
  Equal.cong(Bool, Bool, z => Nat.is_lt(P1.dph2(z, c), 4n), U64.is_zero(x), True{}, ez)

# a < 1 + b: b < a is false
def LTN(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a, b:
    case 0n, y:
      Nt.lt0(y)
    case 1n+x, 0n:
      Nt.lt0.no({Nat.is_lt(0n, 1n+x) == False{} : Bool}, x, h)
    case 1n+x, 1n+y:
      LTN(x, y, h)

# the take k: at most left, the window holds it (t + k <= n), the next phase below 4
def TKP(+left: U64.U64, +t: U32, +n: U32, +k: U32) -> Type:
  Sigma<&1, &1, {Nat.is_lt(U64.to_nat(left), U32.to_nat(k)) == False{} : Bool}, a => Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, b => {Nat.is_lt(P1.dph(U64.sub_u32(left, k), (t + k : U32), n), 4n) == True{} : Bool}>>

def NT(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}:
  Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), P2.UNT(t, n, True{}, h))

def ETN(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == True{} : Bool}) -> {Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))) == U32.to_nat(n) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(t), U32.to_nat((n - t : U32))), Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), U32.to_nat(n),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(t), z), U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Arr.BP.U.sub(n, t, NT(t, n, h))),
    Arr.V.Sub.back(U32.to_nat(n), U32.to_nat(t), NT(t, n, h)))

# the take is all that is left (K = L <= R)
def TKL(+left: U64.U64, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +eK: {U32.to_nat(k) == U64.to_nat(left) : Nat}, +ec: {Nat.is_lt(U32.to_nat((n - t : U32)), U64.to_nat(left)) == False{} : Bool}) -> TKP(left, t, n, k):
  +L = U64.to_nat(left)
  +K = U32.to_nat(k)
  +Tt = U32.to_nat(t)
  +R = U32.to_nat((n - t : U32))
  +ha = Equal.trans(Bool, Nat.is_lt(L, K), Nat.is_lt(L, L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), K, L, eK), Fi.lerefl(L))
  +l1 = Nt.lt.addl(Tt, L, 1n+R, P2.NLT(R, L, ec))
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Tt, L), 1n+U32.to_nat(n)), Nat.is_lt(Nat.add(Tt, L), Nat.add(Tt, 1n+R)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Tt, L), z), 1n+U32.to_nat(n), Nat.add(Tt, 1n+R), Equal.trans(Nat, 1n+U32.to_nat(n), 1n+Nat.add(Tt, R), Nat.add(Tt, 1n+R), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(n), Nat.add(Tt, R), Equal.sym(Nat, Nat.add(Tt, R), U32.to_nat(n), ETN(t, n, ed))), Equal.sym(Nat, Nat.add(Tt, 1n+R), 1n+Nat.add(Tt, R), Arr.C4.Nat.add_succ(Tt, R)))), l1)
  +hb0 = LTN(Nat.add(Tt, L), U32.to_nat(n), l2)
  +hb = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Nat.add(Tt, K)), Nat.is_lt(U32.to_nat(n), Nat.add(Tt, L)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), Nat.add(Tt, z)), K, L, eK), hb0)
  +e0 = Equal.trans(Nat, U64.to_nat(U64.sub_u32(left, k)), Nat.sub(L, K), 0n, UP.SUBU32LE(left, k, ha), Equal.trans(Nat, Nat.sub(L, K), Nat.sub(L, L), 0n, Equal.cong(Nat, Nat, z => Nat.sub(L, z), K, L, eK), Fi.subn(L)))
  (ha, (hb, DPZ(U64.sub_u32(left, k), (t + k : U32), n, e0)))

# the take is the rest of the window (K = R < L)
def TKR(+left: U64.U64, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +eK: {U32.to_nat(k) == U32.to_nat((n - t : U32)) : Nat}, +ec: {Nat.is_lt(U32.to_nat((n - t : U32)), U64.to_nat(left)) == True{} : Bool}) -> TKP(left, t, n, k):
  +N = U32.to_nat(n)
  +K = U32.to_nat(k)
  +R = U32.to_nat((n - t : U32))
  +E = Equal.trans(Nat, Nat.add(U32.to_nat(t), K), Nat.add(U32.to_nat(t), R), N, Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(t), z), K, R, eK), ETN(t, n, ed))
  +ev = Nt.uinj((t + k : U32), n, Equal.trans(Nat, U32.to_nat((t + k : U32)), Nat.add(U32.to_nat(t), K), N, Arr.BP.U.add(t, k, Nt.lt.sub(Nat.add(U32.to_nat(t), K), N, Arr.C4.Nat.up(32n, 1n), E, Nt.u.val(n))), E))
  +ha = Equal.trans(Bool, Nat.is_lt(U64.to_nat(left), K), Nat.is_lt(U64.to_nat(left), R), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U64.to_nat(left), z), K, R, eK), Arr.V.Lt.asym(R, U64.to_nat(left), ec))
  (ha, (Equal.trans(Bool, Nat.is_lt(N, Nat.add(U32.to_nat(t), K)), Nat.is_lt(N, N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), Nat.add(U32.to_nat(t), K), N, E), Fi.lerefl(N)),
    Equal.trans(Bool, Nat.is_lt(P1.dph(U64.sub_u32(left, k), (t + k : U32), n), 4n), Nat.is_lt(P1.dph(U64.sub_u32(left, k), n, n), 4n), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(P1.dph(U64.sub_u32(left, k), z, n), 4n), (t + k : U32), n, ev), DPN(U64.sub_u32(left, k), n))))

def TKc(c: Bool, +left: U64.U64, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == True{} : Bool}, +ec: {Nat.is_lt(U32.to_nat((n - t : U32)), U64.to_nat(left)) == c : Bool}, +eK: {U32.to_nat(k) == Nat.min(U64.to_nat(left), U32.to_nat((n - t : U32))) : Nat}) -> TKP(left, t, n, k):
  match c:
    case True{}:
      TKR(left, t, n, k, ed, Equal.trans(Nat, U32.to_nat(k), Nat.min(U64.to_nat(left), U32.to_nat((n - t : U32))), U32.to_nat((n - t : U32)), eK, P2.MINR(U64.to_nat(left), U32.to_nat((n - t : U32)), ec)), ec)
    case False{}:
      TKL(left, t, n, k, ed, Equal.trans(Nat, U32.to_nat(k), Nat.min(U64.to_nat(left), U32.to_nat((n - t : U32))), U64.to_nat(left), eK, P2.MINL(U64.to_nat(left), U32.to_nat((n - t : U32)), ec)), ec)

# dt_go's take k (not 0)
def TKd(d: Bool, +left: U64.U64, +t: U32, +n: U32, +k: U32, +ed: {U32.is_lt(t, n) == d : Bool}, +ek: {U64.clamp(left, Tar.pick(d, (n - t : U32), 0)) == k : U32}, +hk: {U32.is_eq(k, 0) == False{} : Bool}) -> TKP(left, t, n, k):
  match d:
    case True{}:
      +eK = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U64.clamp(left, (n - t : U32))), Nat.min(U64.to_nat(left), U32.to_nat((n - t : U32))), Equal.cong(U32, Nat, z => U32.to_nat(z), k, U64.clamp(left, (n - t : U32)), Equal.sym(U32, U64.clamp(left, (n - t : U32)), k, ek)), Mg.CLAMP(left, (n - t : U32)))
      TKc(Nat.is_lt(U32.to_nat((n - t : U32)), U64.to_nat(left)), left, t, n, k, ed, {==}, eK)
    case False{}:
      Arr.C1.Bool.clash.tf(TKP(left, t, n, k), Equal.trans(Bool, True{}, U32.is_eq(k, 0), False{}, Equal.trans(Bool, True{}, U32.is_eq(U64.clamp(left, 0), 0), U32.is_eq(k, 0), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 0, U64.clamp(left, 0), Equal.sym(U32, U64.clamp(left, 0), 0, CZ(left))), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), U64.clamp(left, 0), k, ek)), hk))

def TK(+left: U64.U64, +t: U32, +n: U32, +k: U32, +ek: {U64.clamp(left, Tar.room_at(t, n)) == k : U32}, +hk: {U32.is_eq(k, 0) == False{} : Bool}) -> TKP(left, t, n, k):
  TKd(U32.is_lt(t, n), left, t, n, k, {==}, ek, hk)

# appending: phase 4
def DP4(+left: U64.U64, +t: U32, +n: U32, +k: U32, +ek: {U64.clamp(left, Tar.room_at(t, n)) == k : U32}, +hl: {U64.is_zero(left) == False{} : Bool}, +hk: {U32.is_eq(k, 0) == False{} : Bool}) -> {P1.dph(left, t, n) == 4n : Nat}:
  +U = U64.clamp(left, Tar.room_at(t, n))
  +e1 = Equal.trans(Bool, U32.is_eq(U, 0), U32.is_eq(k, 0), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), U, k, ek), hk)
  Equal.trans(Nat, P1.dph2(U64.is_zero(left), U32.is_eq(U, 0)), P1.dph2(False{}, U32.is_eq(U, 0)), 4n,
    Equal.cong(Bool, Nat, z => P1.dph2(z, U32.is_eq(U, 0)), U64.is_zero(left), False{}, hl),
    Equal.cong(Bool, Nat, z => P1.dph2(False{}, z), U32.is_eq(U, 0), False{}, e1))

# the potential: from phase 4 to one below, a look spent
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

def APD.k(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U64.U64, +S: U64.U64, +p: Nat, +o: U64.U64, +v: Bool, +tr: Arr.D.BT,
    pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X),
    +hu: {List.take(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>},
    +name: String, +left: U64.U64, +t: U32, +pad: U32, +k: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +Z: List<&2, U32>,
    +hZ: {Z == BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R)) : List<&2, U32>},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, Z) : List<&2, U32>},
    +hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool}, +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, 4n), 1n+P1.bud(p, o)) == True{} : Bool},
    +ha: {Nat.is_lt(U64.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph(U64.sub_u32(left, k), (t + k : U32), n), 4n) == True{} : Bool},
    +er: {Tar.rb_go(U32.to_nat(k), Tar.Rb{Arr.AR.toArr(tr), []}, t) == Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(RW.SL(18n, tr, U32.to_nat(t), U32.to_nat(k), []), [])} : Tar.Rb})
    -> P1.pgi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, U64.sub_u32(left, k), (t + k : U32), pad}, Tar.CFile{n, B, S, "in"}, p, o, True{}, v}}, files, X, W):
  -L = List<&2, U32>
  -Fs = List<&2, Tar.Wf>
  +Y = List.drop(&2, U32, X, U64.to_nat(B))
  +Tt = U32.to_nat(t)
  +Kk = U32.to_nat(k)
  +Nn = U32.to_nat(n)
  +Pd = U32.to_nat(pad)
  +SLc = RW.SL(18n, tr, Tt, Kk, [])
  +D2 = List.drop(&2, U32, Dr, Kk)
  +hDK = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Dr), Kk), Nat.is_lt(U64.to_nat(left), Kk), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Kk), Pk.lenn(Dr), U64.to_nat(left), h2), ha)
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
  +h1n = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat((t + k : U32))), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), BL.app(D2, BL.app(BL.zeros(Pd), T.xarchive(R))),
    Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK),
    Equal.trans(L, List.drop(&2, U32, Y, Nat.add(Tt, Kk)), List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), BL.app(D2, BL.app(BL.zeros(Pd), T.xarchive(R))),
      Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), F1.dd(Y, Tt, Kk)),
      Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, BL.app(BL.zeros(Pd), T.xarchive(R))),
        Equal.cong(L, L, z => List.drop(&2, U32, z, Kk), List.drop(&2, U32, Y, Tt), BL.app(Dr, Z), h1),
        Equal.trans(L, List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, Z), BL.app(D2, BL.app(BL.zeros(Pd), T.xarchive(R))), RW.DAP(Dr, Kk, Z, hDK),
          Equal.cong(L, L, z => BL.app(D2, z), Z, BL.app(BL.zeros(Pd), T.xarchive(R)), hZ)))))
  +h2n = Equal.trans(Nat, Pk.lenn(D2), Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), U64.to_nat(U64.sub_u32(left, k)),
    Equal.sym(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Pk.lenn(D2), Arr.V.Sub.add(Kk, Pk.lenn(D2))),
    Equal.trans(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Nat.sub(U64.to_nat(left), Kk), U64.to_nat(U64.sub_u32(left, k)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Kk), Nat.add(Kk, Pk.lenn(D2)), U64.to_nat(left), Equal.trans(Nat, Nat.add(Kk, Pk.lenn(D2)), Pk.lenn(Dr), U64.to_nat(left), Equal.sym(Nat, Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL), h2)),
      Equal.sym(Nat, U64.to_nat(U64.sub_u32(left, k)), Nat.sub(U64.to_nat(left), Kk), UP.SUBU32LE(left, k, ha))))
  +hnt = Equal.trans(Bool, Nat.is_lt(Nn, U32.to_nat((t + k : U32))), Nat.is_lt(Nn, Nat.add(Tt, Kk)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nn, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK), hb)
  +eA = Equal.trans(L, BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, BL.app(SLc, D2)), BL.app(Dp, Dr), Lk.app.assoc(Dp, SLc, D2),
    Equal.cong(L, L, z => BL.app(Dp, z), BL.app(SLc, D2), Dr, Equal.trans(L, BL.app(SLc, D2), BL.app(List.take(&2, U32, Dr, Kk), D2), Dr, Equal.cong(L, L, z => BL.app(z, D2), SLc, List.take(&2, U32, Dr, Kk), eS), TDS(Dr, Kk))))
  +h3n = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(BL.app(Dp, SLc), D2)}, W1.wfs(R)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W,
    Equal.cong(L, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, z}, W1.wfs(R)}), BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, Dr), eA), h3)
  +hqn = Equal.trans(Nat, P1.q4(q), Nat.add(Nat.add(Tt, Pk.lenn(Dr)), Pd), Nat.add(Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)), Pd), hq,
    Equal.cong(Nat, Nat, z => Nat.add(z, Pd), Nat.add(Tt, Pk.lenn(Dr)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
      Equal.trans(Nat, Nat.add(Tt, Pk.lenn(Dr)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
        Equal.cong(Nat, Nat, z => Nat.add(Tt, z), Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL),
        Equal.trans(Nat, Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
          Equal.sym(Nat, Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Arr.C4.Nat.add_assoc(Tt, Kk, Pk.lenn(D2))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(D2)), Nat.add(Tt, Kk), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK))))))
  +hFn = PH4(Pk.lenn(Y), H, P1.dph(U64.sub_u32(left, k), (t + k : U32), n), P1.bud(p, o), hc, hF)
  +BB = List.reverse(&2, U32, Lk.rev_onto(SLc, []))
  +Cf : List<&2, Tar.Wf> = Con{Tar.Wf{name, Dp}, F0}
  +h0n = Equal.trans(Fs, Tar.xr_app(files, name, BB, Tar.named(name, files)), Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
    Equal.cong(Fs, Fs, z => Tar.xr_app(z, name, BB, Tar.named(name, z)), files, Cf, h0),
    Equal.trans(Fs, Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Tar.xr_app(Cf, name, BB, True{}), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
      Equal.cong(Bool, Fs, c => Tar.xr_app(Cf, name, BB, c), Tar.named(name, Cf), True{}, GL.seq(name)),
      Equal.cong(L, Fs, z => Con{Tar.Wf{name, z}, F0}, List.append(&2, U32, Dp, BB), BL.app(Dp, SLc),
        Equal.trans(L, List.append(&2, U32, Dp, BB), List.append(&2, U32, Dp, SLc), BL.app(Dp, SLc), Equal.cong(L, L, z => List.append(&2, U32, Dp, z), BB, SLc, W1.RVD(SLc)), Equal.sym(L, BL.app(Dp, SLc), List.append(&2, U32, Dp, SLc), APL(Dp, SLc))))))
  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : P1.pxi(Tar.Xt{Tar.SOArr{Tar.WData{name, U64.sub_u32(left, k), (t + k : U32), pad}, Tar.CFile{n, B, S, "in"}, p, o, True{}, v}, Tar.xr_append(name, _, files), P1.wz(X)}, X, W)
  ({==}, ({==}, (pw, (BL.app(Dp, SLc), (D2, (R, (F0, (h0n, (h1n, (hP, (h2n, (hnt, (h3n, (h4, (H, (hH, (q, (hqn, hFn))))))))))))))))))
