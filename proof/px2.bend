# The plain round trip: lists and numbers for the walk's steps (px3.bend)
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fs1.bend as F1
import ./fi.bend as Fi
import ./px1.bend as P1
import ./rf.bend as RF
import ./mgw.bend as Mg

# Lists
# -----

# a list is T bytes, then the rest from T
def LDT(+Y: List<&2, U32>, +T: Nat, +h: {Nat.is_lt(Pk.lenn(Y), T) == False{} : Bool}) -> {Pk.lenn(Y) == Nat.add(T, Pk.lenn(List.drop(&2, U32, Y, T))) : Nat}:
  +A = List.take(&2, U32, Y, T)
  +Z = List.drop(&2, U32, Y, T)
  Equal.trans(Nat, Pk.lenn(Y), Pk.lenn(BL.app(A, Z)), Nat.add(T, Pk.lenn(Z)),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Y, BL.app(A, Z), F1.td(Y, T)),
    Equal.trans(Nat, Pk.lenn(BL.app(A, Z)), Nat.add(Pk.lenn(A), Pk.lenn(Z)), Nat.add(T, Pk.lenn(Z)), Lk.lenn.app(A, Z),
      Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(Z)), Pk.lenn(A), T, Fi.LT0(Y, T, h))))

# a list with bytes from T is longer than T
def DNL(Y: List<&2, U32>, T: Nat, +h: {Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, T))) == True{} : Bool}) -> {Nat.is_lt(T, Pk.lenn(Y)) == True{} : Bool}:
  match Y, T:
    case Nil{}, T:
      Arr.C1.Bool.clash.ft({Nat.is_lt(T, 0n) == True{} : Bool}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+p:
      DNL(t, p, h)

def AP0(A: List<&2, U32>, -B: List<&2, U32>, +h: {Nat.is_lt(0n, Pk.lenn(B)) == True{} : Bool}) -> {Nat.is_lt(0n, Pk.lenn(BL.app(A, B))) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{x, t}:
      {==}

# an archive is never empty
def XAL(R: List<&1, T.Member>) -> {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool}:
  match R:
    case Nil{}:
      {==}
    case Con{T.Member{name, data}, t}:
      AP0(T.xmember_bytes(name, data), T.xarchive(t), XAL(t))

# R handed back with its archive's length above 0 (R is linear: the value,
# its equation and the fact as one package)
def XR(-R: List<&1, T.Member>) -> Type:
  Sigma<&1, &1, List<&1, T.Member>, R2 => Sigma<&1, &1, {R2 == R : List<&1, T.Member>}, e => {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool}>>

def XALC(+name: String, +data: List<&2, U32>, -t: List<&1, T.Member>, r: XR(t)) -> XR(Con{T.Member{name, data}, t}):
  match r:
    case (t2, c):
      match c:
        case (e, h):
          (Con{T.Member{name, data}, t2}, (Equal.cong(List<&1, T.Member>, List<&1, T.Member>, z => Con{T.Member{name, data}, z}, t2, t, e), AP0(T.xmember_bytes(name, data), T.xarchive(t), h)))

def XALR(R: List<&1, T.Member>) -> XR(R):
  match R:
    case Nil{}:
      ([], ({==}, {==}))
    case Con{T.Member{+name, +data}, t}:
      XALC(name, data, t, XALR(t))

# from T, the archive of R: T < |Y|
def XLT(+Y: List<&2, U32>, +T: Nat, -R: List<&1, T.Member>, +h: {List.drop(&2, U32, Y, T) == T.xarchive(R) : List<&2, U32>}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool}) -> {Nat.is_lt(T, Pk.lenn(Y)) == True{} : Bool}:
  DNL(Y, T, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, T))), Nat.is_lt(0n, Pk.lenn(T.xarchive(R))), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(0n, Pk.lenn(l)), List.drop(&2, U32, Y, T), T.xarchive(R), h), hx))

# Numbers
# -------

def AA(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), AA(p, b, c))

# the potential drops by more than c' - c - 4 when T >= 1 bytes go
def PHR(+T1: Nat, +D: Nat, +H: Nat, +c: Nat, +c2: Nat, +p: Nat, +hc: {Nat.is_lt(c2, 4n+c) == True{} : Bool}, +h: {Nat.is_lt(P1.ph(Nat.add(1n+T1, D), H, c), 1n+p) == True{} : Bool}) -> {Nat.is_lt(P1.ph(D, H, c2), p) == True{} : Bool}:
  +W = Nat.add(D, H)
  +Z = Nat.add(Nat.add(T1, D), H)
  +eZ = Equal.trans(Nat, P1.q4(Z), P1.q4(Nat.add(T1, W)), Nat.add(P1.q4(T1), P1.q4(W)), Equal.cong(Nat, Nat, z => P1.q4(z), Z, Nat.add(T1, W), AA(T1, D, H)), Nt.DDA(T1, W))
  +m1 = Equal.trans(Bool, Nat.is_lt(P1.q4(W), 1n+P1.q4(Z)), Nat.is_lt(P1.q4(W), 1n+Nat.add(P1.q4(T1), P1.q4(W))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.q4(W), 1n+z), P1.q4(Z), Nat.add(P1.q4(T1), P1.q4(W)), eZ), Nt.le.addl(P1.q4(T1), P1.q4(W)))
  +l1 = Nt.lt.add2(c2, 4n+c, P1.q4(W), P1.q4(Z), hc, m1)
  +e2 = Nt.add.comm(c2, P1.q4(W))
  +e3 = Equal.cong(Nat, Nat, z => 4n+z, Nat.add(c, P1.q4(Z)), Nat.add(P1.q4(Z), c), Nt.add.comm(c, P1.q4(Z)))
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(P1.q4(W), c2), 4n+Nat.add(P1.q4(Z), c)), Nat.is_lt(Nat.add(c2, P1.q4(W)), 4n+Nat.add(c, P1.q4(Z))), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(P1.q4(W), c2), 4n+Nat.add(P1.q4(Z), c)), Nat.is_lt(Nat.add(c2, P1.q4(W)), 4n+Nat.add(P1.q4(Z), c)), Nat.is_lt(Nat.add(c2, P1.q4(W)), 4n+Nat.add(c, P1.q4(Z))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4n+Nat.add(P1.q4(Z), c)), Nat.add(P1.q4(W), c2), Nat.add(c2, P1.q4(W)), Equal.sym(Nat, Nat.add(c2, P1.q4(W)), Nat.add(P1.q4(W), c2), e2)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(c2, P1.q4(W)), z), 4n+Nat.add(P1.q4(Z), c), 4n+Nat.add(c, P1.q4(Z)), Equal.sym(Nat, 4n+Nat.add(c, P1.q4(Z)), 4n+Nat.add(P1.q4(Z), c), e3))),
    l1)
  Nt.lt.le2(Nat.add(P1.q4(W), c2), 4n+Nat.add(P1.q4(Z), c), p, l2, h)

def D2(b1: Bool, b2: Bool) -> {Nat.is_lt(P1.dph2(b1, b2), 5n) == True{} : Bool}:
  match b1, b2:
    case True{}, k:
      {==}
    case False{}, False{}:
      {==}
    case False{}, True{}:
      {==}

def DPH4(+left: U32, +t: U32, +n: U32) -> {Nat.is_lt(P1.dph(left, t, n), 5n) == True{} : Bool}:
  D2(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0))

# The window filled
# -----------------

# S - b, the bytes of X from b
def SUBD(+X: List<&2, U32>, +S: U32, +b: U32, +hS: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U32.to_nat(b)) == False{} : Bool}) -> {U32.to_nat((S - b : U32)) == Pk.lenn(List.drop(&2, U32, X, U32.to_nat(b))) : Nat}:
  +D = Pk.lenn(List.drop(&2, U32, X, U32.to_nat(b)))
  +hb2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(S), U32.to_nat(b)), Nat.is_lt(Pk.lenn(X), U32.to_nat(b)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(b)), U32.to_nat(S), Pk.lenn(X), hS), hb)
  +e1 = Equal.trans(Nat, U32.to_nat(S), Pk.lenn(X), Nat.add(U32.to_nat(b), D), hS, LDT(X, U32.to_nat(b), hb))
  Equal.trans(Nat, U32.to_nat((S - b : U32)), Nat.sub(U32.to_nat(S), U32.to_nat(b)), D, Arr.BP.U.sub(S, b, hb2),
    Equal.trans(Nat, Nat.sub(U32.to_nat(S), U32.to_nat(b)), Nat.sub(Nat.add(U32.to_nat(b), D), U32.to_nat(b)), D,
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(b)), U32.to_nat(S), Nat.add(U32.to_nat(b), D), e1),
      Arr.V.Sub.add(U32.to_nat(b), D)))

def UNT(+a: U32, +b: U32, c: Bool, +h: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), c, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

def ULE(+a: U32, +b: U32, c: Bool, +h: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == c : Bool}) -> {U32.is_le(a, b) == Bool.not(c) : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(c), Arr.BP.U.le(a, b), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), c, h))

def NLT(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(b, 1n+a) == True{} : Bool}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+q, 1n) == True{} : Bool}, h)
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      NLT(p, q, h)

# the fill from b: a window of X from b, umin(W, S - b) bytes (W is
# wcap, kept abstract: 1048560 is never expanded)
def PFG(+X: List<&2, U32>, +S: U32, +b: U32, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U32.to_nat(b)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, c: Bool, +ec: {U32.is_lt(W, (S - b : U32)) == c : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(b)), U32.to_nat(Tar.pick(c, W, (S - b : U32)))), Arr.AR.toArr(tr), 0), Tar.pick(c, W, (S - b : U32)), b, S, "in", X):
  match c:
    case True{}:
      +Y = List.drop(&2, U32, X, U32.to_nat(b))
      +D = Pk.lenn(Y)
      +eD = SUBD(X, S, b, hS2, hb)
      +hY = RF.BOD(X, U32.to_nat(b), hX)
      +K = U32.to_nat(W)
      +lt = Equal.trans(Bool, Nat.is_lt(K, D), Nat.is_lt(K, U32.to_nat((S - b : U32))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), D, U32.to_nat((S - b : U32)), Equal.sym(Nat, U32.to_nat((S - b : U32)), D, eD)), UNT(W, (S - b : U32), True{}, ec))
      +le = ULE((S - b : U32), W, True{}, UNT(W, (S - b : U32), True{}, ec))
      ({==}, (hS1, (hS2, (hb, (hX, (False{}, (le, ((q, (hq, (h32, lt))), (Equal.trans(Bool, U32.is_le(Tar.pick(True{}, W, (S - b : U32)), Tar.wcap()), U32.is_le(Tar.wcap(), Tar.wcap()), True{}, Equal.cong(U32, Bool, z => U32.is_le(z, Tar.wcap()), Tar.pick(True{}, W, (S - b : U32)), Tar.wcap(), hWc), {==}), RF.RFK(Y, hY, tr, hp, W, K, {==}, Fi.LT0(Y, K, Arr.V.Lt.asym(K, D, lt)), hW))))))))))
    case False{}:
      +Y = List.drop(&2, U32, X, U32.to_nat(b))
      +D = Pk.lenn(Y)
      +eD = SUBD(X, S, b, hS2, hb)
      +hY = RF.BOD(X, U32.to_nat(b), hX)
      +K = U32.to_nat((S - b : U32))
      +le = ULE((S - b : U32), (S - b : U32), False{}, Fi.lerefl(K))
      +hK = Equal.trans(Bool, Nat.is_lt(D, K), Nat.is_lt(K, K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), D, K, Equal.sym(Nat, K, D, eD)), Fi.lerefl(K))
      +kw = NLT(U32.to_nat(W), K, UNT(W, (S - b : U32), False{}, ec))
      ({==}, (hS1, (hS2, (hb, (hX, (True{}, (le, (eD, (Equal.trans(Bool, U32.is_le((S - b : U32), Tar.wcap()), U32.is_le((S - b : U32), W), True{}, Equal.cong(U32, Bool, z => U32.is_le((S - b : U32), z), Tar.wcap(), W, Equal.sym(U32, W, Tar.wcap(), hWc)), Equal.trans(Bool, U32.is_le((S - b : U32), W), Bool.not(Nat.is_lt(U32.to_nat(W), U32.to_nat((S - b : U32)))), True{}, Arr.BP.U.le((S - b : U32), W), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(W), U32.to_nat((S - b : U32))), False{}, UNT(W, (S - b : U32), False{}, ec)))), RF.RFK(Y, hY, tr, hp, (S - b : U32), K, {==}, Fi.LT0(Y, K, hK), Nt.le.lt(K, U32.to_nat(W), Lk.Bd(18n), kw, hW)))))))))))

def UMP(+a: U32, +b: U32) -> {Tar.pick(U32.is_lt(a, b), a, b) == Tar.umin(a, b) : U32}:
  {==}

def PFU(+X: List<&2, U32>, +S: U32, +b: U32, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U32.to_nat(b)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(b)), U32.to_nat(Tar.umin(W, (S - b : U32)))), Arr.AR.toArr(tr), 0), Tar.umin(W, (S - b : U32)), b, S, "in", X):
  %UMP(W, (S - b : U32)) : P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(b)), U32.to_nat(_)), Arr.AR.toArr(tr), 0), _, b, S, "in", X)
  PFG(X, S, b, W, q, hq, hW, h32, hWc, tr, hp, hS1, hS2, hb, hX, U32.is_lt(W, (S - b : U32)), {==})
