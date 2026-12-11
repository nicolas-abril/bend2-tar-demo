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
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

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

def DPH4(+left: U64.U64, +t: U32, +n: U32) -> {Nat.is_lt(P1.dph(left, t, n), 5n) == True{} : Bool}:
  D2(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0))

# The window filled
# -----------------

# S - b, the bytes of X from b (U64s)
def SUBD(+X: List<&2, U32>, +S: U64.U64, +b: U64.U64, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U64.to_nat(b)) == False{} : Bool}) -> {U64.to_nat(U64.sub(S, b)) == Pk.lenn(List.drop(&2, U32, X, U64.to_nat(b))) : Nat}:
  +B = U64.to_nat(b)
  +D = Pk.lenn(List.drop(&2, U32, X, B))
  +hb2 = Equal.trans(Bool, Nat.is_lt(U64.to_nat(S), B), Nat.is_lt(Pk.lenn(X), B), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), U64.to_nat(S), Pk.lenn(X), hS), hb)
  +e1 = Equal.trans(Nat, U64.to_nat(S), Pk.lenn(X), Nat.add(B, D), hS, LDT(X, B, hb))
  Equal.trans(Nat, U64.to_nat(U64.sub(S, b)), Nat.sub(U64.to_nat(S), B), D, UP.SUB(S, b, hb2),
    Equal.trans(Nat, Nat.sub(U64.to_nat(S), B), Nat.sub(Nat.add(B, D), B), D,
      Equal.cong(Nat, Nat, z => Nat.sub(z, B), U64.to_nat(S), Nat.add(B, D), e1),
      Arr.V.Sub.add(B, D)))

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

# min and <= by cases
def MINR(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.min(0n, 0n) == 0n : Nat}, h)
    case 0n, 1n+y:
      Arr.C1.Bool.clash.ft({Nat.min(0n, 1n+y) == 1n+y : Nat}, h)
    case 1n+x, 0n:
      {==}
    case 1n+x, 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(x, y), y, MINR(x, y, h))

def MINL(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+x, 0n:
      Arr.C1.Bool.clash.tf({Nat.min(1n+x, 0n) == 1n+x : Nat}, h)
    case 1n+x, 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(x, y), x, MINL(x, y, h))

def LEF(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(0n, 0n) == False{} : Bool}, h)
    case 0n, 1n+y:
      Arr.C1.Bool.clash.ft({Nat.is_le(0n, 1n+y) == False{} : Bool}, h)
    case 1n+x, 0n:
      {==}
    case 1n+x, 1n+y:
      LEF(x, y, h)

def LET(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+y:
      {==}
    case 1n+x, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_le(1n+x, 0n) == True{} : Bool}, h)
    case 1n+x, 1n+y:
      LET(x, y, h)

# a Bool fact about x moved to y = x
def BR(+x: Nat, +y: Nat, +e: {x == y : Nat}, +c: Bool, -P: Nat -> Bool, +h: {P(x) == c : Bool}) -> {P(y) == c : Bool}:
  Equal.trans(Bool, P(y), P(x), c, Equal.cong(Nat, Bool, P, y, x, Equal.sym(Nat, x, y, e)), h)

# the fill from b: a window of X from b, min(S - b, W) bytes (W is wcap,
# kept abstract: 1048560 is never expanded)
def PFG(+X: List<&2, U32>, +S: U64.U64, +b: U64.U64, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U64.to_nat(b)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(U32.to_nat(W), U64.to_nat(U64.sub(S, b))) == c : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U64.to_nat(b)), U32.to_nat(U64.clamp(U64.sub(S, b), W))), Arr.AR.toArr(tr), 0), U64.clamp(U64.sub(S, b), W), b, S, "in", X):
  match c:
    case True{}:
      +Y = List.drop(&2, U32, X, U64.to_nat(b))
      +D = Pk.lenn(Y)
      +Z = U64.sub(S, b)
      +n = U64.clamp(Z, W)
      +N = U32.to_nat(n)
      +Wn = U32.to_nat(W)
      +eD = SUBD(X, S, b, hS, hb)
      +hY = RF.BOD(X, U64.to_nat(b), hX)
      +eC = Equal.trans(Nat, N, Nat.min(U64.to_nat(Z), Wn), Nat.min(D, Wn), Mg.CLAMP(Z, W), Equal.cong(Nat, Nat, z => Nat.min(z, Wn), U64.to_nat(Z), D, eD))
      +eW = Equal.cong(U32, Nat, u => U32.to_nat(u), W, Tar.wcap(), hWc)
      +le0 = UP.LE(Z, U64.from_u32(n))
      +ec2 = BR(U64.to_nat(Z), D, eD, True{}, z => Nat.is_lt(Wn, z), ec)
      +eN = Equal.trans(Nat, N, Nat.min(D, Wn), Wn, eC, MINR(D, Wn, ec2))
      +e5a = BR(U64.to_nat(Z), D, eD, Nat.is_le(U64.to_nat(Z), N), z => Nat.is_le(z, N), {==})
      +e5b = BR(N, Wn, eN, Nat.is_le(D, N), z => Nat.is_le(D, z), {==})
      +e5 = Equal.trans(Bool, U64.le(Z, U64.from_u32(n)), Nat.is_le(U64.to_nat(Z), N), False{}, le0, Equal.trans(Bool, Nat.is_le(U64.to_nat(Z), N), Nat.is_le(D, N), False{}, Equal.sym(Bool, Nat.is_le(D, N), Nat.is_le(U64.to_nat(Z), N), e5a), Equal.trans(Bool, Nat.is_le(D, N), Nat.is_le(D, Wn), False{}, Equal.sym(Bool, Nat.is_le(D, Wn), Nat.is_le(D, N), e5b), LEF(D, Wn, ec2))))
      +w0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), Wn), U32.is_lt(32768, W), True{}, Equal.sym(Bool, U32.is_lt(32768, W), Nat.is_lt(U32.to_nat(32768), Wn), Arr.AR.u32.lt(32768, W)), h32)
      +w32 = Equal.trans(Bool, U32.is_lt(32768, n), Nat.is_lt(U32.to_nat(32768), N), True{}, Arr.AR.u32.lt(32768, n), BR(Wn, N, Equal.sym(Nat, N, Wn, eN), True{}, z => Nat.is_lt(U32.to_nat(32768), z), w0))
      +ltN = BR(Wn, N, Equal.sym(Nat, N, Wn, eN), True{}, z => Nat.is_lt(z, D), ec2)
      +hqN = Equal.trans(Nat, P1.q4(q), Wn, N, hq, Equal.sym(Nat, N, Wn, eN))
      +nw0 = BR(Wn, U32.to_nat(Tar.wcap()), eW, False{}, z => Nat.is_lt(z, Wn), Fi.lerefl(Wn))
      +nw = BR(Wn, N, Equal.sym(Nat, N, Wn, eN), False{}, z => Nat.is_lt(U32.to_nat(Tar.wcap()), z), nw0)
      +hle = ULE(n, Tar.wcap(), False{}, nw)
      +hK = Fi.LT0(Y, N, BR(Wn, N, Equal.sym(Nat, N, Wn, eN), False{}, z => Nat.is_lt(D, z), Arr.V.Lt.asym(Wn, D, ec2)))
      +hb18 = BR(Wn, N, Equal.sym(Nat, N, Wn, eN), True{}, z => Nat.is_lt(z, Lk.Bd(18n)), hW)
      ({==}, (hS, (hb, (hX, (False{}, (e5, ((q, (hqN, (w32, ltN))), (hle, RF.RFK(Y, hY, tr, hp, n, N, {==}, hK, hb18)))))))))
    case False{}:
      +Y = List.drop(&2, U32, X, U64.to_nat(b))
      +D = Pk.lenn(Y)
      +Z = U64.sub(S, b)
      +n = U64.clamp(Z, W)
      +N = U32.to_nat(n)
      +Wn = U32.to_nat(W)
      +eD = SUBD(X, S, b, hS, hb)
      +hY = RF.BOD(X, U64.to_nat(b), hX)
      +eC = Equal.trans(Nat, N, Nat.min(U64.to_nat(Z), Wn), Nat.min(D, Wn), Mg.CLAMP(Z, W), Equal.cong(Nat, Nat, z => Nat.min(z, Wn), U64.to_nat(Z), D, eD))
      +eW = Equal.cong(U32, Nat, u => U32.to_nat(u), W, Tar.wcap(), hWc)
      +le0 = UP.LE(Z, U64.from_u32(n))
      +ec2 = BR(U64.to_nat(Z), D, eD, False{}, z => Nat.is_lt(Wn, z), ec)
      +eN = Equal.trans(Nat, N, Nat.min(D, Wn), D, eC, MINL(D, Wn, ec2))
      +e5a = BR(U64.to_nat(Z), D, eD, Nat.is_le(U64.to_nat(Z), N), z => Nat.is_le(z, N), {==})
      +e5b = BR(N, D, eN, Nat.is_le(D, N), z => Nat.is_le(D, z), {==})
      +e5 = Equal.trans(Bool, U64.le(Z, U64.from_u32(n)), Nat.is_le(U64.to_nat(Z), N), True{}, le0, Equal.trans(Bool, Nat.is_le(U64.to_nat(Z), N), Nat.is_le(D, N), True{}, Equal.sym(Bool, Nat.is_le(D, N), Nat.is_le(U64.to_nat(Z), N), e5a), Equal.trans(Bool, Nat.is_le(D, N), Nat.is_le(D, D), True{}, Equal.sym(Bool, Nat.is_le(D, D), Nat.is_le(D, N), e5b), LET(D, D, Fi.lerefl(D)))))
      +nw0 = BR(Wn, U32.to_nat(Tar.wcap()), eW, False{}, z => Nat.is_lt(z, D), ec2)
      +nw = BR(D, N, Equal.sym(Nat, N, D, eN), False{}, z => Nat.is_lt(U32.to_nat(Tar.wcap()), z), nw0)
      +hle = ULE(n, Tar.wcap(), False{}, nw)
      +hK = Fi.LT0(Y, N, BR(D, N, Equal.sym(Nat, N, D, eN), False{}, z => Nat.is_lt(D, z), Fi.lerefl(D)))
      +hb18 = BR(D, N, Equal.sym(Nat, N, D, eN), True{}, z => Nat.is_lt(z, Lk.Bd(18n)), Nt.le.lt(D, Wn, Lk.Bd(18n), NLT(Wn, D, ec2), hW))
      ({==}, (hS, (hb, (hX, (True{}, (e5, (eN, (hle, RF.RFK(Y, hY, tr, hp, n, N, {==}, hK, hb18)))))))))

def PFU(+X: List<&2, U32>, +S: U64.U64, +b: U64.U64, +W: U32, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(W) : Nat}, +hW: {Nat.is_lt(U32.to_nat(W), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, W) == True{} : Bool}, +hWc: {W == Tar.wcap() : U32}, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hb: {Nat.is_lt(Pk.lenn(X), U64.to_nat(b)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U64.to_nat(b)), U32.to_nat(U64.clamp(U64.sub(S, b), W))), Arr.AR.toArr(tr), 0), U64.clamp(U64.sub(S, b), W), b, S, "in", X):
  PFG(X, S, b, W, q, hq, hW, h32, hWc, tr, hp, hS, hb, hX, Nat.is_lt(U32.to_nat(W), U64.to_nat(U64.sub(S, b))), {==})
