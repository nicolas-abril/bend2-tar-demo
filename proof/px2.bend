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

# from T, the archive of R: T < |Y|
def XLT(+Y: List<&2, U32>, +T: Nat, R: List<&1, T.Member>, +h: {List.drop(&2, U32, Y, T) == T.xarchive(R) : List<&2, U32>}) -> {Nat.is_lt(T, Pk.lenn(Y)) == True{} : Bool}:
  DNL(Y, T, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, T))), Nat.is_lt(0n, Pk.lenn(T.xarchive(R))), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(0n, Pk.lenn(l)), List.drop(&2, U32, Y, T), T.xarchive(R), h), XAL(R)))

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
