# tar x's window, read: the bytes of a perfect tree from P on (SL), as
# rb_go reads them (RBT) and as unpack lays them out (ULS); a window whose
# first n bytes are the first n of Y holds Y's bytes P .. P + k - 1 there
# (WIN); and the list facts these take (take and drop of appended lists).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../core.bend as Tar
import ./sw.bend as SW
import ./fs1.bend as F1

# Lists
# -----

# dropping a list's own length off its front
def DA(A: List<&2, U32>, +Z: List<&2, U32>) -> {List.drop(&2, U32, BL.app(A, Z), Pk.lenn(A)) == Z : List<&2, U32>}:
  match A:
    case Nil{}:
      F1.drop0(Z)
    case Con{h, t}:
      DA(t, Z)

# taking a list's own length off its front
def TA(S: List<&2, U32>, +Z: List<&2, U32>) -> {List.take(&2, U32, BL.app(S, Z), Pk.lenn(S)) == S : List<&2, U32>}:
  match S:
    case Nil{}:
      match Z:
        case Nil{}:
          {==}
        case Con{h, t}:
          {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.take(&2, U32, BL.app(t, Z), Pk.lenn(t)), t, TA(t, Z))

# taking past a list's length off its front
def TAk(A: List<&2, U32>, +m: Nat, +Z: List<&2, U32>) -> {List.take(&2, U32, BL.app(A, Z), Nat.add(Pk.lenn(A), m)) == BL.app(A, List.take(&2, U32, Z, m)) : List<&2, U32>}:
  match A:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.take(&2, U32, BL.app(t, Z), Nat.add(Pk.lenn(t), m)), BL.app(t, List.take(&2, U32, Z, m)), TAk(t, m, Z))

# taking k of a list at least k long, whatever follows
def TAP(D: List<&2, U32>, k: Nat, +Z: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(D), k) == False{} : Bool}) -> {List.take(&2, U32, BL.app(D, Z), k) == List.take(&2, U32, D, k) : List<&2, U32>}:
  match D, k:
    case Nil{}, 0n:
      match Z:
        case Nil{}:
          {==}
        case Con{x, t}:
          {==}
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.tf({List.take(&2, U32, BL.app([], Z), 1n+q) == List.take(&2, U32, [], 1n+q) : List<&2, U32>}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{+x, t}, 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, BL.app(t, Z), q), List.take(&2, U32, t, q), TAP(t, q, Z, h))

# dropping k of a list at least k long, whatever follows
def DAP(D: List<&2, U32>, k: Nat, +Z: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(D), k) == False{} : Bool}) -> {List.drop(&2, U32, BL.app(D, Z), k) == BL.app(List.drop(&2, U32, D, k), Z) : List<&2, U32>}:
  match D, k:
    case Nil{}, 0n:
      F1.drop0(Z)
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.tf({List.drop(&2, U32, BL.app([], Z), 1n+q) == BL.app(List.drop(&2, U32, [], 1n+q), Z) : List<&2, U32>}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+q:
      DAP(t, q, Z, h)

def T0(Z: List<&2, U32>) -> {List.take(&2, U32, Z, 0n) == [] : List<&2, U32>}:
  match Z:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# a take of a take
def TT(Y: List<&2, U32>, k: Nat, +r: Nat) -> {List.take(&2, U32, List.take(&2, U32, Y, Nat.add(k, r)), k) == List.take(&2, U32, Y, k) : List<&2, U32>}:
  match Y, k:
    case Nil{}, k:
      match k:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case Con{x, t}, 0n:
      T0(List.take(&2, U32, Con{x, t}, r))
    case Con{+x, t}, 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, List.take(&2, U32, t, Nat.add(q, r)), q), List.take(&2, U32, t, q), TT(t, q, r))

# a drop of a take
def DT(Y: List<&2, U32>, P: Nat, +m: Nat) -> {List.drop(&2, U32, List.take(&2, U32, Y, Nat.add(P, m)), P) == List.take(&2, U32, List.drop(&2, U32, Y, P), m) : List<&2, U32>}:
  match Y, P:
    case Nil{}, P:
      match P:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case Con{x, t}, 0n:
      F1.drop0(List.take(&2, U32, Con{x, t}, m))
    case Con{x, t}, 1n+q:
      DT(t, q, m)

# a take split in two
def TS(Y: List<&2, U32>, a: Nat, +b: Nat) -> {List.take(&2, U32, Y, Nat.add(a, b)) == BL.app(List.take(&2, U32, Y, a), List.take(&2, U32, List.drop(&2, U32, Y, a), b)) : List<&2, U32>}:
  match Y, a:
    case Nil{}, a:
      match a:
        case 0n:
          match b:
            case 0n:
              {==}
            case 1n+r:
              {==}
        case 1n+q:
          match b:
            case 0n:
              {==}
            case 1n+r:
              {==}
    case Con{x, t}, 0n:
      {==}
    case Con{+x, t}, 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, t, Nat.add(q, b)), BL.app(List.take(&2, U32, t, q), List.take(&2, U32, List.drop(&2, U32, t, q), b)), TS(t, q, b))

# The tree's bytes
# ----------------

# bytes P .. P + k - 1 of t, in order, in front of acc
def SL(+d: Nat, +t: Arr.D.BT, +P: Nat, k: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      SL(d, t, P, p, Con{Pk.M.byte(d, t, Nat.add(P, p)), acc})

def LSL(+d: Nat, +t: Arr.D.BT, +P: Nat, k: Nat, +acc: List<&2, U32>) -> {Pk.lenn(SL(d, t, P, k, acc)) == Nat.add(k, Pk.lenn(acc)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Pk.lenn(SL(d, t, P, p, Con{Pk.M.byte(d, t, Nat.add(P, p)), acc})), Nat.add(p, 1n+Pk.lenn(acc)), 1n+Nat.add(p, Pk.lenn(acc)), LSL(d, t, P, p, Con{Pk.M.byte(d, t, Nat.add(P, p)), acc}), Arr.C4.Nat.add_succ(p, Pk.lenn(acc)))

def LS0(+d: Nat, +t: Arr.D.BT, +P: Nat, +k: Nat) -> {Pk.lenn(SL(d, t, P, k, [])) == k : Nat}:
  Equal.trans(Nat, Pk.lenn(SL(d, t, P, k, [])), Nat.add(k, 0n), k, LSL(d, t, P, k, []), Arr.C4.Nat.add_zero(k))

# the slice in front of acc is the slice, then acc
def SLa(+d: Nat, +t: Arr.D.BT, +P: Nat, k: Nat, +acc: List<&2, U32>) -> {SL(d, t, P, k, acc) == BL.app(SL(d, t, P, k, []), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Pk.M.byte(d, t, Nat.add(P, p))
      Equal.trans(List<&2, U32>, SL(d, t, P, p, Con{b, acc}), BL.app(SL(d, t, P, p, []), Con{b, acc}), BL.app(SL(d, t, P, p, Con{b, []}), acc),
        SLa(d, t, P, p, Con{b, acc}),
        Equal.trans(List<&2, U32>, BL.app(SL(d, t, P, p, []), Con{b, acc}), BL.app(BL.app(SL(d, t, P, p, []), Con{b, []}), acc), BL.app(SL(d, t, P, p, Con{b, []}), acc),
          Equal.sym(List<&2, U32>, BL.app(BL.app(SL(d, t, P, p, []), Con{b, []}), acc), BL.app(SL(d, t, P, p, []), Con{b, acc}), Lk.app.assoc(SL(d, t, P, p, []), Con{b, []}, acc)),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, acc), BL.app(SL(d, t, P, p, []), Con{b, []}), SL(d, t, P, p, Con{b, []}), Equal.sym(List<&2, U32>, SL(d, t, P, p, Con{b, []}), BL.app(SL(d, t, P, p, []), Con{b, []}), SLa(d, t, P, p, Con{b, []})))))

# the slice peeled from the bottom
def SLB(+d: Nat, +t: Arr.D.BT, +P: Nat, p: Nat, +acc: List<&2, U32>) -> {SL(d, t, P, 1n+p, acc) == Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, p, acc)} : List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Con{Pk.M.byte(d, t, z), acc}, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))
    case 1n+(+q):
      +a2 : List<&2, U32> = Con{Pk.M.byte(d, t, Nat.add(P, 1n+q)), acc}
      Equal.trans(List<&2, U32>, SL(d, t, P, 1n+q, a2), Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, q, a2)}, Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, q, Con{Pk.M.byte(d, t, 1n+Nat.add(P, q)), acc})},
        SLB(d, t, P, q, a2),
        Equal.cong(Nat, List<&2, U32>, z => Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, q, Con{Pk.M.byte(d, t, z), acc})}, Nat.add(P, 1n+q), 1n+Nat.add(P, q), Arr.C4.Nat.add_succ(P, q)))

# unpack's bytes up to P, then the slice: up to P + k
def ULS(+d: Nat, +t: Arr.D.BT, +P: Nat, k: Nat, +acc: List<&2, U32>) -> {Lk.UL(d, t, P, SL(d, t, P, k, acc)) == Lk.UL(d, t, Nat.add(P, k), acc) : List<&2, U32>}:
  match k:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Lk.UL(d, t, z, acc), P, Nat.add(P, 0n), Equal.sym(Nat, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P)))
    case 1n+(+p):
      Equal.trans(List<&2, U32>, Lk.UL(d, t, P, SL(d, t, P, p, Con{Pk.M.byte(d, t, Nat.add(P, p)), acc})), Lk.UL(d, t, Nat.add(P, p), Con{Pk.M.byte(d, t, Nat.add(P, p)), acc}), Lk.UL(d, t, Nat.add(P, 1n+p), acc),
        ULS(d, t, P, p, Con{Pk.M.byte(d, t, Nat.add(P, p)), acc}),
        Equal.cong(Nat, List<&2, U32>, z => Lk.UL(d, t, z, acc), 1n+Nat.add(P, p), Nat.add(P, 1n+p), Equal.sym(Nat, Nat.add(P, 1n+p), 1n+Nat.add(P, p), Arr.C4.Nat.add_succ(P, p))))

def LUL(+d: Nat, +t: Arr.D.BT, k: Nat, +acc: List<&2, U32>) -> {Pk.lenn(Lk.UL(d, t, k, acc)) == Nat.add(k, Pk.lenn(acc)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Pk.lenn(Lk.UL(d, t, p, Con{Pk.M.byte(d, t, p), acc})), Nat.add(p, 1n+Pk.lenn(acc)), 1n+Nat.add(p, Pk.lenn(acc)), LUL(d, t, p, Con{Pk.M.byte(d, t, p), acc}), Arr.C4.Nat.add_succ(p, Pk.lenn(acc)))

def LU0(+d: Nat, +t: Arr.D.BT, +k: Nat) -> {Pk.lenn(Lk.UL(d, t, k, [])) == k : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.UL(d, t, k, [])), Nat.add(k, 0n), k, LUL(d, t, k, []), Arr.C4.Nat.add_zero(k))

# unpack's bytes up to (P + k) + r: up to P, the slice, the rest
def ULD(+d: Nat, +t: Arr.D.BT, +P: Nat, +k: Nat, +r: Nat) -> {Lk.UL(d, t, Nat.add(Nat.add(P, k), r), []) == BL.app(Lk.UL(d, t, P, []), BL.app(SL(d, t, P, k, []), SL(d, t, Nat.add(P, k), r, []))) : List<&2, U32>}:
  -L = List<&2, U32>
  +R = SL(d, t, Nat.add(P, k), r, [])
  +S = SL(d, t, P, k, [])
  +e1 = Equal.sym(L, Lk.UL(d, t, Nat.add(P, k), R), Lk.UL(d, t, Nat.add(Nat.add(P, k), r), []), ULS(d, t, Nat.add(P, k), r, []))
  +e2 = Equal.sym(L, Lk.UL(d, t, P, SL(d, t, P, k, R)), Lk.UL(d, t, Nat.add(P, k), R), ULS(d, t, P, k, R))
  +e3 = SW.ULa(d, t, P, SL(d, t, P, k, R))
  +e4 = Equal.cong(L, L, l => BL.app(Lk.UL(d, t, P, []), l), SL(d, t, P, k, R), BL.app(S, R), SLa(d, t, P, k, R))
  Equal.trans(L, Lk.UL(d, t, Nat.add(Nat.add(P, k), r), []), Lk.UL(d, t, Nat.add(P, k), R), BL.app(Lk.UL(d, t, P, []), BL.app(S, R)), e1,
    Equal.trans(L, Lk.UL(d, t, Nat.add(P, k), R), Lk.UL(d, t, P, SL(d, t, P, k, R)), BL.app(Lk.UL(d, t, P, []), BL.app(S, R)), e2,
      Equal.trans(L, Lk.UL(d, t, P, SL(d, t, P, k, R)), BL.app(Lk.UL(d, t, P, []), SL(d, t, P, k, R)), BL.app(Lk.UL(d, t, P, []), BL.app(S, R)), e3, e4)))

# a window whose first n bytes are Y's holds Y's bytes P .. P + k - 1 at
# P (n = (P + k) + r)
def WIN(+d: Nat, +t: Arr.D.BT, +Y: List<&2, U32>, +P: Nat, +k: Nat, +r: Nat, +hw: {List.take(&2, U32, Y, Nat.add(Nat.add(P, k), r)) == Lk.UL(d, t, Nat.add(Nat.add(P, k), r), []) : List<&2, U32>}) -> {SL(d, t, P, k, []) == List.take(&2, U32, List.drop(&2, U32, Y, P), k) : List<&2, U32>}:
  -L = List<&2, U32>
  +A = Lk.UL(d, t, P, [])
  +S = SL(d, t, P, k, [])
  +R = SL(d, t, Nat.add(P, k), r, [])
  +N = Nat.add(Nat.add(P, k), r)
  +M = Nat.add(P, Nat.add(k, r))
  +eN = Arr.C4.Nat.add_assoc(P, k, r)
  +eY = Equal.trans(L, List.take(&2, U32, Y, N), Lk.UL(d, t, N, []), BL.app(A, BL.app(S, R)), hw, ULD(d, t, P, k, r))
  +eY2 = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, N), BL.app(A, BL.app(S, R)), Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, N, Equal.sym(Nat, N, M, eN)), eY)
  +e1 = Equal.cong(L, L, l => List.drop(&2, U32, l, P), List.take(&2, U32, Y, M), BL.app(A, BL.app(S, R)), eY2)
  +e2 = Equal.cong(Nat, L, z => List.drop(&2, U32, BL.app(A, BL.app(S, R)), z), P, Pk.lenn(A), Equal.sym(Nat, Pk.lenn(A), P, LU0(d, t, P)))
  +e3 = Equal.trans(L, List.drop(&2, U32, List.take(&2, U32, Y, M), P), List.drop(&2, U32, BL.app(A, BL.app(S, R)), P), BL.app(S, R), e1,
    Equal.trans(L, List.drop(&2, U32, BL.app(A, BL.app(S, R)), P), List.drop(&2, U32, BL.app(A, BL.app(S, R)), Pk.lenn(A)), BL.app(S, R), e2, DA(A, BL.app(S, R))))
  +e4 = Equal.trans(L, BL.app(S, R), List.drop(&2, U32, List.take(&2, U32, Y, M), P), List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), Equal.sym(L, List.drop(&2, U32, List.take(&2, U32, Y, M), P), BL.app(S, R), e3), DT(Y, P, Nat.add(k, r)))
  +e5 = Equal.cong(Nat, L, z => List.take(&2, U32, BL.app(S, R), z), k, Pk.lenn(S), Equal.sym(Nat, Pk.lenn(S), k, LS0(d, t, P, k)))
  +e6 = Equal.trans(L, S, List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), List.take(&2, U32, BL.app(S, R), k), Equal.sym(L, List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), S, TA(S, R)), Equal.sym(L, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), e5))
  Equal.trans(L, S, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, List.drop(&2, U32, Y, P), k), e6,
    Equal.trans(L, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), k), List.take(&2, U32, List.drop(&2, U32, Y, P), k),
      Equal.cong(L, L, l => List.take(&2, U32, l, k), BL.app(S, R), List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), e4),
      TT(List.drop(&2, U32, Y, P), k, r)))

# rb_go reads the slice
def RBT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, k: Nat, +P: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), acc}, j) == Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(SL(d, t, P, k, []), acc)} : Tar.Rb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{Pk.M.byte(d, t, P), acc}
      +B = Lk.Bd(d)
      +e1 = Equal.cong(Array<U32> & U32, Tar.Rb, r => Tar.rb_go(p, Tar.rb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), Lk.bt(d, hd, t, h, j, P, hj, Nt.ab.p(P, p, B, hb)))
      +e2 = RBT(d, hd, h2, t, h, p, 1n+P, c, (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, Nt.ab.s(P, p, B, hb)), Nt.ab.lt(P, p, B, hb))
      +e3 = Equal.cong(List<&2, U32>, Tar.Rb, l => Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(l, acc)}, Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, p, [])}, SL(d, t, P, 1n+p, []), Equal.sym(List<&2, U32>, SL(d, t, P, 1n+p, []), Con{Pk.M.byte(d, t, P), SL(d, t, 1n+P, p, [])}, SLB(d, t, P, p, [])))
      Equal.trans(Tar.Rb, Tar.rb_go(p, Tar.rb_cons(Words.byte_at(Arr.AR.toArr(t), j), acc), (j + 1 : U32)), Tar.rb_go(p, Tar.rb_cons((Arr.AR.toArr(t), Pk.M.byte(d, t, P)), acc), (j + 1 : U32)), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(SL(d, t, P, 1n+p, []), acc)}, e1,
        Equal.trans(Tar.Rb, Tar.rb_go(p, Tar.Rb{Arr.AR.toArr(t), c}, (j + 1 : U32)), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(SL(d, t, 1n+P, p, []), c)}, Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(SL(d, t, P, 1n+p, []), acc)}, e2, e3))
