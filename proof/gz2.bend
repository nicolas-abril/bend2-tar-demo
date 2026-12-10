# tar x -z of good input, a window's bytes. The array of a window the
# drive shows is toArr(t) for a Data tree t (ustar's wb.bend MIR); the drive
# reads it as wbs(t, n) (gz1.bend), tar's header reads as BL.unpack (UNW:
# both are sk1's LA(t, n, 0)) and its data reads as rb_go (sk1's RBG). A
# window read out (gz1's GW: win_ok) holds out's bytes from its base:
# unpack(toArr(t), n) == take(drop(out, b), n) (WIN).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../core.bend as Tar
import ./ap.bend as AP
import ./sk1.bend as S1
import ./lw.bend as LW
import ./gz1.bend as G1
import ../../bend2-libs/u64/u64.bend as U64
import ./rw.bend as RW

# leq is equality
def LEQ(xs: List<&2, U32>, ys: List<&2, U32>, +h: {Dr.leq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +yt}:
          Arr.C1.Bool.clash.ft({[] == Con{y, yt} : List<&2, U32>}, h)
    case Con{+x, +xt}:
      match ys:
        case Nil{}:
          Arr.C1.Bool.clash.ft({Con{x, xt} == [] : List<&2, U32>}, h)
        case Con{+y, +yt}:
          +e1 = Nt.ueq(x, y, Arr.BP.and.l(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          +e2 = LEQ(xt, yt, Arr.BP.and.r(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          Equal.trans(List<&2, U32>, Con{x, xt}, Con{y, xt}, Con{y, yt},
            Equal.cong(U32, List<&2, U32>, z => Con{z, xt}, x, y, e1),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, xt, yt, e2))

# List.reverse is rev_onto; rev_onto twice
def RVU(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RVU(t, Con{h, acc})

def RR(a: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(a, b), []) == Lk.rev_onto(b, a) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RR(t, Con{h, b})

def LLA(+t: Arr.D.BT, k: Nat, +P: Nat) -> {Pk.lenn(S1.LA(t, k, P)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(S1.LA(t, p, 1n+P)), p, LLA(t, p, 1n+P))

# rb_go's list
def rbo(r: Tar.Rb) -> List<&2, U32>:
  match r:
    case Tar.Rb{a, out}:
      out

# the drive's read of the window is LA
def WBL(+t: Arr.D.BT, +n: U32) -> {G1.wbs(t, n) == S1.LA(t, U32.to_nat(n), 0n) : List<&2, U32>}:
  -L = List<&2, U32>
  +N = U32.to_nat(n)
  +LA = S1.LA(t, N, 0n)
  +e1 = Equal.trans(L, AP.rbm(t, N, [], 0), rbo(Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0)), Lk.rev_onto(LA, []),
    Equal.cong(Tar.Rb, L, r => rbo(r), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, N, [], 0)}, Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Equal.sym(Tar.Rb, Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, N, [], 0)}, AP.RBP(t, N, [], 0))),
    Equal.cong(Tar.Rb, L, r => rbo(r), Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA, [])}, S1.RBG(t, N, 0n, [], 0, {==}, S1.add0l(N, Arr.C4.Nat.up(32n, 1n), Nt.u.val(n)))))
  Equal.trans(L, List.reverse.go(&2, U32, AP.rbm(t, N, [], 0), []), Lk.rev_onto(AP.rbm(t, N, [], 0), []), LA, RVU(AP.rbm(t, N, [], 0), []),
    Equal.trans(L, Lk.rev_onto(AP.rbm(t, N, [], 0), []), Lk.rev_onto(Lk.rev_onto(LA, []), []), LA,
      Equal.cong(L, L, z => Lk.rev_onto(z, []), AP.rbm(t, N, [], 0), Lk.rev_onto(LA, []), e1), RR(LA, [])))

# tar's header reads see the same bytes
def UNW(+t: Arr.D.BT, +n: U32) -> {BL.unpack(Arr.AR.toArr(t), n) == G1.wbs(t, n) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), S1.LA(t, U32.to_nat(n), 0n), G1.wbs(t, n), S1.RS(t, U32.to_nat(n), n, {==}), Equal.sym(List<&2, U32>, G1.wbs(t, n), S1.LA(t, U32.to_nat(n), 0n), WBL(t, n)))

# a window read out holds out's bytes from its base
# BL.len counts below 2^32 (deflate's wdi LEN)
def LEN(xs: List<&2, U32>, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +h: {Nat.is_lt(Nat.add(Pk.lenn(xs), A), U) == True{} : Bool}) -> {U32.to_nat(BL.len_go(xs, a)) == Nat.add(Pk.lenn(xs), A) : Nat}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +e = Arr.C4.Nat.add_succ(Pk.lenn(t), A)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(t), 1n+A), U), Nat.is_lt(1n+Nat.add(Pk.lenn(t), A), U), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), e), h)
      +h1 = Nt.to32(1n+A, U, eU, Nt.lelt(1n+A, Nat.add(Pk.lenn(t), 1n+A), U, Nt.le.addl(Pk.lenn(t), 1n+A), h2))
      Equal.trans(Nat, U32.to_nat(BL.len_go(t, (a + 1 : U32))), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), LEN(t, (a + 1 : U32), 1n+A, Nt.succ.gen(a, A, ha, h1), U, eU, h2), e)

# a window's n bytes count n
def WLN(+t: Arr.D.BT, +n: U32) -> {U32.to_nat(BL.len(G1.wbs(t, n))) == U32.to_nat(n) : Nat}:
  -L = List<&2, U32>
  +W = G1.wbs(t, n)
  +eL = Equal.trans(Nat, Pk.lenn(W), Pk.lenn(S1.LA(t, U32.to_nat(n), 0n)), U32.to_nat(n), Equal.cong(L, Nat, z => Pk.lenn(z), W, S1.LA(t, U32.to_nat(n), 0n), WBL(t, n)), LLA(t, U32.to_nat(n), 0n))
  +eA = Equal.trans(Nat, Nat.add(Pk.lenn(W), 0n), Pk.lenn(W), U32.to_nat(n), Arr.C4.Nat.add_zero(Pk.lenn(W)), eL)
  +hb = Nt.lt.rw(Nat.add(Pk.lenn(W), 0n), U32.to_nat(n), Arr.C4.Nat.up(32n, 1n), eA, Nt.u.val(n))
  Equal.trans(Nat, U32.to_nat(BL.len(W)), Nat.add(Pk.lenn(W), 0n), U32.to_nat(n), LEN(W, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, hb), eA)

def WIN(+t: Arr.D.BT, +n: U32, +b: U64.U64, +out: List<&2, U32>, +hw: {Dr.win_ok(out, Dr.Wv{b, G1.wbs(t, n)}) == True{} : Bool})
    -> {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}:
  -L = List<&2, U32>
  +W = G1.wbs(t, n)
  +Y = List.drop(&2, U32, out, U64.to_nat(b))
  +K = U32.to_nat(BL.len(W))
  +e1 = LEQ(W, List.take(&2, U32, Y, K), hw)
  Equal.trans(L, BL.unpack(Arr.AR.toArr(t), n), W, List.take(&2, U32, Y, U32.to_nat(n)), UNW(t, n),
    Equal.trans(L, W, List.take(&2, U32, Y, K), List.take(&2, U32, Y, U32.to_nat(n)), e1, Equal.cong(Nat, L, k => List.take(&2, U32, Y, k), K, U32.to_nat(n), WLN(t, n))))

# Slices
# ------

def LAS(+t: Arr.D.BT, a: Nat, +b: Nat, +P: Nat) -> {S1.LA(t, Nat.add(a, b), P) == BL.app(S1.LA(t, a, P), S1.LA(t, b, Nat.add(P, a))) : List<&2, U32>}:
  match a:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => S1.LA(t, b, z), P, Nat.add(P, 0n), Equal.sym(Nat, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P)))
    case 1n+(+a1):
      Equal.trans(List<&2, U32>, Con{S1.BN(t, P), S1.LA(t, Nat.add(a1, b), 1n+P)}, Con{S1.BN(t, P), BL.app(S1.LA(t, a1, 1n+P), S1.LA(t, b, 1n+Nat.add(P, a1)))}, Con{S1.BN(t, P), BL.app(S1.LA(t, a1, 1n+P), S1.LA(t, b, Nat.add(P, 1n+a1)))},
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{S1.BN(t, P), z}, S1.LA(t, Nat.add(a1, b), 1n+P), BL.app(S1.LA(t, a1, 1n+P), S1.LA(t, b, 1n+Nat.add(P, a1))), LAS(t, a1, b, 1n+P)),
        Equal.cong(Nat, List<&2, U32>, z => Con{S1.BN(t, P), BL.app(S1.LA(t, a1, 1n+P), S1.LA(t, b, z))}, 1n+Nat.add(P, a1), Nat.add(P, 1n+a1), Equal.sym(Nat, Nat.add(P, 1n+a1), 1n+Nat.add(P, a1), Arr.C4.Nat.add_succ(P, a1))))

def LAD(+t: Arr.D.BT, +P: Nat, +k: Nat, +r: Nat) -> {S1.LA(t, Nat.add(P, Nat.add(k, r)), 0n) == BL.app(S1.LA(t, P, 0n), BL.app(S1.LA(t, k, P), S1.LA(t, r, Nat.add(P, k)))) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, S1.LA(t, Nat.add(P, Nat.add(k, r)), 0n), BL.app(S1.LA(t, P, 0n), S1.LA(t, Nat.add(k, r), P)), BL.app(S1.LA(t, P, 0n), BL.app(S1.LA(t, k, P), S1.LA(t, r, Nat.add(P, k)))),
    LAS(t, P, Nat.add(k, r), 0n),
    Equal.cong(L, L, z => BL.app(S1.LA(t, P, 0n), z), S1.LA(t, Nat.add(k, r), P), BL.app(S1.LA(t, k, P), S1.LA(t, r, Nat.add(P, k))), LAS(t, k, r, P)))

# a window holding Y's first P + k + r bytes holds take(k, drop(P, Y)) at P
def GWIN(+t: Arr.D.BT, +Y: List<&2, U32>, +P: Nat, +k: Nat, +r: Nat, +hw: {List.take(&2, U32, Y, Nat.add(Nat.add(P, k), r)) == S1.LA(t, Nat.add(Nat.add(P, k), r), 0n) : List<&2, U32>}) -> {S1.LA(t, k, P) == List.take(&2, U32, List.drop(&2, U32, Y, P), k) : List<&2, U32>}:
  -L = List<&2, U32>
  +A = S1.LA(t, P, 0n)
  +S = S1.LA(t, k, P)
  +R = S1.LA(t, r, Nat.add(P, k))
  +N = Nat.add(Nat.add(P, k), r)
  +M = Nat.add(P, Nat.add(k, r))
  +eN = Arr.C4.Nat.add_assoc(P, k, r)
  +eY = Equal.trans(L, List.take(&2, U32, Y, N), S1.LA(t, N, 0n), BL.app(A, BL.app(S, R)), hw, Equal.trans(L, S1.LA(t, N, 0n), S1.LA(t, M, 0n), BL.app(A, BL.app(S, R)), Equal.cong(Nat, L, z => S1.LA(t, z, 0n), N, M, eN), LAD(t, P, k, r)))
  +eY2 = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, N), BL.app(A, BL.app(S, R)), Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, N, Equal.sym(Nat, N, M, eN)), eY)
  +e1 = Equal.cong(L, L, l => List.drop(&2, U32, l, P), List.take(&2, U32, Y, M), BL.app(A, BL.app(S, R)), eY2)
  +e2 = Equal.cong(Nat, L, z => List.drop(&2, U32, BL.app(A, BL.app(S, R)), z), P, Pk.lenn(A), Equal.sym(Nat, Pk.lenn(A), P, LLA(t, P, 0n)))
  +e3 = Equal.trans(L, List.drop(&2, U32, List.take(&2, U32, Y, M), P), List.drop(&2, U32, BL.app(A, BL.app(S, R)), P), BL.app(S, R), e1,
    Equal.trans(L, List.drop(&2, U32, BL.app(A, BL.app(S, R)), P), List.drop(&2, U32, BL.app(A, BL.app(S, R)), Pk.lenn(A)), BL.app(S, R), e2, RW.DA(A, BL.app(S, R))))
  +e4 = Equal.trans(L, BL.app(S, R), List.drop(&2, U32, List.take(&2, U32, Y, M), P), List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), Equal.sym(L, List.drop(&2, U32, List.take(&2, U32, Y, M), P), BL.app(S, R), e3), RW.DT(Y, P, Nat.add(k, r)))
  +e5 = Equal.cong(Nat, L, z => List.take(&2, U32, BL.app(S, R), z), k, Pk.lenn(S), Equal.sym(Nat, Pk.lenn(S), k, LLA(t, k, P)))
  +e6 = Equal.trans(L, S, List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), List.take(&2, U32, BL.app(S, R), k), Equal.sym(L, List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), S, RW.TA(S, R)), Equal.sym(L, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, BL.app(S, R), Pk.lenn(S)), e5))
  Equal.trans(L, S, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, List.drop(&2, U32, Y, P), k), e6,
    Equal.trans(L, List.take(&2, U32, BL.app(S, R), k), List.take(&2, U32, List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), k), List.take(&2, U32, List.drop(&2, U32, Y, P), k),
      Equal.cong(L, L, l => List.take(&2, U32, l, k), BL.app(S, R), List.take(&2, U32, List.drop(&2, U32, Y, P), Nat.add(k, r)), e4),
      RW.TT(List.drop(&2, U32, Y, P), k, r)))

# WIN's window as LA
def WLA(+t: Arr.D.BT, +n: U32, +Y: List<&2, U32>, +hw: {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, Y, U32.to_nat(n)) : List<&2, U32>}) -> {List.take(&2, U32, Y, U32.to_nat(n)) == S1.LA(t, U32.to_nat(n), 0n) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, Y, U32.to_nat(n)), BL.unpack(Arr.AR.toArr(t), n), S1.LA(t, U32.to_nat(n), 0n), Equal.sym(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), List.take(&2, U32, Y, U32.to_nat(n)), hw), S1.RS(t, U32.to_nat(n), n, {==}))

# tar's data read of k bytes from P (j) in such a window
def RBW(+t: Arr.D.BT, +Y: List<&2, U32>, +P: Nat, +k: Nat, +r: Nat, +hw: {List.take(&2, U32, Y, Nat.add(Nat.add(P, k), r)) == S1.LA(t, Nat.add(Nat.add(P, k), r), 0n) : List<&2, U32>}, +out: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), out}, j) == Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, Y, P), k), out)} : Tar.Rb}:
  Equal.trans(Tar.Rb, Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), out}, j), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(S1.LA(t, k, P), out)}, Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, Y, P), k), out)},
    S1.RBG(t, k, P, out, j, hj, hb),
    Equal.cong(List<&2, U32>, Tar.Rb, l => Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(l, out)}, S1.LA(t, k, P), List.take(&2, U32, List.drop(&2, U32, Y, P), k), GWIN(t, Y, P, k, r, hw)))
