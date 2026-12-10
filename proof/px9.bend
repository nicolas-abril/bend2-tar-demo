# The plain round trip, a member's header in a window: the size bound
# hd_end asks (a large list's length is at most 2^30, so at most 2^31:
# SZB), and large lists' parts (LAPL, LAPR).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ./rw.bend as RW
import ./lw.bend as LW
import ./wk1.bend as W1
import ./px2.bend as P2

# n < c: n + 1 <= c
def SUC(+n: U32, +c: U32, +h: {U32.is_lt(n, c) == True{} : Bool}) -> {U32.is_le((n + 1 : U32), c) == True{} : Bool}:
  +lt = P2.UNT(n, c, True{}, h)
  +e1 = Nt.succ.gen(n, U32.to_nat(n), {==}, Nt.lt.st(U32.to_nat(n), U32.to_nat(c), Arr.C4.Nat.up(32n, 1n), lt, Nt.u.val(c)))
  Equal.trans(Bool, U32.is_le((n + 1 : U32), c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat((n + 1 : U32)))), True{}, Arr.BP.U.le((n + 1 : U32), c),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat((n + 1 : U32)))), Bool.not(Nat.is_lt(U32.to_nat(c), 1n+U32.to_nat(n))), True{},
      Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(U32.to_nat(c), z)), U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), e1),
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), 1n+U32.to_nat(n)), False{}, Nt.lt.nsucc(U32.to_nat(n), U32.to_nat(c), lt))))

# U32 order: a <= b, b <= c: a <= c
def LEQ(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  +A = U32.to_nat(a)
  +B = U32.to_nat(b)
  +C = U32.to_nat(c)
  +n1 = W1.not.t(Nat.is_lt(B, A), Equal.trans(Bool, Bool.not(Nat.is_lt(B, A)), U32.is_le(a, b), True{}, Equal.sym(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(B, A)), Arr.BP.U.le(a, b)), h1))
  +n2 = W1.not.t(Nat.is_lt(C, B), Equal.trans(Bool, Bool.not(Nat.is_lt(C, B)), U32.is_le(b, c), True{}, Equal.sym(Bool, U32.is_le(b, c), Bool.not(Nat.is_lt(C, B)), Arr.BP.U.le(b, c)), h2))
  +n3 = Nt.le.flip(A, C, Nt.le.trans(A, B, C, Nt.nlt.le(A, B, n1), Nt.nlt.le(B, C, n2)))
  Equal.trans(Bool, U32.is_le(a, c), Bool.not(Nat.is_lt(C, A)), True{}, Arr.BP.U.le(a, c), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(C, A), False{}, n3))

# a large list counted from n (n <= 2^30): at most 2^30
def LBL(xs: List<&2, U32>, +n: U32, +hl: {BL.large_go(xs, n) == True{} : Bool}, +hn: {U32.is_le(n, BL.pow2(30n)) == True{} : Bool}) -> {U32.is_le(BL.len_go(xs, n), BL.pow2(30n)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hn
    case Con{h, +t}:
      LBL(t, (n + 1 : U32), Arr.BP.and.r(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), hl), SUC(n, BL.pow2(30n), Arr.BP.and.l(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), hl)))

# a large list's length is at most 2^31
def SZB(+xs: List<&2, U32>, +hl: {BL.large(xs) == True{} : Bool}) -> {U32.is_le(BL.len(xs), 2147483648) == True{} : Bool}:
  LEQ(BL.len_go(xs, 0), BL.pow2(30n), 2147483648, LBL(xs, 0, hl, {==}), {==})

# parts of a large list
def LAPL(+A: List<&2, U32>, +B: List<&2, U32>, +h: {BL.large(BL.app(A, B)) == True{} : Bool}) -> {BL.large(B) == True{} : Bool}:
  Equal.trans(Bool, BL.large_go(B, 0), BL.large_go(List.drop(&2, U32, BL.app(A, B), Pk.lenn(A)), 0), True{},
    Equal.cong(List<&2, U32>, Bool, z => BL.large_go(z, 0), B, List.drop(&2, U32, BL.app(A, B), Pk.lenn(A)), Equal.sym(List<&2, U32>, List.drop(&2, U32, BL.app(A, B), Pk.lenn(A)), B, RW.DA(A, B))),
    LW.LGD(BL.app(A, B), Pk.lenn(A), h))

def LAPR(+A: List<&2, U32>, +B: List<&2, U32>, +h: {BL.large(BL.app(A, B)) == True{} : Bool}) -> {BL.large(A) == True{} : Bool}:
  Equal.trans(Bool, BL.large_go(A, 0), BL.large_go(List.take(&2, U32, BL.app(A, B), Pk.lenn(A)), 0), True{},
    Equal.cong(List<&2, U32>, Bool, z => BL.large_go(z, 0), A, List.take(&2, U32, BL.app(A, B), Pk.lenn(A)), Equal.sym(List<&2, U32>, List.take(&2, U32, BL.app(A, B), Pk.lenn(A)), A, RW.TA(A, B))),
    LW.LGT(BL.app(A, B), Pk.lenn(A), 0, h))
