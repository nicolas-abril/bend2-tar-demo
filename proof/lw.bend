# tar x's window is large (at most 2^30 bytes) when the archive is: a
# prefix (LGT) and a suffix (LGD) of a large list are large, so a window
# of the archive's bytes from any base is (LWN). 2^30 is never expanded:
# every bound comes from the hypothesis.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/lists.bend as BL

# a prefix of a list large from n is large from n
def LGT(xs: List<&2, U32>, k: Nat, +n: U32, +h: {BL.large_go(xs, n) == True{} : Bool}) -> {BL.large_go(List.take(&2, U32, xs, k), n) == True{} : Bool}:
  match xs:
    case Nil{}:
      match k:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case Con{+x, +t}:
      match k:
        case 0n:
          {==}
        case 1n+q:
          %Equal.sym(Bool, U32.is_lt(n, BL.pow2(30n)), True{}, Arr.BP.and.l(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), h)) : {Bool.and(_, BL.large_go(List.take(&2, U32, t, q), (n + 1 : U32))) == True{} : Bool}
          LGT(t, q, (n + 1 : U32), Arr.BP.and.r(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), h))

# large from n + 1, n below 2^30: large from n
def LGS(xs: List<&2, U32>, +n: U32, +h: {BL.large_go(xs, (n + 1 : U32)) == True{} : Bool}, +hn: {U32.is_lt(n, BL.pow2(30n)) == True{} : Bool}) -> {BL.large_go(xs, n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, U32.is_lt(n, BL.pow2(30n)), True{}, hn) : {Bool.and(_, BL.large_go(t, (n + 1 : U32))) == True{} : Bool}
      LGS(t, (n + 1 : U32), Arr.BP.and.r(U32.is_lt((n + 1 : U32), BL.pow2(30n)), BL.large_go(t, ((n + 1 : U32) + 1 : U32)), h), Arr.BP.and.l(U32.is_lt((n + 1 : U32), BL.pow2(30n)), BL.large_go(t, ((n + 1 : U32) + 1 : U32)), h))

# a suffix of a large list is large
def LGD(xs: List<&2, U32>, k: Nat, +h: {BL.large_go(xs, 0) == True{} : Bool}) -> {BL.large_go(List.drop(&2, U32, xs, k), 0) == True{} : Bool}:
  match xs:
    case Nil{}:
      match k:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case Con{+x, +t}:
      match k:
        case 0n:
          h
        case 1n+q:
          LGD(t, q, LGS(t, 0, Arr.BP.and.r(U32.is_lt(0, BL.pow2(30n)), BL.large_go(t, (0 + 1 : U32)), h), Arr.BP.and.l(U32.is_lt(0, BL.pow2(30n)), BL.large_go(t, (0 + 1 : U32)), h)))

# a window: K bytes of X from B
def LWN(+X: List<&2, U32>, +B: Nat, +K: Nat, +h: {BL.large(X) == True{} : Bool}) -> {BL.large(List.take(&2, U32, List.drop(&2, U32, X, B), K)) == True{} : Bool}:
  LGT(List.drop(&2, U32, X, B), K, 0, LGD(X, B, h))
