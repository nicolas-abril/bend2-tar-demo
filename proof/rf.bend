# tar x's window, filled: the fill of a file's window (QFill from base b
# of k bytes, into the perfect tree tar holds) leaves a perfect tree whose
# first k bytes are the file's from b on (RFW, over sw.bend's FILL).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../core.bend as Tar
import ./sw.bend as SW

# a window: the array a is a perfect tree's whose first K bytes are Y's
def Wn(-a: Array<U32>, +Y: List<&2, U32>, +K: Nat) -> Type:
  Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, {Arr.AR.toArr(t) == a : Array<U32>}, e => Sigma<&1, &1, {Arr.AR.perf(18n, t) == True{} : Bool}, p => {List.take(&2, U32, Y, K) == Lk.UL(18n, t, K, []) : List<&2, U32>}>>>

# Bytes
# -----

def BOK(xs: List<&2, U32>, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {BL.bytes(xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      +e2 = BOK(t, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      Equal.trans(List<&2, U32>, Con{BL.byte(x), BL.bytes(t)}, Con{x, BL.bytes(t)}, Con{x, t}, Equal.cong(U32, List<&2, U32>, z => Con{z, BL.bytes(t)}, BL.byte(x), x, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, BL.bytes(t), t, e2))

def BOT(xs: List<&2, U32>, k: Nat, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {BL.bytes_ok(List.take(&2, U32, xs, k)) == True{} : Bool}:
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
          %Equal.sym(Bool, U32.is_lt(x, 256), True{}, Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h)) : {Bool.and(_, BL.bytes_ok(List.take(&2, U32, t, q))) == True{} : Bool}
          BOT(t, q, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))

def BOD(xs: List<&2, U32>, k: Nat, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {BL.bytes_ok(List.drop(&2, U32, xs, k)) == True{} : Bool}:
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
          BOD(t, q, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))

# The fill
# --------

def RF1(+xs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +hbx: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(18n)) == True{} : Bool}) -> {Tar.wb_go(xs, Arr.AR.toArr(T), 0) == Arr.AR.toArr(SW.wgT(18n, xs, T, 0n)) : Array<U32>}:
  SW.WGA(18n, {==}, {==}, xs, T, h, 0, 0n, {==}, Nt.lt.rw(Nat.add(0n, Pk.lenn(xs)), Pk.lenn(xs), Lk.Bd(18n), {==}, hbx))

def RF2(+xs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +k: U32, +ek: {U32.to_nat(k) == Pk.lenn(xs) : Nat}, +hbx: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(18n)) == True{} : Bool}) -> {BL.unpack(Arr.AR.toArr(SW.wgT(18n, xs, T, 0n)), k) == BL.bytes(xs) : List<&2, U32>}:
  SW.FILL(18n, {==}, {==}, xs, T, h, k, ek, hbx)

def RF3(+T2: Arr.D.BT, +hp: {Arr.AR.perf(18n, T2) == True{} : Bool}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hb: {Nat.is_lt(K, Lk.Bd(18n)) == True{} : Bool}) -> {BL.unpack(Arr.AR.toArr(T2), k) == Lk.UL(18n, T2, K, []) : List<&2, U32>}:
  Lk.unpack.ok(18n, {==}, T2, hp, k, K, hk, Nt.lt.succ(K, Lk.Bd(18n), hb))

# K bytes of Y from the window's start, into a perfect tree: a window of Y
def RFK(+Y: List<&2, U32>, +hY: {BL.bytes_ok(Y) == True{} : Bool}, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hK: {Pk.lenn(List.take(&2, U32, Y, K)) == K : Nat}, +hb: {Nat.is_lt(K, Lk.Bd(18n)) == True{} : Bool}) -> Wn(Tar.wb_go(List.take(&2, U32, Y, K), Arr.AR.toArr(T), 0), Y, K):
  -L = List<&2, U32>
  +xs = List.take(&2, U32, Y, K)
  +T2 = SW.wgT(18n, xs, T, 0n)
  +hp = SW.WGP(18n, xs, T, 0n, h)
  +hbx = Nt.lt.rw(Pk.lenn(xs), K, Lk.Bd(18n), hK, hb)
  +ea = RF1(xs, T, h, hbx)
  +ek = Equal.trans(Nat, U32.to_nat(k), K, Pk.lenn(xs), hk, Equal.sym(Nat, Pk.lenn(xs), K, hK))
  +eF = RF2(xs, T, h, k, ek, hbx)
  +eU = RF3(T2, hp, k, K, hk, hb)
  +hw = Equal.trans(L, xs, BL.bytes(xs), Lk.UL(18n, T2, K, []), Equal.sym(L, BL.bytes(xs), xs, BOK(xs, BOT(Y, K, hY))), Equal.trans(L, BL.bytes(xs), BL.unpack(Arr.AR.toArr(T2), k), Lk.UL(18n, T2, K, []), Equal.sym(L, BL.unpack(Arr.AR.toArr(T2), k), BL.bytes(xs), eF), eU))
  (T2, (Equal.sym(Array<U32>, Tar.wb_go(xs, Arr.AR.toArr(T), 0), Arr.AR.toArr(T2), ea), (hp, hw)))
