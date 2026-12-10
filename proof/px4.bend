# The plain round trip: one look at a file window keeps px1's invariant
# (the step), and the walk until its next request keeps it (PLX).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fi.bend as Fi
import ./mgw.bend as Mg
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px3.bend as P3

# what the walk does next, its fuel F
def pay(act: Tar.Act, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match act:
    case Tar.AcGo{g}:
      P1.pgi(g, files, X, W)
    case Tar.AcWin{w, a, src}:
      P1.pwi(w, a, src, F, files, X, W)
    case Tar.AcRd{w, q, path}:
      Empty

# as its value, equation and fact
def PAD(e: Tar.Act, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, Tar.Act, y => Sigma<&1, &1, {e == y : Tar.Act}, h => pay(y, F, files, X, W)>>

# Numbers
# -------

def UMA(+t: U32, +R: U32, +h: {Nat.is_lt(U32.to_nat(t), U32.to_nat(R)) == True{} : Bool}) -> {Tar.umin(t, R) == t : U32}:
  Equal.cong(Bool, U32, c => Tar.pick(c, t, R), U32.is_lt(t, R), True{}, Equal.trans(Bool, U32.is_lt(t, R), Nat.is_lt(U32.to_nat(t), U32.to_nat(R)), True{}, Arr.AR.u32.lt(t, R), h))

def NOTF(c: Bool, +h: {Bool.not(c) == False{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)

def NZ(M: Nat, k: Nat, +h: {Nat.is_lt(M, k) == True{} : Bool}) -> Sigma<&1, &1, Nat, T1 => {k == 1n+T1 : Nat}>:
  match M, k:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, T1 => {0n == 1n+T1 : Nat}>, h)
    case 0n, 1n+q:
      (q, {==})
    case 1n+m, 0n:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, T1 => {0n == 1n+T1 : Nat}>, h)
    case 1n+m, 1n+q:
      (q, {==})

# a head not in room: past 0
def TPOS(+n: U32, +t: U32, +h32: {U32.is_lt(32768, n) == True{} : Bool}, +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == False{} : Bool}) -> Sigma<&1, &1, Nat, T1 => {U32.to_nat(t) == 1n+T1 : Nat}>:
  +m = (n - 32768 : U32)
  +h1 = Equal.trans(Bool, U32.is_le(t, m), (U32.is_lt(32768, n) && U32.is_le(t, m)), False{}, Equal.cong(Bool, Bool, c => (c && U32.is_le(t, m)), True{}, U32.is_lt(32768, n), Equal.sym(Bool, U32.is_lt(32768, n), True{}, h32)), hr)
  +h2 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(m), U32.to_nat(t))), U32.is_le(t, m), False{}, Equal.sym(Bool, U32.is_le(t, m), Bool.not(Nat.is_lt(U32.to_nat(m), U32.to_nat(t))), Arr.BP.U.le(t, m)), h1)
  NZ(U32.to_nat(m), U32.to_nat(t), NOTF(Nat.is_lt(U32.to_nat(m), U32.to_nat(t)), h2))

# the bytes dropped: all of t, which is inside Y
def TSS(+X: List<&2, U32>, +S: U32, +B: U32, +t: U32, +T1: Nat, -R: List<&1, T.Member>, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool})
    -> {U32.to_nat(Tar.umin(t, (S - B : U32))) == 1n+T1 : Nat}:
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +lt = P2.XLT(Y, U32.to_nat(t), R, hd, hx)
  +lt2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat((S - B : U32))), Nat.is_lt(U32.to_nat(t), Pk.lenn(Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(t), z), U32.to_nat((S - B : U32)), Pk.lenn(Y), P2.SUBD(X, S, B, hS2, hB)), lt)
  Equal.trans(Nat, U32.to_nat(Tar.umin(t, (S - B : U32))), U32.to_nat(t), 1n+T1, Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.umin(t, (S - B : U32)), t, UMA(t, (S - B : U32), lt2)), ht)

# The head refilled
# -----------------

def HRF2(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +n: U32, +t: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, R2: List<&1, T.Member>, -R: List<&1, T.Member>, +e: {R2 == R : List<&1, T.Member>}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool},
    +qw: Nat, +hqw: {P1.q4(qw) == U32.to_nat(Tar.wcap()) : Nat}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool})
    -> PAD(Tar.refill(p, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), p, files, X, W):
  (Tar.refill(p, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), ({==},
    P3.RFH(X, W, files, S, B, t, Tar.umin(t, (S - B : U32)), T1, p, v, tr, R, (R2, (e, hx)), Tar.wcap(), qw, H, hH, hqw, Mg.BD18(), {==}, {==}, hp, hS1, hS2, hB, hX, ht, TSS(X, S, B, t, T1, R, hS2, hB, ht, hd, hx), hd, h2, h3, hF)))
