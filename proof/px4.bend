# The plain round trip: numbers for the walk's steps, and a member's data
# at the window's end refilled (RFD, px1's invariant): the data want at
# t = n (the window's end, past 32 KiB, t = 4 qn) moves to 0 in the window
# from B + t; its pad is kept.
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
import ./mgw.bend as Mg
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px3.bend as P3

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

def ANTI(a: Nat, b: Nat, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(b, a) == False{} : Bool}) -> {a == b : Nat}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Arr.C1.Bool.clash.tf({0n == 1n+q : Nat}, h1)
    case 1n+r, 0n:
      Arr.C1.Bool.clash.tf({1n+r == 0n : Nat}, h2)
    case 1n+r, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, r, q, ANTI(r, q, h1, h2))

def SUBZ(N: Nat, M: Nat, +h: {Nat.is_lt(M, N) == True{} : Bool}, +e: {Nat.sub(N, M) == 0n : Nat}) -> Empty:
  match N, M:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft(Empty, h)
    case 0n, 1n+m:
      Arr.C1.Bool.clash.ft(Empty, h)
    case 1n+r, 0n:
      Arr.C1.Bool.clash.tf(Empty, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 1n+r, 0n, e))
    case 1n+r, 1n+m:
      SUBZ(r, m, h, e)

def LTZ(x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+r:
      {==}

def SQ0(Q: Nat) -> {Nat.sub(Q, 0n) == Q : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+r:
      {==}

def SAQ(T: Nat, +Q: Nat) -> {Nat.sub(Nat.add(T, Q), T) == Q : Nat}:
  match T:
    case 0n:
      SQ0(Q)
    case 1n+r:
      SAQ(r, Q)

def GEA(T: Nat, +Q: Nat) -> {Nat.is_lt(Nat.add(T, Q), T) == False{} : Bool}:
  match T:
    case 0n:
      LTZ(Q)
    case 1n+r:
      GEA(r, Q)

# min(L, R) = 0 with L > 0: R = 0
def MZ(L: Nat, R: Nat, +hL: {Nat.is_eq(L, 0n) == False{} : Bool}, +e: {Nat.min(L, R) == 0n : Nat}) -> {R == 0n : Nat}:
  match L, R:
    case 0n, r:
      Arr.C1.Bool.clash.tf({r == 0n : Nat}, hL)
    case 1n+a, 0n:
      {==}
    case 1n+a, 1n+b:
      Arr.C1.Bool.clash.ft({1n+b == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.min(a, b), 0n, e))

# the window's end reached: no bytes to take with data left means t = n
def TEQc(c: Bool, +left: U64.U64, +t: U32, +n: U32, +ec: {U32.is_lt(t, n) == c : Bool}, +hl: {U64.is_zero(left) == False{} : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.pick(c, (n - t : U32), 0)), 0) == True{} : Bool}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}) -> {U32.to_nat(t) == U32.to_nat(n) : Nat}:
  match c:
    case True{}:
      +lt = P2.UNT(t, n, True{}, ec)
      +m = (n - t : U32)
      +e0 = Nt.ueq(U64.clamp(left, m), 0, hn)
      +e1 = Equal.trans(Nat, Nat.min(U64.to_nat(left), U32.to_nat(m)), U32.to_nat(U64.clamp(left, m)), 0n, Equal.sym(Nat, U32.to_nat(U64.clamp(left, m)), Nat.min(U64.to_nat(left), U32.to_nat(m)), Mg.CLAMP(left, m)),
        Equal.trans(Nat, U32.to_nat(U64.clamp(left, m)), U32.to_nat(0), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), U64.clamp(left, m), 0, e0), Arr.BP.U.zero()))
      +hL = Equal.trans(Bool, Nat.is_eq(U64.to_nat(left), 0n), U64.is_zero(left), False{}, Equal.sym(Bool, U64.is_zero(left), Nat.is_eq(U64.to_nat(left), 0n), UL.is_zero(left)), hl)
      +e2 = MZ(U64.to_nat(left), U32.to_nat(m), hL, e1)
      +s = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(m), 0n, Equal.sym(Nat, U32.to_nat(m), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Arr.BP.U.sub(n, t, Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), lt))), e2)
      Empty.absurd({U32.to_nat(t) == U32.to_nat(n) : Nat}, SUBZ(U32.to_nat(n), U32.to_nat(t), lt, s))
    case False{}:
      ANTI(U32.to_nat(t), U32.to_nat(n), P2.UNT(t, n, False{}, ec), h2n)

def TEQ(+left: U64.U64, +t: U32, +n: U32, +hl: {U64.is_zero(left) == False{} : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == True{} : Bool}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}) -> {U32.to_nat(t) == U32.to_nat(n) : Nat}:
  TEQc(U32.is_lt(t, n), left, t, n, {==}, hl, hn, h2n)

# n past 32 KiB: 1 + something
def NPOS(+n: U32, +h32: {U32.is_lt(32768, n) == True{} : Bool}) -> Sigma<&1, &1, Nat, T1 => {U32.to_nat(n) == 1n+T1 : Nat}>:
  NZ(U32.to_nat(32768), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat(n)), U32.is_lt(32768, n), True{}, Equal.sym(Bool, U32.is_lt(32768, n), Nat.is_lt(U32.to_nat(32768), U32.to_nat(n)), Arr.AR.u32.lt(32768, n)), h32))

# a data want at the window's end: phase 3
def DPH3(+left: U64.U64, +t: U32, +n: U32, +hl: {U64.is_zero(left) == False{} : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == True{} : Bool}) -> {P1.dph(left, t, n) == 3n : Nat}:
  +c = U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0)
  Equal.trans(Nat, P1.dph2(U64.is_zero(left), c), P1.dph2(False{}, c), 3n,
    Equal.cong(Bool, Nat, z => P1.dph2(z, c), U64.is_zero(left), False{}, hl),
    Equal.cong(Bool, Nat, z => P1.dph2(False{}, z), c, True{}, hn))

# The data refilled
# -----------------

# a 4q moved along Q == Q2, with the fact after it
def QT(+Q: Nat, +Q2: Nat, -G: Type, r: Sigma<&1, &1, Nat, q => {P1.q4(q) == Q : Nat}>, +e: {Q == Q2 : Nat}, g: G) -> Sigma<&1, &1, Nat, q => Sigma<&1, &1, {P1.q4(q) == Q2 : Nat}, h => G>>:
  match r:
    case (+q2, +e2):
      (q2, (Equal.trans(Nat, P1.q4(q2), Q, Q2, e2, e), g))

# a data want at t = 1 + T1 (= 4 qn, inside Y) refilled: the next window
# holds the data's rest at 0, the budget one look lower
def RFD(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U64.U64, +B: U64.U64, +n: U32, +t: U32, +T1: Nat, +p: Nat, +o: U64.U64, +v: Bool, +tr: Arr.D.BT, +name: String, +left: U64.U64, +pad: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +qw: Nat, +qn: Nat, +q: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Tar.wcap()) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R))) : List<&2, U32>},
    +hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool},
    +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +hqn: {P1.q4(qn) == 1n+T1 : Nat}, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, 3n), 1n+P1.bud(p, o)) == True{} : Bool})
    -> P3.PAD(Tar.refill(p, o, Tar.WData{name, left, t, pad}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), P1.bud(p, o), files, X, W):
  -L = List<&2, U32>
  +ss = U64.clamp(U64.sub(S, B), t)
  +b2 = U64.add_u32(B, ss)
  +k = U64.clamp(U64.sub(S, b2), Tar.wcap())
  +D = Pk.lenn(Dr)
  +Pd = U32.to_nat(pad)
  +Q = Nat.add(D, Pd)
  +e0 = P3.T0(X, S, B, t, 1n+T1, hS, hB, ht, hT)
  +h1b = Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(b2)), U32.to_nat((t - ss : U32))), List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)), BL.app(Dr, BL.app(BL.zeros(Pd), T.xarchive(R))), P3.T0D(X, S, B, t, 1n+T1, hS, hB, ht, hT), h1)
  +h2n = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat((t - ss : U32))), Nat.is_lt(U32.to_nat(k), 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(k), z), U32.to_nat((t - ss : U32)), 0n, e0), LTZ(U32.to_nat(k)))
  +et = Equal.trans(Nat, U32.to_nat(t), 1n+T1, P1.q4(qn), ht, Equal.sym(Nat, P1.q4(qn), 1n+T1, hqn))
  +hqq = Equal.trans(Nat, P1.q4(q), Nat.add(Nat.add(U32.to_nat(t), D), Pd), Nat.add(P1.q4(qn), Q), hq,
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(t), D), Pd), Nat.add(U32.to_nat(t), Q), Nat.add(P1.q4(qn), Q), P2.AA(U32.to_nat(t), D, Pd), Equal.cong(Nat, Nat, z => Nat.add(z, Q), U32.to_nat(t), P1.q4(qn), et)))
  +c2 = P1.dph(left, (t - ss : U32), k)
  +hF2 = P3.RFF(X, S, B, t, T1, H, P1.bud(p, o), 3n, c2, hS, hB, ht, hT, Arr.BP.lt.trans(c2, 5n, 7n, P2.DPH4(left, (t - ss : U32), k), {==}), hF)
  +e3 = Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat((t - ss : U32)), D), Pd), Nat.add(Nat.add(0n, D), Pd), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, D), Pd), U32.to_nat((t - ss : U32)), 0n, e0))
  (Tar.refill(p, o, Tar.WData{name, left, t, pad}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), ({==},
    ({==}, ({==}, (P3.RFW(X, S, B, t, 1n+T1, tr, qw, hqw, hp, hS, hB, hX, ht, hT),
      (Dp, (Dr, (R, (F0, (h0, (h1b, (hP, (h2, (h2n, (h3, (h4, (H, (hH, QT(Q, Nat.add(Nat.add(U32.to_nat((t - ss : U32)), D), Pd), {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(b2))), H, c2), P1.bud(p, o)) == True{} : Bool}, P1.QSUB(qn, q, Q, hqq), e3, hF2)))))))))))))))))))
