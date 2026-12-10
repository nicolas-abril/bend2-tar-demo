# The plain round trip: a member's data at the window's end, refilled
# (px1's invariant): the data want at t = n (the window's end, past 32
# KiB) moves to 0 in the window from B + t, its next header to next - t.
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
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px3.bend as P3
import ./px4.bend as P4

# Numbers
# -------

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

# the window's end reached: take 0 with data left means t = n
def TEQd(d: Bool, +left: U32, +t: U32, +n: U32, +hl: {U32.is_eq(left, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.pick(d, left, (n - t : U32)), 0) == True{} : Bool}, +lt: {Nat.is_lt(U32.to_nat(t), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat(t) == U32.to_nat(n) : Nat}:
  match d:
    case True{}:
      Arr.C1.Bool.clash.tf({U32.to_nat(t) == U32.to_nat(n) : Nat}, Equal.trans(Bool, True{}, U32.is_eq(left, 0), False{}, Equal.sym(Bool, U32.is_eq(left, 0), True{}, hn), hl))
    case False{}:
      +e = Nt.ueq((n - t : U32), 0, hn)
      +s = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat((n - t : U32)), 0n, Equal.sym(Nat, U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Arr.BP.U.sub(n, t, Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), lt))),
        Equal.trans(Nat, U32.to_nat((n - t : U32)), U32.to_nat(0), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), (n - t : U32), 0, e), Arr.BP.U.zero()))
      Empty.absurd({U32.to_nat(t) == U32.to_nat(n) : Nat}, SUBZ(U32.to_nat(n), U32.to_nat(t), lt, s))

def TEQc(c: Bool, +left: U32, +t: U32, +n: U32, +ec: {U32.is_lt(t, n) == c : Bool}, +hl: {U32.is_eq(left, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.umin(left, Tar.pick(c, (n - t : U32), 0)), 0) == True{} : Bool}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}) -> {U32.to_nat(t) == U32.to_nat(n) : Nat}:
  match c:
    case True{}:
      TEQd(U32.is_lt(left, (n - t : U32)), left, t, n, hl, hn, P2.UNT(t, n, True{}, ec))
    case False{}:
      ANTI(U32.to_nat(t), U32.to_nat(n), P2.UNT(t, n, False{}, ec), h2n)

def TEQ(+left: U32, +t: U32, +n: U32, +hl: {U32.is_eq(left, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == True{} : Bool}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}) -> {U32.to_nat(t) == U32.to_nat(n) : Nat}:
  TEQc(U32.is_lt(t, n), left, t, n, {==}, hl, hn, h2n)

# n past 32 KiB: 1 + something
def NPOS(+n: U32, +h32: {U32.is_lt(32768, n) == True{} : Bool}) -> Sigma<&1, &1, Nat, T1 => {U32.to_nat(n) == 1n+T1 : Nat}>:
  P4.NZ(U32.to_nat(32768), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat(n)), U32.is_lt(32768, n), True{}, Equal.sym(Bool, U32.is_lt(32768, n), Nat.is_lt(U32.to_nat(32768), U32.to_nat(n)), Arr.AR.u32.lt(32768, n)), h32))

# The data refilled
# -----------------

def GEA(T: Nat, +Q: Nat) -> {Nat.is_lt(Nat.add(T, Q), T) == False{} : Bool}:
  match T:
    case 0n:
      LTZ(Q)
    case 1n+r:
      GEA(r, Q)

# a data want at the window's end: phase 3
def DPH3(+left: U32, +t: U32, +n: U32, +hl: {U32.is_eq(left, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == True{} : Bool}) -> {P1.dph(left, t, n) == 3n : Nat}:
  Equal.trans(Nat, P1.dph2(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), P1.dph2(False{}, U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), 3n,
    Equal.cong(Bool, Nat, z => P1.dph2(z, U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), U32.is_eq(left, 0), False{}, hl),
    Equal.cong(Bool, Nat, z => P1.dph2(False{}, z), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0), True{}, hn))

# the window moved by ss (= t, 1 + T1 of Y): Y from t is X from B + ss
def SHD(+X: List<&2, U32>, +S: U32, +B: U32, +ss: U32, +t: U32, +T1: Nat, -Z: List<&2, U32>, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool}, +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == Z : List<&2, U32>})
    -> {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), U32.to_nat((t - ss : U32))) == Z : List<&2, U32>}:
  -L = List<&2, U32>
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +X2 = List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))
  +hd2 = Equal.trans(L, List.drop(&2, U32, Y, 1n+T1), List.drop(&2, U32, Y, U32.to_nat(t)), Z, Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), 1n+T1, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), 1n+T1, ht)), hd)
  +ey = P3.b2.y(X, S, B, ss, 1n+T1, hS2, hB, hss, hT)
  +e0 = P3.SUB0(t, ss, 1n+T1, ht, hss)
  Equal.trans(L, List.drop(&2, U32, X2, U32.to_nat((t - ss : U32))), List.drop(&2, U32, X2, 0n), Z, Equal.cong(Nat, L, z => List.drop(&2, U32, X2, z), U32.to_nat((t - ss : U32)), 0n, e0),
    Equal.trans(L, List.drop(&2, U32, X2, 0n), X2, Z, F1.drop0(X2), Equal.trans(L, X2, List.drop(&2, U32, Y, 1n+T1), Z, ey, hd2)))

# next - ss: the data left and its padding
def RFD.Q(+t: U32, +ss: U32, +next: U32, +T1: Nat, +D: Nat, +P: Nat, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), D), P) : Nat}) -> {U32.to_nat((next - ss : U32)) == Nat.add(D, P) : Nat}:
  +Tt = U32.to_nat(t)
  +Q = Nat.add(D, P)
  +N = U32.to_nat(next)
  +eN = Equal.trans(Nat, N, Nat.add(Nat.add(Tt, D), P), Nat.add(Tt, Q), h5, P2.AA(Tt, D, P))
  +ess = Equal.trans(Nat, U32.to_nat(ss), 1n+T1, Tt, hss, Equal.sym(Nat, Tt, 1n+T1, ht))
  +hns = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(ss)), Nat.is_lt(Nat.add(Tt, Q), Tt), False{},
    Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(ss)), Nat.is_lt(N, Tt), Nat.is_lt(Nat.add(Tt, Q), Tt), Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(ss), Tt, ess), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Tt), N, Nat.add(Tt, Q), eN)), GEA(Tt, Q))
  Equal.trans(Nat, U32.to_nat((next - ss : U32)), Nat.sub(N, U32.to_nat(ss)), Q, Arr.BP.U.sub(next, ss, hns),
    Equal.trans(Nat, Nat.sub(N, U32.to_nat(ss)), Nat.sub(N, Tt), Q, Equal.cong(Nat, Nat, z => Nat.sub(N, z), U32.to_nat(ss), Tt, ess),
      Equal.trans(Nat, Nat.sub(N, Tt), Nat.sub(Nat.add(Tt, Q), Tt), Q, Equal.cong(Nat, Nat, z => Nat.sub(z, Tt), N, Nat.add(Tt, Q), eN), SAQ(Tt, Q))))

def RFD.nx(+t: U32, +ss: U32, +next: U32, +T1: Nat, +D: Nat, +P: Nat, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), D), P) : Nat}) -> {U32.to_nat((next - ss : U32)) == Nat.add(Nat.add(U32.to_nat((t - ss : U32)), D), P) : Nat}:
  Equal.trans(Nat, U32.to_nat((next - ss : U32)), Nat.add(D, P), Nat.add(Nat.add(U32.to_nat((t - ss : U32)), D), P), RFD.Q(t, ss, next, T1, D, P, ht, hss, h5),
    Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat((t - ss : U32)), D), P), Nat.add(Nat.add(0n, D), P), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, D), P), U32.to_nat((t - ss : U32)), 0n, P3.SUB0(t, ss, 1n+T1, ht, hss))))

def RFD.qs(+Q: Nat, +next: U32, +ss: U32, r: Sigma<&1, &1, Nat, q => {P1.q4(q) == Q : Nat}>, +e: {U32.to_nat((next - ss : U32)) == Q : Nat}) -> Sigma<&1, &1, Nat, q2 => {P1.q4(q2) == U32.to_nat((next - ss : U32)) : Nat}>:
  match r:
    case (q2, +e2):
      (q2, Equal.trans(Nat, P1.q4(q2), Q, U32.to_nat((next - ss : U32)), e2, Equal.sym(Nat, U32.to_nat((next - ss : U32)), Q, e)))

def RFD.q(+t: U32, +ss: U32, +next: U32, +T1: Nat, +D: Nat, +P: Nat, +qn: Nat, +q: Nat, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), D), P) : Nat}, +hqn: {P1.q4(qn) == 1n+T1 : Nat}, +hq: {P1.q4(q) == U32.to_nat(next) : Nat})
    -> Sigma<&1, &1, Nat, q2 => {P1.q4(q2) == U32.to_nat((next - ss : U32)) : Nat}>:
  +Q = Nat.add(D, P)
  +et = Equal.trans(Nat, U32.to_nat(t), 1n+T1, P1.q4(qn), ht, Equal.sym(Nat, P1.q4(qn), 1n+T1, hqn))
  +h = Equal.trans(Nat, P1.q4(q), U32.to_nat(next), Nat.add(P1.q4(qn), Q), hq,
    Equal.trans(Nat, U32.to_nat(next), Nat.add(U32.to_nat(t), Q), Nat.add(P1.q4(qn), Q), Equal.trans(Nat, U32.to_nat(next), Nat.add(Nat.add(U32.to_nat(t), D), P), Nat.add(U32.to_nat(t), Q), h5, P2.AA(U32.to_nat(t), D, P)), Equal.cong(Nat, Nat, z => Nat.add(z, Q), U32.to_nat(t), P1.q4(qn), et)))
  RFD.qs(Q, next, ss, P1.QSUB(qn, q, Q, h), RFD.Q(t, ss, next, T1, D, P, ht, hss, h5))

# the potential: T1 + 1 bytes fewer, the phase below 7
def RFD.f(+X: List<&2, U32>, +S: U32, +B: U32, +ss: U32, +T1: Nat, +H: Nat, +p: Nat, +c2: Nat, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool}, +hc: {Nat.is_lt(c2, 5n) == True{} : Bool}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 3n), 1n+p) == True{} : Bool})
    -> {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))), H, c2), p) == True{} : Bool}:
  -L = List<&2, U32>
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Y2 = List.drop(&2, U32, Y, 1n+T1)
  +eL = P3.b2.l(X, U32.to_nat(B), 1n+T1, hT)
  +hF2 = Equal.trans(Bool, Nat.is_lt(P1.ph(Nat.add(1n+T1, Pk.lenn(Y2)), H, 3n), 1n+p), Nat.is_lt(P1.ph(Pk.lenn(Y), H, 3n), 1n+p), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.ph(z, H, 3n), 1n+p), Nat.add(1n+T1, Pk.lenn(Y2)), Pk.lenn(Y), Equal.sym(Nat, Pk.lenn(Y), Nat.add(1n+T1, Pk.lenn(Y2)), eL)), hF)
  +hF3 = P2.PHR(T1, Pk.lenn(Y2), H, 3n, c2, p, Arr.BP.lt.trans(c2, 5n, 7n, hc, {==}), hF2)
  +ey = P3.b2.y(X, S, B, ss, 1n+T1, hS2, hB, hss, hT)
  Equal.trans(Bool, Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))), H, c2), p), Nat.is_lt(P1.ph(Pk.lenn(Y2), H, c2), p), True{}, Equal.cong(L, Bool, z => Nat.is_lt(P1.ph(Pk.lenn(z), H, c2), p), List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), Y2, ey), hF3)

# a data want at the window's end (t = 1 + T1 of Y), refilled
def RFD.k(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, +name: String, +left: U32, +next: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +Wc: U32, +qw: Nat, +qn: Nat, +q: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hW: {Nat.is_lt(U32.to_nat(Wc), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, Wc) == True{} : Bool}, +hWc: {Wc == Tar.wcap() : U32}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +hqn: {P1.q4(qn) == 1n+T1 : Nat}, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 3n), 1n+p) == True{} : Bool}, r: Sigma<&1, &1, Nat, q2 => {P1.q4(q2) == U32.to_nat((next - ss : U32)) : Nat}>)
    -> P1.pgi(Tar.Go{Tar.QFill{"in", (B + ss : U32), Arr.AR.toArr(tr), 0, Tar.umin(Wc, (S - (B + ss : U32) : U32))}, Tar.SOArr{Tar.WData{name, left, (t - ss : U32), (next - ss : U32)}, Tar.CFile{Tar.umin(Wc, (S - (B + ss : U32) : U32)), (B + ss : U32), S, "in"}, p, True{}, v}}, files, X, W):
  match r:
    case (+q2, +e2):
      ({==}, ({==}, (P2.PFU(X, S, (B + ss : U32), Wc, qw, hqw, hW, h32, hWc, tr, hp, hS1, hS2, P3.b2.b(X, S, B, ss, 1n+T1, hS2, hB, hss, hT), hX),
        (Dp, (Dr, (P, (R, (F0, (h0, (SHD(X, S, B, ss, t, T1, BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), hS2, hB, ht, hss, hT, h1), (h2,
        (Equal.trans(Bool, Nat.is_lt(U32.to_nat(Tar.umin(Wc, (S - (B + ss : U32) : U32))), U32.to_nat((t - ss : U32))), Nat.is_lt(U32.to_nat(Tar.umin(Wc, (S - (B + ss : U32) : U32))), 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Tar.umin(Wc, (S - (B + ss : U32) : U32))), z), U32.to_nat((t - ss : U32)), 0n, P3.SUB0(t, ss, 1n+T1, ht, hss)), LTZ(U32.to_nat(Tar.umin(Wc, (S - (B + ss : U32) : U32))))),
        (h3, (h4, (H, (hH, (RFD.nx(t, ss, next, T1, Pk.lenn(Dr), P, ht, hss, h5), (q2, (e2,
        RFD.f(X, S, B, ss, T1, H, p, P1.dph(left, (t - ss : U32), Tar.umin(Wc, (S - (B + ss : U32) : U32))), hS2, hB, hss, hT, P2.DPH4(left, (t - ss : U32), Tar.umin(Wc, (S - (B + ss : U32) : U32))), hF))))))))))))))))))))

def RFD(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, +name: String, +left: U32, +next: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +Wc: U32, +qw: Nat, +qn: Nat, +q: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hW: {Nat.is_lt(U32.to_nat(Wc), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, Wc) == True{} : Bool}, +hWc: {Wc == Tar.wcap() : U32}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +hqn: {P1.q4(qn) == 1n+T1 : Nat}, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 3n), 1n+p) == True{} : Bool})
    -> P1.pgi(Tar.Go{Tar.QFill{"in", (B + ss : U32), Arr.AR.toArr(tr), 0, Tar.umin(Wc, (S - (B + ss : U32) : U32))}, Tar.SOArr{Tar.WData{name, left, (t - ss : U32), (next - ss : U32)}, Tar.CFile{Tar.umin(Wc, (S - (B + ss : U32) : U32)), (B + ss : U32), S, "in"}, p, True{}, v}}, files, X, W):
  RFD.k(X, W, files, S, B, t, ss, T1, p, v, tr, name, left, next, Dp, Dr, P, R, F0, Wc, qw, qn, q, H, hH, hqw, hW, h32, hWc, hp, hS1, hS2, hB, hX, ht, hss, hT, h0, h1, h2, h3, h4, h5, hqn, hq, hF, RFD.q(t, ss, next, T1, Pk.lenn(Dr), P, qn, q, ht, hss, h5, hqn, hq))
