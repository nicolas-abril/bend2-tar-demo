# The plain round trip: a file window refilled (px1's invariant). The
# refill drops ss bytes (to_nat ss = T, the want's offset): the new
# window is X from B + T (px2's PFU), the want moves to 0.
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
import ./mgw.bend as Mg
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2

# B + ss, below S
def ADDX(+B: U32, +ss: U32, +S: U32, +h: {Nat.is_lt(Nat.add(U32.to_nat(B), U32.to_nat(ss)), U32.to_nat(S)) == True{} : Bool}) -> {U32.to_nat((B + ss : U32)) == Nat.add(U32.to_nat(B), U32.to_nat(ss)) : Nat}:
  Arr.BP.U.add(B, ss, Arr.BP.lt.trans(Nat.add(U32.to_nat(B), U32.to_nat(ss)), U32.to_nat(S), Arr.C4.Nat.up(32n, 1n), h, Nt.u.val(S)))

# a dropped want: t - ss is 0
def SUB0(+t: U32, +ss: U32, +T: Nat, +ht: {U32.to_nat(t) == T : Nat}, +hss: {U32.to_nat(ss) == T : Nat}) -> {U32.to_nat((t - ss : U32)) == 0n : Nat}:
  +e = Equal.trans(Nat, U32.to_nat(t), T, U32.to_nat(ss), ht, Equal.sym(Nat, U32.to_nat(ss), T, hss))
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat(ss)), Nat.is_lt(U32.to_nat(ss), U32.to_nat(ss)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(ss)), U32.to_nat(t), U32.to_nat(ss), e), Fi.lerefl(U32.to_nat(ss)))
  Equal.trans(Nat, U32.to_nat((t - ss : U32)), Nat.sub(U32.to_nat(t), U32.to_nat(ss)), 0n, Arr.BP.U.sub(t, ss, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat(t), U32.to_nat(ss)), Nat.sub(U32.to_nat(ss), U32.to_nat(ss)), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(ss)), U32.to_nat(t), U32.to_nat(ss), e), Fi.subn(U32.to_nat(ss))))

# The shift: B + T, T < |Y|
# -------------------------

# B + T < |X|
def BTX(+X: List<&2, U32>, +B: Nat, +T: Nat, +hB: {Nat.is_lt(Pk.lenn(X), B) == False{} : Bool}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, B))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(B, T), Pk.lenn(X)) == True{} : Bool}:
  +D = Pk.lenn(List.drop(&2, U32, X, B))
  Equal.trans(Bool, Nat.is_lt(Nat.add(B, T), Pk.lenn(X)), Nat.is_lt(Nat.add(B, T), Nat.add(B, D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, T), z), Pk.lenn(X), Nat.add(B, D), P2.LDT(X, B, hB)), Nt.lt.addl(B, T, D, hT))

# the new base: to_nat (B + ss) = B + T, at most |X|, and X from it is Y from T
def b2.n(+X: List<&2, U32>, +S: U32, +B: U32, +ss: U32, +T: Nat, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hss: {U32.to_nat(ss) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool}) -> {U32.to_nat((B + ss : U32)) == Nat.add(U32.to_nat(B), T) : Nat}:
  +lt = BTX(X, U32.to_nat(B), T, hB, hT)
  +lt2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(B), U32.to_nat(ss)), U32.to_nat(S)), Nat.is_lt(Nat.add(U32.to_nat(B), T), Pk.lenn(X)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(B), U32.to_nat(ss)), U32.to_nat(S)), Nat.is_lt(Nat.add(U32.to_nat(B), T), U32.to_nat(S)), Nat.is_lt(Nat.add(U32.to_nat(B), T), Pk.lenn(X)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(B), z), U32.to_nat(S)), U32.to_nat(ss), T, hss),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(B), T), z), U32.to_nat(S), Pk.lenn(X), hS2)), lt)
  Equal.trans(Nat, U32.to_nat((B + ss : U32)), Nat.add(U32.to_nat(B), U32.to_nat(ss)), Nat.add(U32.to_nat(B), T), ADDX(B, ss, S, lt2), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(B), z), U32.to_nat(ss), T, hss))

def b2.b(+X: List<&2, U32>, +S: U32, +B: U32, +ss: U32, +T: Nat, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hss: {U32.to_nat(ss) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(X), U32.to_nat((B + ss : U32))) == False{} : Bool}:
  +e = b2.n(X, S, B, ss, T, hS2, hB, hss, hT)
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(X), U32.to_nat((B + ss : U32))), Nat.is_lt(Pk.lenn(X), Nat.add(U32.to_nat(B), T)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(X), z), U32.to_nat((B + ss : U32)), Nat.add(U32.to_nat(B), T), e), Arr.V.Lt.asym(Nat.add(U32.to_nat(B), T), Pk.lenn(X), BTX(X, U32.to_nat(B), T, hB, hT)))

def b2.y(+X: List<&2, U32>, +S: U32, +B: U32, +ss: U32, +T: Nat, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hss: {U32.to_nat(ss) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))) == True{} : Bool}) -> {List.drop(&2, U32, X, U32.to_nat((B + ss : U32))) == List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), T) : List<&2, U32>}:
  +e = b2.n(X, S, B, ss, T, hS2, hB, hss, hT)
  Equal.trans(List<&2, U32>, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), List.drop(&2, U32, X, Nat.add(U32.to_nat(B), T)), List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), T),
    Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, X, z), U32.to_nat((B + ss : U32)), Nat.add(U32.to_nat(B), T), e),
    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), T), List.drop(&2, U32, X, Nat.add(U32.to_nat(B), T)), F1.dd(X, U32.to_nat(B), T)))

# the new window's bytes: |Y| = T + |Y from T|
def b2.l(+X: List<&2, U32>, +B: Nat, +T: Nat, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, B))) == True{} : Bool}) -> {Pk.lenn(List.drop(&2, U32, X, B)) == Nat.add(T, Pk.lenn(List.drop(&2, U32, List.drop(&2, U32, X, B), T))) : Nat}:
  P2.LDT(List.drop(&2, U32, X, B), T, Arr.V.Lt.asym(T, Pk.lenn(List.drop(&2, U32, X, B)), hT))

# The head refilled
# -----------------

# a head want from facts on R, R handed as R2 (R2 == R)
def MKH(+t: U32, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +n: U32, +F: Nat, +W: List<&2, Tar.Wf>, R2: List<&1, T.Member>, -R: List<&1, T.Member>, +e: {R2 == R : List<&1, T.Member>},
    +hd: {List.drop(&2, U32, Y, U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(Y), H, 1n), F) == True{} : Bool}) -> P1.pwant(Tar.WHead{t}, files, Y, n, F, W):
  -M = List<&1, T.Member>
  (R2, (Equal.trans(List<&2, U32>, List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), T.xarchive(R2), hd, Equal.cong(M, List<&2, U32>, z => T.xarchive(z), R, R2, Equal.sym(M, R2, R, e))),
    (Equal.trans(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R2)), W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)), W, Equal.cong(M, List<&2, Tar.Wf>, z => W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(z)), R2, R, e), h2),
    (Equal.trans(Bool, P1.mok(R2), P1.mok(R), True{}, Equal.cong(M, Bool, z => P1.mok(z), R2, R, e), h3),
    (H, (Equal.trans(Nat, P1.mn(R2), P1.mn(R), H, Equal.cong(M, Nat, z => P1.mn(z), R2, R, e), hH), (q, (hq, hF))))))))

# a head refilled at T = 1 + T1 (T < |Y|): the next window holds it at 0
def RFH.d(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, -R: List<&1, T.Member>, +Wc: U32, +qw: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool})
    -> {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), U32.to_nat((t - ss : U32))) == T.xarchive(R) : List<&2, U32>}:
  -L = List<&2, U32>
    +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Y2 = List.drop(&2, U32, Y, 1n+T1)
  +hd2 = Equal.trans(L, List.drop(&2, U32, Y, 1n+T1), List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), 1n+T1, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), 1n+T1, ht)), hd)
  +hT = P2.XLT(Y, 1n+T1, R, hd2, hx)
  +ey = b2.y(X, S, B, ss, 1n+T1, hS2, hB, hss, hT)
  +e0 = SUB0(t, ss, 1n+T1, ht, hss)
  +hdn = Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), U32.to_nat((t - ss : U32))), List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), 0n), T.xarchive(R),
    Equal.cong(Nat, L, z => List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), z), U32.to_nat((t - ss : U32)), 0n, e0),
    Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), 0n), List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), T.xarchive(R), F1.drop0(List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))),
      Equal.trans(L, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), Y2, T.xarchive(R), ey, hd2)))
  hdn

def RFH.q(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, -R: List<&1, T.Member>, +Wc: U32, +qw: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool})
    -> {0n == U32.to_nat((t - ss : U32)) : Nat}:
  +e0 = SUB0(t, ss, 1n+T1, ht, hss)
  +hq0 = Equal.sym(Nat, U32.to_nat((t - ss : U32)), 0n, e0)
  hq0

def RFH.f(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, -R: List<&1, T.Member>, +Wc: U32, +qw: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool})
    -> {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))), H, 1n), p) == True{} : Bool}:
  -L = List<&2, U32>
    +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Y2 = List.drop(&2, U32, Y, 1n+T1)
  +hd2 = Equal.trans(L, List.drop(&2, U32, Y, 1n+T1), List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), 1n+T1, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), 1n+T1, ht)), hd)
  +hT = P2.XLT(Y, 1n+T1, R, hd2, hx)
  +ey = b2.y(X, S, B, ss, 1n+T1, hS2, hB, hss, hT)
  +eL = b2.l(X, U32.to_nat(B), 1n+T1, hT)
  +hF2 = Equal.trans(Bool, Nat.is_lt(P1.ph(Nat.add(1n+T1, Pk.lenn(Y2)), H, 1n), 1n+p), Nat.is_lt(P1.ph(Pk.lenn(Y), H, 1n), 1n+p), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.ph(z, H, 1n), 1n+p), Nat.add(1n+T1, Pk.lenn(Y2)), Pk.lenn(Y), Equal.sym(Nat, Pk.lenn(Y), Nat.add(1n+T1, Pk.lenn(Y2)), eL)), hF)
  +hF3 = P2.PHR(T1, Pk.lenn(Y2), H, 1n, 1n, p, {==}, hF2)
  +hF4 = Equal.trans(Bool, Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat((B + ss : U32)))), H, 1n), p), Nat.is_lt(P1.ph(Pk.lenn(Y2), H, 1n), p), True{}, Equal.cong(L, Bool, z => Nat.is_lt(P1.ph(Pk.lenn(z), H, 1n), p), List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), Y2, ey), hF3)
  hF4

def RFH.b(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, -R: List<&1, T.Member>, +Wc: U32, +qw: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(X), U32.to_nat((B + ss : U32))) == False{} : Bool}:
  -L = List<&2, U32>
    +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +hd2 = Equal.trans(L, List.drop(&2, U32, Y, 1n+T1), List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), 1n+T1, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), 1n+T1, ht)), hd)
  +hT = P2.XLT(Y, 1n+T1, R, hd2, hx)
  +hb2 = b2.b(X, S, B, ss, 1n+T1, hS2, hB, hss, hT)
  hb2

def RFH(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U32, +B: U32, +t: U32, +ss: U32, +T1: Nat, +p: Nat, +v: Bool, +tr: Arr.D.BT, -R: List<&1, T.Member>, xr: P2.XR(R), +Wc: U32, +qw: Nat, +H: Nat, +hH: {P1.mn(R) == H : Nat},
    +hqw: {P1.q4(qw) == U32.to_nat(Wc) : Nat}, +hW: {Nat.is_lt(U32.to_nat(Wc), Lk.Bd(18n)) == True{} : Bool}, +h32: {U32.is_lt(32768, Wc) == True{} : Bool}, +hWc: {Wc == Tar.wcap() : U32}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat}, +hss: {U32.to_nat(ss) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool})
    -> P1.pgi(Tar.Go{Tar.QFill{"in", (B + ss : U32), Arr.AR.toArr(tr), 0, Tar.umin(Wc, (S - (B + ss : U32) : U32))}, Tar.SOArr{Tar.WHead{(t - ss : U32)}, Tar.CFile{Tar.umin(Wc, (S - (B + ss : U32) : U32)), (B + ss : U32), S, "in"}, p, True{}, v}}, files, X, W):
  match xr:
    case (R2, c):
      match c:
        case (+e, +hx):
          ({==}, ({==}, (P2.PFU(X, S, (B + ss : U32), Wc, qw, hqw, hW, h32, hWc, tr, hp, hS1, hS2, RFH.b(X, W, files, S, B, t, ss, T1, p, v, tr, R, Wc, qw, H, hH, hqw, hp, hS1, hS2, hB, hX, ht, hss, hd, h2, h3, hF, hx), hX), MKH((t - ss : U32), files, List.drop(&2, U32, X, U32.to_nat((B + ss : U32))), Tar.umin(Wc, (S - (B + ss : U32) : U32)), p, W, R2, R, e, RFH.d(X, W, files, S, B, t, ss, T1, p, v, tr, R, Wc, qw, H, hH, hqw, hp, hS1, hS2, hB, hX, ht, hss, hd, h2, h3, hF, hx), h2, h3, H, hH, 0n, RFH.q(X, W, files, S, B, t, ss, T1, p, v, tr, R, Wc, qw, H, hH, hqw, hp, hS1, hS2, hB, hX, ht, hss, hd, h2, h3, hF, hx), RFH.f(X, W, files, S, B, t, ss, T1, p, v, tr, R, Wc, qw, H, hH, hqw, hp, hS1, hS2, hB, hX, ht, hss, hd, h2, h3, hF, hx)))))
