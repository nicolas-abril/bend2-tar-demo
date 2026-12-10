# The plain round trip: a file window refilled (px1's invariant, core's
# refill on CFile{n, B, S, p}): it drops ss = min(S - B, s) bytes, s the
# want's offset (to_nat s = T < |Y|, so ss is s); the new window is X from
# b2 = B + ss (px2's PFU), the want moves to t - ss. RFH: a head refilled.
# pay/PAD: what the walk does next, as the invariant asks it.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./fs1.bend as F1
import ./fi.bend as Fi
import ./mgw.bend as Mg
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2

# what the walk does next, its budget F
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

# a dropped want: t - ss is 0
def SUB0(+t: U32, +ss: U32, +T: Nat, +ht: {U32.to_nat(t) == T : Nat}, +hss: {U32.to_nat(ss) == T : Nat}) -> {U32.to_nat((t - ss : U32)) == 0n : Nat}:
  +e = Equal.trans(Nat, U32.to_nat(t), T, U32.to_nat(ss), ht, Equal.sym(Nat, U32.to_nat(ss), T, hss))
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat(ss)), Nat.is_lt(U32.to_nat(ss), U32.to_nat(ss)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(ss)), U32.to_nat(t), U32.to_nat(ss), e), Fi.lerefl(U32.to_nat(ss)))
  Equal.trans(Nat, U32.to_nat((t - ss : U32)), Nat.sub(U32.to_nat(t), U32.to_nat(ss)), 0n, Arr.BP.U.sub(t, ss, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat(t), U32.to_nat(ss)), Nat.sub(U32.to_nat(ss), U32.to_nat(ss)), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(ss)), U32.to_nat(t), U32.to_nat(ss), e), Fi.subn(U32.to_nat(ss))))

# The shift: ss and b2
# --------------------

# B + T < |X|
def BTX(+X: List<&2, U32>, +B: Nat, +T: Nat, +hB: {Nat.is_lt(Pk.lenn(X), B) == False{} : Bool}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, B))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(B, T), Pk.lenn(X)) == True{} : Bool}:
  +D = Pk.lenn(List.drop(&2, U32, X, B))
  Equal.trans(Bool, Nat.is_lt(Nat.add(B, T), Pk.lenn(X)), Nat.is_lt(Nat.add(B, T), Nat.add(B, D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, T), z), Pk.lenn(X), Nat.add(B, D), P2.LDT(X, B, hB)), Nt.lt.addl(B, T, D, hT))

# ss = min(S - B, s) is s
def SSN(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hs: {U32.to_nat(s) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {U32.to_nat(U64.clamp(U64.sub(S, B), s)) == T : Nat}:
  +D = Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))
  +Z = U64.sub(S, B)
  +eD = P2.SUBD(X, S, B, hS, hB)
  Equal.trans(Nat, U32.to_nat(U64.clamp(Z, s)), Nat.min(U64.to_nat(Z), U32.to_nat(s)), T, Mg.CLAMP(Z, s),
    Equal.trans(Nat, Nat.min(U64.to_nat(Z), U32.to_nat(s)), Nat.min(D, T), T,
      Equal.trans(Nat, Nat.min(U64.to_nat(Z), U32.to_nat(s)), Nat.min(D, U32.to_nat(s)), Nat.min(D, T), Equal.cong(Nat, Nat, z => Nat.min(z, U32.to_nat(s)), U64.to_nat(Z), D, eD), Equal.cong(Nat, Nat, z => Nat.min(D, z), U32.to_nat(s), T, hs)),
      P2.MINR(D, T, hT)))

# b2 = B + ss: to_nat b2 = B + T (below |X| < 2^64)
def B2N(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hs: {U32.to_nat(s) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), s))) == Nat.add(U64.to_nat(B), T) : Nat}:
  +ss = U64.clamp(U64.sub(S, B), s)
  +Bn = U64.to_nat(B)
  +ess = SSN(X, S, B, s, T, hS, hB, hs, hT)
  +lt = BTX(X, Bn, T, hB, hT)
  +lt1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Bn, U32.to_nat(ss)), U64.to_nat(S)), Nat.is_lt(Nat.add(Bn, T), Pk.lenn(X)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(Bn, U32.to_nat(ss)), U64.to_nat(S)), Nat.is_lt(Nat.add(Bn, T), U64.to_nat(S)), Nat.is_lt(Nat.add(Bn, T), Pk.lenn(X)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Bn, z), U64.to_nat(S)), U32.to_nat(ss), T, ess),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Bn, T), z), U64.to_nat(S), Pk.lenn(X), hS)), lt)
  +lt2 = Arr.BP.lt.trans(Nat.add(Bn, U32.to_nat(ss)), U64.to_nat(S), U64.up(64n, 1n), lt1, UP.VAL(S))
  Equal.trans(Nat, U64.to_nat(U64.add_u32(B, ss)), Nat.add(Bn, U32.to_nat(ss)), Nat.add(Bn, T), UP.ADDU32FIT(B, ss, lt2), Equal.cong(Nat, Nat, z => Nat.add(Bn, z), U32.to_nat(ss), T, ess))

# b2 is within X
def B2B(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hs: {U32.to_nat(s) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(X), U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), s)))) == False{} : Bool}:
  +b2 = U64.add_u32(B, U64.clamp(U64.sub(S, B), s))
  +e = B2N(X, S, B, s, T, hS, hB, hs, hT)
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(X), U64.to_nat(b2)), Nat.is_lt(Pk.lenn(X), Nat.add(U64.to_nat(B), T)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(X), z), U64.to_nat(b2), Nat.add(U64.to_nat(B), T), e), Arr.V.Lt.asym(Nat.add(U64.to_nat(B), T), Pk.lenn(X), BTX(X, U64.to_nat(B), T, hB, hT)))

# X from b2 is Y from T
def B2Y(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hs: {U32.to_nat(s) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {List.drop(&2, U32, X, U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), s)))) == List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), T) : List<&2, U32>}:
  +b2 = U64.add_u32(B, U64.clamp(U64.sub(S, B), s))
  +e = B2N(X, S, B, s, T, hS, hB, hs, hT)
  Equal.trans(List<&2, U32>, List.drop(&2, U32, X, U64.to_nat(b2)), List.drop(&2, U32, X, Nat.add(U64.to_nat(B), T)), List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), T),
    Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, X, z), U64.to_nat(b2), Nat.add(U64.to_nat(B), T), e),
    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), T), List.drop(&2, U32, X, Nat.add(U64.to_nat(B), T)), F1.dd(X, U64.to_nat(B), T)))

# |Y| = T + |Y from T|
def b2.l(+X: List<&2, U32>, +B: Nat, +T: Nat, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, B))) == True{} : Bool}) -> {Pk.lenn(List.drop(&2, U32, X, B)) == Nat.add(T, Pk.lenn(List.drop(&2, U32, List.drop(&2, U32, X, B), T))) : Nat}:
  P2.LDT(List.drop(&2, U32, X, B), T, Arr.V.Lt.asym(T, Pk.lenn(List.drop(&2, U32, X, B)), hT))

# the window filled from b2
def RFW(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T: Nat, +tr: Arr.D.BT, +qw: Nat, +hqw: {P1.q4(qw) == U32.to_nat(Tar.wcap()) : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hs: {U32.to_nat(s) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> P1.pwin(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, X, U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), s)))), U32.to_nat(U64.clamp(U64.sub(S, U64.add_u32(B, U64.clamp(U64.sub(S, B), s))), Tar.wcap()))), Arr.AR.toArr(tr), 0), U64.clamp(U64.sub(S, U64.add_u32(B, U64.clamp(U64.sub(S, B), s))), Tar.wcap()), U64.add_u32(B, U64.clamp(U64.sub(S, B), s)), S, "in", X):
  P2.PFU(X, S, U64.add_u32(B, U64.clamp(U64.sub(S, B), s)), Tar.wcap(), qw, hqw, Mg.BD18(), {==}, {==}, tr, hp, hS, B2B(X, S, B, s, T, hS, hB, hs, hT), hX)

# the potential: 1 + T1 bytes fewer, the phase c to c2 < 4 + c
def RFF(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +s: U32, +T1: Nat, +H: Nat, +P: Nat, +c: Nat, +c2: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hs: {U32.to_nat(s) == 1n+T1 : Nat},
    +hT: {Nat.is_lt(1n+T1, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool}, +hc: {Nat.is_lt(c2, 4n+c) == True{} : Bool}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, c), 1n+P) == True{} : Bool})
    -> {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), s))))), H, c2), P) == True{} : Bool}:
  -L = List<&2, U32>
  +b2 = U64.add_u32(B, U64.clamp(U64.sub(S, B), s))
  +Y = List.drop(&2, U32, X, U64.to_nat(B))
  +Y2 = List.drop(&2, U32, Y, 1n+T1)
  +eL = b2.l(X, U64.to_nat(B), 1n+T1, hT)
  +hF2 = Equal.trans(Bool, Nat.is_lt(P1.ph(Nat.add(1n+T1, Pk.lenn(Y2)), H, c), 1n+P), Nat.is_lt(P1.ph(Pk.lenn(Y), H, c), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.ph(z, H, c), 1n+P), Nat.add(1n+T1, Pk.lenn(Y2)), Pk.lenn(Y), Equal.sym(Nat, Pk.lenn(Y), Nat.add(1n+T1, Pk.lenn(Y2)), eL)), hF)
  +hF3 = P2.PHR(T1, Pk.lenn(Y2), H, c, c2, P, hc, hF2)
  +ey = B2Y(X, S, B, s, 1n+T1, hS, hB, hs, hT)
  Equal.trans(Bool, Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(b2))), H, c2), P), Nat.is_lt(P1.ph(Pk.lenn(Y2), H, c2), P), True{}, Equal.cong(L, Bool, z => Nat.is_lt(P1.ph(Pk.lenn(z), H, c2), P), List.drop(&2, U32, X, U64.to_nat(b2)), Y2, ey), hF3)

# the want's offset after the shift is 0
def T0(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +t: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +ht: {U32.to_nat(t) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {U32.to_nat((t - U64.clamp(U64.sub(S, B), t) : U32)) == 0n : Nat}:
  SUB0(t, U64.clamp(U64.sub(S, B), t), T, ht, SSN(X, S, B, t, T, hS, hB, ht, hT))

# Y2 from t - ss is Y from t
def T0D(+X: List<&2, U32>, +S: U64.U64, +B: U64.U64, +t: U32, +T: Nat, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +ht: {U32.to_nat(t) == T : Nat}, +hT: {Nat.is_lt(T, Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B)))) == True{} : Bool})
    -> {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(U64.add_u32(B, U64.clamp(U64.sub(S, B), t)))), U32.to_nat((t - U64.clamp(U64.sub(S, B), t) : U32))) == List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) : List<&2, U32>}:
  -L = List<&2, U32>
  +ss = U64.clamp(U64.sub(S, B), t)
  +b2 = U64.add_u32(B, ss)
  +Y = List.drop(&2, U32, X, U64.to_nat(B))
  +X2 = List.drop(&2, U32, X, U64.to_nat(b2))
  Equal.trans(L, List.drop(&2, U32, X2, U32.to_nat((t - ss : U32))), List.drop(&2, U32, X2, 0n), List.drop(&2, U32, Y, U32.to_nat(t)),
    Equal.cong(Nat, L, z => List.drop(&2, U32, X2, z), U32.to_nat((t - ss : U32)), 0n, T0(X, S, B, t, T, hS, hB, ht, hT)),
    Equal.trans(L, List.drop(&2, U32, X2, 0n), X2, List.drop(&2, U32, Y, U32.to_nat(t)), F1.drop0(X2),
      Equal.trans(L, X2, List.drop(&2, U32, Y, T), List.drop(&2, U32, Y, U32.to_nat(t)), B2Y(X, S, B, t, T, hS, hB, ht, hT),
        Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), T, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), T, ht)))))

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

# a head at t = 1 + T1 (inside Y: R's archive is not empty) refilled: the
# next window holds it at 0, the budget one look lower
def RFH(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +S: U64.U64, +B: U64.U64, +n: U32, +t: U32, +T1: Nat, +p: Nat, +o: U64.U64, +v: Bool, +tr: Arr.D.BT, R2: List<&1, T.Member>, -R: List<&1, T.Member>, +e: {R2 == R : List<&1, T.Member>}, +hx: {Nat.is_lt(0n, Pk.lenn(T.xarchive(R))) == True{} : Bool},
    +qw: Nat, +hqw: {P1.q4(qw) == U32.to_nat(Tar.wcap()) : Nat}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat},
    +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +ht: {U32.to_nat(t) == 1n+T1 : Nat},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, 1n), 1n+P1.bud(p, o)) == True{} : Bool})
    -> PAD(Tar.refill(p, o, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), P1.bud(p, o), files, X, W):
  -L = List<&2, U32>
  +ss = U64.clamp(U64.sub(S, B), t)
  +b2 = U64.add_u32(B, ss)
  +k = U64.clamp(U64.sub(S, b2), Tar.wcap())
  +Y = List.drop(&2, U32, X, U64.to_nat(B))
  +hT = P2.XLT(Y, U32.to_nat(t), R, hd, hx)
  +hT1 = Equal.trans(Bool, Nat.is_lt(1n+T1, Pk.lenn(Y)), Nat.is_lt(U32.to_nat(t), Pk.lenn(Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(Y)), 1n+T1, U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), 1n+T1, ht)), hT)
  +hd2 = Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(b2)), U32.to_nat((t - ss : U32))), List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), T0D(X, S, B, t, 1n+T1, hS, hB, ht, hT1), hd)
  +hq0 = Equal.sym(Nat, U32.to_nat((t - ss : U32)), 0n, T0(X, S, B, t, 1n+T1, hS, hB, ht, hT1))
  +hF2 = RFF(X, S, B, t, T1, H, P1.bud(p, o), 1n, 1n, hS, hB, ht, hT1, {==}, hF)
  (Tar.refill(p, o, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), ({==},
    ({==}, ({==}, (RFW(X, S, B, t, 1n+T1, tr, qw, hqw, hp, hS, hB, hX, ht, hT1),
      MKH((t - ss : U32), files, List.drop(&2, U32, X, U64.to_nat(b2)), k, P1.bud(p, o), W, R2, R, e, hd2, h2, h3, H, hH, 0n, hq0, hF2))))))
