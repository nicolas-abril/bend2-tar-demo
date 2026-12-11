# The plain round trip: the archive's end and a member's data done, as
# walk steps (px1's invariant, px3's PAD): the next header is at t + pad
# (no U32 overflow: t <= n <= wcap < 2^24, pad < 512).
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
import ./fs1.bend as F1
import ./rw.bend as RW
import ./cf.bend as CF
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px3.bend as P3

# The end
# -------

def WEND(eof: Bool, -a: Array<U32>, +n: U32, +B: U64.U64, +S: U64.U64, +path: String, +p: Nat, +o: U64.U64, +v: Bool, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>, +hr: {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>})
    -> P3.PAD(Tar.end_go(eof, a, Tar.CFile{n, B, S, path}, p, o, True{}, v), F, files, X, W):
  match eof:
    case True{}:
      (Tar.AcGo{Tar.finish()}, ({==}, ({==}, hr)))
    case False{}:
      (Tar.AcGo{Tar.finish()}, ({==}, ({==}, hr)))

# Numbers
# -------

def ADDZ(x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+r:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(r, 0n), r, ADDZ(r))

def EQ0(x: Nat, +h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+r:
      Arr.C1.Bool.clash.ft({1n+r == 0n : Nat}, h)

def NOTT(c: Bool, +h: {Bool.not(c) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# x <= y < 2^24: x < 2^24 (U32s)
def U24(+x: U32, +y: U32, +hxy: {Nat.is_lt(U32.to_nat(x), 1n+U32.to_nat(y)) == True{} : Bool}, +hy: {U32.is_lt(y, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {U32.is_lt(x, Arr.AR.A.pow(24n)) == True{} : Bool}:
  +Pw = Arr.AR.A.pow(24n)
  Equal.trans(Bool, U32.is_lt(x, Pw), Nat.is_lt(U32.to_nat(x), U32.to_nat(Pw)), True{}, Arr.AR.u32.lt(x, Pw), Nt.le.lt(U32.to_nat(x), U32.to_nat(y), U32.to_nat(Pw), hxy, P2.UNT(y, Pw, True{}, hy)))

# t <= n <= wcap, pad < 512: t + pad does not wrap
def TPAD(+t: U32, +n: U32, +pad: U32, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool})
    -> {U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}:
  +hnw0 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(Tar.wcap()), U32.to_nat(n))), U32.is_le(n, Tar.wcap()), True{}, Equal.sym(Bool, U32.is_le(n, Tar.wcap()), Bool.not(Nat.is_lt(U32.to_nat(Tar.wcap()), U32.to_nat(n))), Arr.BP.U.le(n, Tar.wcap())), hn)
  +hnw = P2.NLT(U32.to_nat(Tar.wcap()), U32.to_nat(n), NOTT(Nat.is_lt(U32.to_nat(Tar.wcap()), U32.to_nat(n)), hnw0))
  +ht = U24(t, n, P2.NLT(U32.to_nat(n), U32.to_nat(t), h2n), U24(n, Tar.wcap(), hnw, {==}))
  +hp = U24(pad, 511, hP, {==})
  CF.ADD24(t, pad, U32.to_nat(t), U32.to_nat(pad), {==}, {==}, ht, hp)

# Data done
# ---------

def DN(xs: List<&2, U32>, +h: {Pk.lenn(xs) == 0n : Nat}) -> {xs == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, r}:
      Arr.C1.Bool.clash.tf({Con{x, r} == [] : List<&2, U32>}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 1n+Pk.lenn(r), 0n, h))

# R twice (R is linear)
def RDP(-R: List<&1, T.Member>) -> Type:
  Sigma<&1, &1, List<&1, T.Member>, R2 => Sigma<&1, &1, List<&1, T.Member>, R3 => Sigma<&1, &1, List<&1, T.Member>, R4 => Sigma<&1, &1, {R2 == R : List<&1, T.Member>}, e2 => Sigma<&1, &1, {R3 == R : List<&1, T.Member>}, e3 => {R4 == R : List<&1, T.Member>}>>>>>

def RDC(+name: String, +data: List<&2, U32>, -t: List<&1, T.Member>, r: RDP(t)) -> RDP(Con{T.Member{name, data}, t}):
  match r:
    case (R2, r1):
      match r1:
        case (R3, r2):
          match r2:
            case (R4, r3):
              match r3:
                case (+e2, r4):
                  match r4:
                    case (+e3, +e4):
                      -M = List<&1, T.Member>
                      (Con{T.Member{name, data}, R2}, (Con{T.Member{name, data}, R3}, (Con{T.Member{name, data}, R4}, (Equal.cong(M, M, z => Con{T.Member{name, data}, z}, R2, t, e2), (Equal.cong(M, M, z => Con{T.Member{name, data}, z}, R3, t, e3), Equal.cong(M, M, z => Con{T.Member{name, data}, z}, R4, t, e4))))))

def RDUP(R: List<&1, T.Member>) -> RDP(R):
  match R:
    case Nil{}:
      ([], ([], ([], ({==}, ({==}, {==})))))
    case Con{T.Member{+name, +data}, t}:
      RDC(name, data, t, RDUP(t))

# Y from next: the archive of R
def DDH(+Y: List<&2, U32>, +T0: Nat, +Dr: List<&2, U32>, +P: Nat, +Z: List<&2, U32>, +N: Nat,
    +h1: {List.drop(&2, U32, Y, T0) == BL.app(Dr, BL.app(BL.zeros(P), Z)) : List<&2, U32>}, +h5: {N == Nat.add(Nat.add(T0, Pk.lenn(Dr)), P) : Nat})
    -> {List.drop(&2, U32, Y, N) == Z : List<&2, U32>}:
  -L = List<&2, U32>
  +D = Pk.lenn(Dr)
  +Z1 = BL.app(BL.zeros(P), Z)
  +e1 = Equal.trans(L, List.drop(&2, U32, Y, Nat.add(T0, D)), List.drop(&2, U32, List.drop(&2, U32, Y, T0), D), Z1, Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, T0), D), List.drop(&2, U32, Y, Nat.add(T0, D)), F1.dd(Y, T0, D)),
    Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, T0), D), List.drop(&2, U32, BL.app(Dr, Z1), D), Z1, Equal.cong(L, L, z => List.drop(&2, U32, z, D), List.drop(&2, U32, Y, T0), BL.app(Dr, Z1), h1), RW.DA(Dr, Z1)))
  +e2 = Equal.trans(L, List.drop(&2, U32, Z1, P), List.drop(&2, U32, Z1, Pk.lenn(BL.zeros(P))), Z, Equal.cong(Nat, L, z => List.drop(&2, U32, Z1, z), P, Pk.lenn(BL.zeros(P)), Equal.sym(Nat, Pk.lenn(BL.zeros(P)), P, Lk.lenn.zeros(P))), RW.DA(BL.zeros(P), Z))
  Equal.trans(L, List.drop(&2, U32, Y, N), List.drop(&2, U32, Y, Nat.add(Nat.add(T0, D), P)), Z, Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), N, Nat.add(Nat.add(T0, D), P), h5),
    Equal.trans(L, List.drop(&2, U32, Y, Nat.add(Nat.add(T0, D), P)), List.drop(&2, U32, List.drop(&2, U32, Y, Nat.add(T0, D)), P), Z, Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, Nat.add(T0, D)), P), List.drop(&2, U32, Y, Nat.add(Nat.add(T0, D), P)), F1.dd(Y, Nat.add(T0, D), P)),
      Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, Nat.add(T0, D)), P), List.drop(&2, U32, Z1, P), Z, Equal.cong(L, L, z => List.drop(&2, U32, z, P), List.drop(&2, U32, Y, Nat.add(T0, D)), Z1, e1), e2)))

# no data left: |Dr| = 0
def DR0(+Dr: List<&2, U32>, +left: U64.U64, +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +hl: {U64.is_zero(left) == True{} : Bool}) -> {Pk.lenn(Dr) == 0n : Nat}:
  +hz = Equal.trans(Bool, Nat.is_eq(U64.to_nat(left), 0n), U64.is_zero(left), True{}, Equal.sym(Bool, U64.is_zero(left), Nat.is_eq(U64.to_nat(left), 0n), UL.is_zero(left)), hl)
  Equal.trans(Nat, Pk.lenn(Dr), U64.to_nat(left), 0n, h2, EQ0(U64.to_nat(left), hz))

# the next header's offset: t + pad = t + |Dr| + pad
def TPN(+t: U32, +n: U32, +pad: U32, +Dr: List<&2, U32>, +left: U64.U64, +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +hl: {U64.is_zero(left) == True{} : Bool}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool})
    -> {U32.to_nat((t + pad : U32)) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat}:
  +Tt = U32.to_nat(t)
  +Pd = U32.to_nat(pad)
  Equal.trans(Nat, U32.to_nat((t + pad : U32)), Nat.add(Tt, Pd), Nat.add(Nat.add(Tt, Pk.lenn(Dr)), Pd), TPAD(t, n, pad, h2n, hn, hP),
    Equal.trans(Nat, Nat.add(Tt, Pd), Nat.add(Nat.add(Tt, 0n), Pd), Nat.add(Nat.add(Tt, Pk.lenn(Dr)), Pd),
      Equal.cong(Nat, Nat, z => Nat.add(z, Pd), Tt, Nat.add(Tt, 0n), Equal.sym(Nat, Nat.add(Tt, 0n), Tt, ADDZ(Tt))),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Tt, z), Pd), 0n, Pk.lenn(Dr), Equal.sym(Nat, Pk.lenn(Dr), 0n, DR0(Dr, left, h2, hl)))))

# the files written, then R's: W
def DDW(+files: List<&2, Tar.Wf>, +name: String, +left: U64.U64, +Dp: List<&2, U32>, +Dr: List<&2, U32>, +rest: List<&2, Tar.Wf>, +F0: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, rest}) == W : List<&2, Tar.Wf>}, +hl: {U64.is_zero(left) == True{} : Bool})
    -> {W1.wcat(List.reverse(&2, Tar.Wf, files), rest) == W : List<&2, Tar.Wf>}:
  -Fs = List<&2, Tar.Wf>
  +ed = Equal.trans(List<&2, U32>, BL.app(Dp, Dr), BL.app(Dp, []), Dp, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(Dp, z), Dr, [], DN(Dr, DR0(Dr, left, h2, hl))), Lk.app.nil(Dp))
  Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, files), rest), W1.wcat(List.reverse(&2, Tar.Wf, Con{Tar.Wf{name, Dp}, F0}), rest), W, Equal.cong(Fs, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, z), rest), files, Con{Tar.Wf{name, Dp}, F0}, h0),
    Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, Con{Tar.Wf{name, Dp}, F0}), rest), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, Dp}, rest}), W, W1.wstep(F0, Tar.Wf{name, Dp}, rest),
      Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, Dp}, rest}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, rest}), W,
        Equal.cong(List<&2, U32>, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, z}, rest}), Dp, BL.app(Dp, Dr), Equal.sym(List<&2, U32>, BL.app(Dp, Dr), Dp, ed)), h3)))

# the potential: phase 2 to the head's 1, a look spent
def DDF(+D: Nat, +H: Nat, +P: Nat, +left: U64.U64, +t: U32, +n: U32, +hl: {U64.is_zero(left) == True{} : Bool}, +hF: {Nat.is_lt(P1.ph(D, H, P1.dph(left, t, n)), 1n+P) == True{} : Bool}) -> {Nat.is_lt(P1.ph(D, H, 1n), P) == True{} : Bool}:
  +K = P1.q4(Nat.add(D, H))
  +NONE = U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0)
  +e2 = Equal.cong(Bool, Nat, z => P1.dph2(z, NONE), U64.is_zero(left), True{}, hl)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(K, 2n), 1n+P), Nat.is_lt(Nat.add(K, P1.dph(left, t, n)), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(K, z), 1n+P), 2n, P1.dph(left, t, n), Equal.sym(Nat, P1.dph(left, t, n), 2n, e2)), hF)
  Equal.trans(Bool, Nat.is_lt(Nat.add(K, 1n), P), Nat.is_lt(Nat.add(K, 2n), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(K, 1n), Nat.add(K, 2n), Equal.sym(Nat, Nat.add(K, 2n), 1n+Nat.add(K, 1n), Arr.C4.Nat.add_succ(K, 1n))), h2)

# data done: the next header, at t + pad, in the same window
def DDN.k(-a: Array<U32>, +n: U32, +B: U64.U64, +S: U64.U64, +path: String, +X: List<&2, U32>, pw: P1.pwin(a, n, B, S, path, X), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +P: Nat,
    +name: String, +left: U64.U64, +t: U32, +pad: U32, +Dp: List<&2, U32>, +Dr: List<&2, U32>, -R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat((t + pad : U32)) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat}, +q: Nat, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, P1.dph(left, t, n)), 1n+P) == True{} : Bool}, +hl: {U64.is_zero(left) == True{} : Bool}, r: RDP(R))
    -> P1.pwi(Tar.WHead{(t + pad : U32)}, a, Tar.CFile{n, B, S, path}, P, files, X, W):
  match r:
    case (R2, r1):
      match r1:
        case (R3, r2):
          match r2:
            case (R4, r3):
              match r3:
                case (+e2, r4):
                  match r4:
                    case (+e3, +e4):
                      -M = List<&1, T.Member>
                      -L = List<&2, U32>
                      -Fs = List<&2, Tar.Wf>
                      +Y = List.drop(&2, U32, X, U64.to_nat(B))
                      +Pd = U32.to_nat(pad)
                      +h1b = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat(t)), BL.app(Dr, BL.app(BL.zeros(Pd), T.xarchive(R))), BL.app(Dr, BL.app(BL.zeros(Pd), T.xarchive(R3))), h1, Equal.cong(M, L, z => BL.app(Dr, BL.app(BL.zeros(Pd), T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
                      +hd = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat((t + pad : U32))), T.xarchive(R3), T.xarchive(R), DDH(Y, U32.to_nat(t), Dr, Pd, T.xarchive(R3), U32.to_nat((t + pad : U32)), h1b, h5), Equal.cong(M, L, z => T.xarchive(z), R3, R, e3))
                      +h3b = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R4)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(z)}), R4, R, e4), h3)
                      +hw = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)), W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R4)), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(z)), R, R4, Equal.sym(M, R4, R, e4)), DDW(files, name, left, Dp, Dr, W1.wfs(R4), F0, W, h0, h2, h3b, hl))
                      +hq2 = Equal.trans(Nat, P1.q4(q), Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), Pd), U32.to_nat((t + pad : U32)), hq, Equal.sym(Nat, U32.to_nat((t + pad : U32)), Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), Pd), h5))
                      (pw, P3.MKH((t + pad : U32), files, Y, n, P, W, R2, R, e2, hd, hw, h4, H, hH, q, hq2, DDF(Pk.lenn(Y), H, P, left, t, n, hl, hF)))

def DDN(-a: Array<U32>, +n: U32, +B: U64.U64, +S: U64.U64, +path: String, +X: List<&2, U32>, pw: P1.pwin(a, n, B, S, path, X), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +P: Nat,
    +name: String, +left: U64.U64, +t: U32, +pad: U32, +Dp: List<&2, U32>, +Dr: List<&2, U32>, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R))) : List<&2, U32>},
    +hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool}, +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat}, +h2n: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, P1.dph(left, t, n)), 1n+P) == True{} : Bool}, +hl: {U64.is_zero(left) == True{} : Bool})
    -> P1.pwi(Tar.WHead{(t + pad : U32)}, a, Tar.CFile{n, B, S, path}, P, files, X, W):
  DDN.k(a, n, B, S, path, X, pw, files, W, P, name, left, t, pad, Dp, Dr, R, F0, h0, h1, h2, h3, h4, H, hH, TPN(t, n, pad, Dr, left, h2, hl, h2n, hn, hP), q, hq, hF, hl, RDUP(R))
