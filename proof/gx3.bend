# tar x -z of good input: a window refilled. refill on a CGz source drops
# Rr.drop_for(n, s) bytes; at its three sites (a head not 32 KiB inside the
# window, data past the window, the archive's end) s is at or above the
# cap (gb1's CHG, CDT, CEND), so the drop is all the window may drop,
# dmax(n) (dm.bend's DM): the drive's own drop. dmax(n) is 4q and at most
# the cap, which is at most n and at most s (MSK, DMX). The want's offsets
# move down by it (SHH, SHD), the base (a U64, below |out| < 2^64) up, and
# the walk is at the source's next request, which gwin's gnxq says the
# drive reads out from (gq).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./fi.bend as Fi
import ./fs1.bend as F1
import ./dm.bend as DM
import ./gb1.bend as GB1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px4.bend as P4
import ./px6.bend as P6
import ./gz2.bend as GZ2
import ./gx2.bend as GX2
import ./gz1.bend as G1
import ./gz3.bend as GZ3
import ./gx1.bend as GX1
import ./gq.bend as GQ
import ./gmir.bend as GM

# The drop
# --------

def ANDO(n: Nat, +r: Word(n)) -> {Word.and(n, r, DM.ones(n)) == r : Word(n)}:
  match n:
    case 0n:
      match r:
        case WNil{}:
          {==}
    case 1n+(+p):
      match r:
        case WCon{+bb, +bt}:
          match bb:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.and(p, bt, DM.ones(p)), bt, ANDO(p, bt))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.and(p, bt, DM.ones(p)), bt, ANDO(p, bt))

def msk(+x: U32) -> Type:
  Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == U32.to_nat((x .&. 4294967292 : U32)) : Nat}, e => {Nat.is_lt(U32.to_nat(x), U32.to_nat((x .&. 4294967292 : U32))) == False{} : Bool}>>

# the two low bits on top of 4k
def MLO(b0: Bool, b1: Bool, +r: Word(30n)) -> {Nat.is_lt(Word.to_nat(32n, WCon{b0, WCon{b1, r}}), P1.q4(Word.to_nat(30n, r))) == False{} : Bool}:
  match b0, b1:
    case False{}, False{}:
      Fi.lerefl(P1.q4(Word.to_nat(30n, r)))
    case True{}, False{}:
      Fi.ge.succ(P1.q4(Word.to_nat(30n, r)))
    case False{}, True{}:
      Fi.ge.addl(2n, P1.q4(Word.to_nat(30n, r)))
    case True{}, True{}:
      Fi.ge.addl(3n, P1.q4(Word.to_nat(30n, r)))

# x with its two low bits cleared is 4q, at most x
def MSK.k(b0: Bool, b1: Bool, +r: Word(30n)) -> msk(U32{WCon{b0, WCon{b1, r}}}):
  match b0, b1:
    case False{}, False{}:
      %Equal.sym(Word(30n), Word.and(30n, r, DM.ones(30n)), r, ANDO(30n, r)) : Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == P1.q4(Word.to_nat(30n, _)) : Nat}, e => {Nat.is_lt(Word.to_nat(32n, WCon{False{}, WCon{False{}, r}}), P1.q4(Word.to_nat(30n, _))) == False{} : Bool}>>
      (Word.to_nat(30n, r), ({==}, MLO(False{}, False{}, r)))
    case False{}, True{}:
      %Equal.sym(Word(30n), Word.and(30n, r, DM.ones(30n)), r, ANDO(30n, r)) : Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == P1.q4(Word.to_nat(30n, _)) : Nat}, e => {Nat.is_lt(Word.to_nat(32n, WCon{False{}, WCon{True{}, r}}), P1.q4(Word.to_nat(30n, _))) == False{} : Bool}>>
      (Word.to_nat(30n, r), ({==}, MLO(False{}, True{}, r)))
    case True{}, False{}:
      %Equal.sym(Word(30n), Word.and(30n, r, DM.ones(30n)), r, ANDO(30n, r)) : Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == P1.q4(Word.to_nat(30n, _)) : Nat}, e => {Nat.is_lt(Word.to_nat(32n, WCon{True{}, WCon{False{}, r}}), P1.q4(Word.to_nat(30n, _))) == False{} : Bool}>>
      (Word.to_nat(30n, r), ({==}, MLO(True{}, False{}, r)))
    case True{}, True{}:
      %Equal.sym(Word(30n), Word.and(30n, r, DM.ones(30n)), r, ANDO(30n, r)) : Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == P1.q4(Word.to_nat(30n, _)) : Nat}, e => {Nat.is_lt(Word.to_nat(32n, WCon{True{}, WCon{True{}, r}}), P1.q4(Word.to_nat(30n, _))) == False{} : Bool}>>
      (Word.to_nat(30n, r), ({==}, MLO(True{}, True{}, r)))

def MSK(+x: U32) -> msk(x):
  match x:
    case U32{WCon{+b0, WCon{+b1, +r}}}:
      MSK.k(b0, b1, r)

# the cap the window may drop to: n - 32 KiB, or 0
def hcap(+n: U32) -> U32:
  Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)

def dmx(+n: U32) -> Type:
  Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == U32.to_nat(G1.dmax(n)) : Nat}, e => {Nat.is_lt(U32.to_nat(hcap(n)), U32.to_nat(G1.dmax(n))) == False{} : Bool}>>

# dmax(n) is 4q, at most the cap
def DMX(+n: U32) -> dmx(n):
  %Equal.sym(Bool, U32.is_lt(4294967295, hcap(n)), False{}, DM.NLT(hcap(n))) : Sigma<&2, &2, Nat, q => Sigma<&2, &2, {P1.q4(q) == U32.to_nat((Rr.pick(_, 4294967295, hcap(n)) .&. 4294967292 : U32)) : Nat}, e => {Nat.is_lt(U32.to_nat(hcap(n)), U32.to_nat((Rr.pick(_, 4294967295, hcap(n)) .&. 4294967292 : U32))) == False{} : Bool}>>
  MSK(hcap(n))

# the cap is at most n
def HCN(+n: U32) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat(hcap(n))) == False{} : Bool}:
  GB1.UNF(n, hcap(n), GB1.CEND(n, 32768, U32.is_lt(32768, n), {==}))

# The want, shifted
# -----------------

def GEW.s(+D1: Nat, +T1: Nat, r: Sigma<&2, &2, Nat, E => {T1 == Nat.add(D1, E) : Nat}>) -> Sigma<&2, &2, Nat, E => {1n+T1 == Nat.add(1n+D1, E) : Nat}>:
  match r:
    case (+E, +e):
      (E, Equal.cong(Nat, Nat, x => 1n+x, T1, Nat.add(D1, E), e))

# T >= D: T = D + E
def GEW(D: Nat, T: Nat, +h: {Nat.is_lt(T, D) == False{} : Bool}) -> Sigma<&2, &2, Nat, E => {T == Nat.add(D, E) : Nat}>:
  match D, T:
    case 0n, +T:
      (T, {==})
    case 1n+(+D1), 0n:
      Nt.clash.ft(Sigma<&2, &2, Nat, E => {0n == Nat.add(1n+D1, E) : Nat}>, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+D1), 1n+(+T1):
      GEW.s(D1, T1, GEW(D1, T1, h))

def SUBE(+t: U32, +d: U32, +E: Nat, +ht: {Nat.is_lt(U32.to_nat(t), U32.to_nat(d)) == False{} : Bool}, +eT: {U32.to_nat(t) == Nat.add(U32.to_nat(d), E) : Nat}) -> {U32.to_nat((t - d : U32)) == E : Nat}:
  Equal.trans(Nat, U32.to_nat((t - d : U32)), Nat.sub(U32.to_nat(t), U32.to_nat(d)), E, Arr.BP.U.sub(t, d, ht),
    Equal.trans(Nat, Nat.sub(U32.to_nat(t), U32.to_nat(d)), Nat.sub(Nat.add(U32.to_nat(d), E), U32.to_nat(d)), E, Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(d)), U32.to_nat(t), Nat.add(U32.to_nat(d), E), eT), P4.SAQ(U32.to_nat(d), E)))

def DD2(+Y: List<&2, U32>, +D: Nat, +T: Nat, +E: Nat, +t2: U32, +eT: {T == Nat.add(D, E) : Nat}, +eS: {U32.to_nat(t2) == E : Nat}) -> {List.drop(&2, U32, List.drop(&2, U32, Y, D), U32.to_nat(t2)) == List.drop(&2, U32, Y, T) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, D), U32.to_nat(t2)), List.drop(&2, U32, List.drop(&2, U32, Y, D), E), List.drop(&2, U32, Y, T),
    Equal.cong(Nat, L, x => List.drop(&2, U32, List.drop(&2, U32, Y, D), x), U32.to_nat(t2), E, eS),
    Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, D), E), List.drop(&2, U32, Y, Nat.add(D, E)), List.drop(&2, U32, Y, T), F1.dd(Y, D, E),
      Equal.cong(Nat, L, x => List.drop(&2, U32, Y, x), Nat.add(D, E), T, Equal.sym(Nat, T, Nat.add(D, E), eT))))

def Q4S.k(+E: Nat, +t2: U32, +eS: {U32.to_nat(t2) == E : Nat}, r: Sigma<&1, &1, Nat, q => {P1.q4(q) == E : Nat}>) -> Sigma<&1, &1, Nat, q2 => {P1.q4(q2) == U32.to_nat(t2) : Nat}>:
  match r:
    case (+q2, +e2):
      (q2, Equal.trans(Nat, P1.q4(q2), E, U32.to_nat(t2), e2, Equal.sym(Nat, U32.to_nat(t2), E, eS)))

def Q4S(+q: Nat, +qd: Nat, +T: Nat, +D: Nat, +E: Nat, +t2: U32, +hq: {P1.q4(q) == T : Nat}, +hd: {P1.q4(qd) == D : Nat}, +eT: {T == Nat.add(D, E) : Nat}, +eS: {U32.to_nat(t2) == E : Nat}) -> Sigma<&1, &1, Nat, q2 => {P1.q4(q2) == U32.to_nat(t2) : Nat}>:
  +h = Equal.trans(Nat, P1.q4(q), T, Nat.add(P1.q4(qd), E), hq, Equal.trans(Nat, T, Nat.add(D, E), Nat.add(P1.q4(qd), E), eT, Equal.cong(Nat, Nat, x => Nat.add(x, E), D, P1.q4(qd), Equal.sym(Nat, P1.q4(qd), D, hd))))
  Q4S.k(E, t2, eS, P1.QSUB(qd, q, E, h))

# a head want, d (4qd, at most t) bytes dropped
def SHH.k(+t: U32, +d: U32, +qd: Nat, +hq: {P1.q4(qd) == U32.to_nat(d) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), U32.to_nat(d)) == False{} : Bool}, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>, r: Sigma<&2, &2, Nat, E => {U32.to_nat(t) == Nat.add(U32.to_nat(d), E) : Nat}>,
    k: GX1.gwant(Tar.WHead{t}, files, Y, H, W)) -> GX1.gwant(Tar.WHead{(t - d : U32)}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W):
  match r:
    case (+E, +eT):
      match k:
        case (R, k1):
          match k1:
            case (+h1, k2):
              match k2:
                case (+h2, k3):
                  match k3:
                    case (+h3, k4):
                      match k4:
                        case (+hH, k5):
                          match k5:
                            case (+q, +eq):
                              +eS = SUBE(t, d, E, ht, eT)
                              (R, (Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, Y, U32.to_nat(d)), U32.to_nat((t - d : U32))), List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), DD2(Y, U32.to_nat(d), U32.to_nat(t), E, (t - d : U32), eT, eS), h1), (h2, (h3, (hH, Q4S(q, qd, U32.to_nat(t), U32.to_nat(d), E, (t - d : U32), eq, hq, eT, eS))))))

def SHH(+t: U32, +d: U32, +qd: Nat, +hq: {P1.q4(qd) == U32.to_nat(d) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), U32.to_nat(d)) == False{} : Bool}, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>,
    k: GX1.gwant(Tar.WHead{t}, files, Y, H, W)) -> GX1.gwant(Tar.WHead{(t - d : U32)}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W):
  SHH.k(t, d, qd, hq, ht, files, Y, H, W, GEW(U32.to_nat(d), U32.to_nat(t), ht), k)

# (T + L) + P = D + ((E + L) + P) when T = D + E
def ENN(+T: Nat, +D: Nat, +E: Nat, +Lr: Nat, +P: Nat, +eT: {T == Nat.add(D, E) : Nat}) -> {Nat.add(Nat.add(T, Lr), P) == Nat.add(D, Nat.add(Nat.add(E, Lr), P)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(T, Lr), P), Nat.add(Nat.add(Nat.add(D, E), Lr), P), Nat.add(D, Nat.add(Nat.add(E, Lr), P)), Equal.cong(Nat, Nat, x => Nat.add(Nat.add(x, Lr), P), T, Nat.add(D, E), eT),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(D, E), Lr), P), Nat.add(Nat.add(D, E), Nat.add(Lr, P)), Nat.add(D, Nat.add(Nat.add(E, Lr), P)), P2.AA(Nat.add(D, E), Lr, P),
      Equal.trans(Nat, Nat.add(Nat.add(D, E), Nat.add(Lr, P)), Nat.add(D, Nat.add(E, Nat.add(Lr, P))), Nat.add(D, Nat.add(Nat.add(E, Lr), P)), P2.AA(D, E, Nat.add(Lr, P)),
        Equal.cong(Nat, Nat, x => Nat.add(D, x), Nat.add(E, Nat.add(Lr, P)), Nat.add(Nat.add(E, Lr), P), Equal.sym(Nat, Nat.add(Nat.add(E, Lr), P), Nat.add(E, Nat.add(Lr, P)), P2.AA(E, Lr, P))))))

# a <= b <= c (U32s; c kept abstract: to_nat of a closed U32 is unary)
def ULE2(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(b, c) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == False{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  +e1 = P6.NOTT(Nat.is_lt(U32.to_nat(c), U32.to_nat(b)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(b))), U32.is_le(b, c), True{}, Equal.sym(Bool, U32.is_le(b, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(b))), Arr.BP.U.le(b, c)), h1))
  +e2 = Fi.ge.trans(U32.to_nat(c), U32.to_nat(b), U32.to_nat(a), e1, h2)
  Equal.trans(Bool, U32.is_le(a, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(a))), True{}, Arr.BP.U.le(a, c), Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(U32.to_nat(c), U32.to_nat(a)), False{}, e2))

def Q4E(+E2: Nat, +X: Nat, +e: {E2 == X : Nat}, r: Sigma<&1, &1, Nat, q => {P1.q4(q) == E2 : Nat}>) -> Sigma<&1, &1, Nat, q => {P1.q4(q) == X : Nat}>:
  match r:
    case (+q2, +e2):
      (q2, Equal.trans(Nat, P1.q4(q2), E2, X, e2, e))

# a data want, d (4qd, at most t) bytes dropped: its pad is kept
def SHD.k(+name: String, +left: U64.U64, +t: U32, +pad: U32, +d: U32, +qd: Nat, +hq: {P1.q4(qd) == U32.to_nat(d) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), U32.to_nat(d)) == False{} : Bool}, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>, r: Sigma<&2, &2, Nat, E => {U32.to_nat(t) == Nat.add(U32.to_nat(d), E) : Nat}>,
    k: GX1.gwant(Tar.WData{name, left, t, pad}, files, Y, H, W)) -> GX1.gwant(Tar.WData{name, left, (t - d : U32), pad}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W):
  match r:
    case (+E, +eT):
      match k:
        case (+Dp, k1):
          match k1:
            case (+Dr, k2):
              match k2:
                case (R, k3):
                  match k3:
                    case (+F0, k4):
                      match k4:
                        case (+h0, k5):
                          match k5:
                            case (+h1, k6):
                              match k6:
                                case (+hP, k6b):
                                  match k6b:
                                    case (+hT, k7):
                                      match k7:
                                        case (+h2, k8):
                                          match k8:
                                            case (+h3, k9):
                                              match k9:
                                                case (+h4, k10):
                                                  match k10:
                                                    case (+hH, k11):
                                                      match k11:
                                                        case (+q, +eq):
                                                          +eS = SUBE(t, d, E, ht, eT)
                                                          +Tn = U32.to_nat(t)
                                                          +D = U32.to_nat(d)
                                                          +Lr = Pk.lenn(Dr)
                                                          +P = U32.to_nat(pad)
                                                          +E2 = Nat.add(Nat.add(E, Lr), P)
                                                          +eN = ENN(Tn, D, E, Lr, P, eT)
                                                          +h = Equal.trans(Nat, P1.q4(q), Nat.add(Nat.add(Tn, Lr), P), Nat.add(P1.q4(qd), E2), eq,
                                                            Equal.trans(Nat, Nat.add(Nat.add(Tn, Lr), P), Nat.add(D, E2), Nat.add(P1.q4(qd), E2), eN, Equal.cong(Nat, Nat, x => Nat.add(x, E2), D, P1.q4(qd), Equal.sym(Nat, P1.q4(qd), D, hq))))
                                                          +hTE = Equal.trans(Bool, Nat.is_lt(Tn, U32.to_nat((t - d : U32))), Nat.is_lt(Nat.add(D, E), E), False{},
                                                            Equal.trans(Bool, Nat.is_lt(Tn, U32.to_nat((t - d : U32))), Nat.is_lt(Nat.add(D, E), U32.to_nat((t - d : U32))), Nat.is_lt(Nat.add(D, E), E),
                                                              Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat((t - d : U32))), Tn, Nat.add(D, E), eT),
                                                              Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(D, E), x), U32.to_nat((t - d : U32)), E, eS)),
                                                            Fi.ge.addl(D, E))
                                                          +hTd = ULE2((t - d : U32), t, Rr.out_lim(), hT, hTE)
                                                          +eX = Equal.cong(Nat, Nat, x => Nat.add(Nat.add(x, Lr), P), E, U32.to_nat((t - d : U32)), Equal.sym(Nat, U32.to_nat((t - d : U32)), E, eS))
                                                          (Dp, (Dr, (R, (F0, (h0, (Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, Y, D), U32.to_nat((t - d : U32))), List.drop(&2, U32, Y, Tn), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), DD2(Y, D, Tn, E, (t - d : U32), eT, eS), h1),
                                                            (hP, (hTd, (h2, (h3, (h4, (hH, Q4E(E2, Nat.add(Nat.add(U32.to_nat((t - d : U32)), Lr), P), eX, P1.QSUB(qd, q, E2, h))))))))))))))

def SHD(+name: String, +left: U64.U64, +t: U32, +pad: U32, +d: U32, +qd: Nat, +hq: {P1.q4(qd) == U32.to_nat(d) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), U32.to_nat(d)) == False{} : Bool}, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>,
    k: GX1.gwant(Tar.WData{name, left, t, pad}, files, Y, H, W)) -> GX1.gwant(Tar.WData{name, left, (t - d : U32), pad}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W):
  SHD.k(name, left, t, pad, d, qd, hq, ht, files, Y, H, W, GEW(U32.to_nat(d), U32.to_nat(t), ht), k)

# a want at or past s (the refill's offset)
def gge(+wd: GM.WantD, +s: U32) -> Type:
  match wd:
    case GM.WHeadD{+t}:
      {Nat.is_lt(U32.to_nat(t), U32.to_nat(s)) == False{} : Bool}
    case GM.WDataD{+name, +left, +t, +pad}:
      {Nat.is_lt(U32.to_nat(t), U32.to_nat(s)) == False{} : Bool}
    case GM.WSkipD{+left, +t, +pad}:
      {s == s : U32}
    case GM.WEndD{}:
      {s == s : U32}
    case GM.WMetaD{+m, +t}:
      {s == s : U32}

# a want, d (4qd, at most s) bytes dropped
def SHW(+wd: GM.WantD, +d: U32, +qd: Nat, +hq: {P1.q4(qd) == U32.to_nat(d) : Nat}, +s: U32, +hsd: {Nat.is_lt(U32.to_nat(s), U32.to_nat(d)) == False{} : Bool}, g: gge(wd, s), +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>,
    k: GX1.gwant(GM.uw(wd), files, Y, H, W)) -> GX1.gwant(Tar.w_shift(GM.uw(wd), d), files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W):
  match wd:
    case GM.WHeadD{+t}:
      SHH(t, d, qd, hq, Fi.ge.trans(U32.to_nat(t), U32.to_nat(s), U32.to_nat(d), g, hsd), files, Y, H, W, k)
    case GM.WDataD{+name, +left, +t, +pad}:
      SHD(name, left, t, pad, d, qd, hq, Fi.ge.trans(U32.to_nat(t), U32.to_nat(s), U32.to_nat(d), g, hsd), files, Y, H, W, k)
    case GM.WSkipD{+left, +t, +pad}:
      Empty.absurd(GX1.gwant(Tar.WSkip{left, (t - d : U32), pad}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W), k)
    case GM.WEndD{}:
      k
    case GM.WMetaD{+m, +t}:
      Empty.absurd(GX1.gwant(Tar.WMeta{m, (t - d : U32)}, files, List.drop(&2, U32, Y, U32.to_nat(d)), H, W), k)

def GWY(-w: Tar.Want, +Y1: List<&2, U32>, +Y2: List<&2, U32>, +e: {Y1 == Y2 : List<&2, U32>}, +files: List<&2, Tar.Wf>, +H: Nat, +W: List<&2, Tar.Wf>, k: GX1.gwant(w, files, Y1, H, W)) -> GX1.gwant(w, files, Y2, H, W):
  %e : GX1.gwant(w, files, _, H, W)
  k

# The refill
# ----------

# gwin's next (not at the end) is gq at the next request, with |out| < 2^64
# (taken apart and rebuilt: converting gnxq to gq would unfold the
# library's invariant)
def GQU(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, h: GQ.gnxq(False{}, t, n, s, b, out, z, G))
    -> Sigma<&1, &1, {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hu => GQ.gq(Rr.gs_next(Arr.AR.toArr(t), s, G1.dmax(n)), U64.add_u32(b, G1.dmax(n)), out, z, G)>:
  match h:
    case (+A, h1):
      match h1:
        case (+hz, h2):
          match h2:
            case (+hbo, h3):
              match h3:
                case (+hFU, h4):
                  (hFU, (A, (hz, (hbo, (hFU, h4)))))

# no damage at the source's next request
def ISN2(a: Array<U32>, s: Rr.Gs, +d: U32) -> {G1.isd(Rr.gs_next(a, s, d)) == False{} : Bool}:
  GZ3.ISN(a, s, d, Rr.out_lim())

def RFG.k(+wd: GM.WantD, +t: Arr.D.BT, +n: U32, +gd: GM.GsD, +path: String, +s: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    uq: Sigma<&1, &1, {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hu => GQ.gq(Rr.gs_next(Arr.AR.toArr(t), GM.up(gd), G1.dmax(n)), U64.add_u32(b, G1.dmax(n)), out, z, G)>, k: GX1.gwant(GM.uw(wd), files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    g: gge(wd, s), +hs: {U32.is_lt(s, hcap(n)) == False{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 0n), F) == True{} : Bool}, r: dmx(n))
    -> GX1.GAD(Tar.refill(f, o, GM.uw(wd), s, Arr.AR.toArr(t), Tar.CGz{GM.up(gd), n, False{}, path}, x, v), F, files, out, z, W):
  match uq:
    case (+hFU, gn):
      match r:
        case (+qd, r1):
          match r1:
            case (+hq, +hD):
              -L = List<&2, U32>
              +B = U64.to_nat(b)
              +N = U32.to_nat(n)
              +D = U32.to_nat(G1.dmax(n))
              +Y = List.drop(&2, U32, out, B)
              +b2 = U64.add_u32(b, G1.dmax(n))
              +hND = Fi.ge.trans(N, U32.to_nat(hcap(n)), D, HCN(n), hD)
              +hYD = Fi.ge.trans(Pk.lenn(Y), N, D, hn, hND)
              +eO = P2.LDT(out, B, hb)
              +hOD = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(B, D)), Nat.is_lt(Nat.add(B, Pk.lenn(Y)), Nat.add(B, D)), False{}, Equal.cong(Nat, Bool, u => Nat.is_lt(u, Nat.add(B, D)), Pk.lenn(out), Nat.add(B, Pk.lenn(Y)), eO), Fi.ge.add.l(B, Pk.lenn(Y), D, hYD))
              +hs64 = Nt.le.lt(Nat.add(B, D), Pk.lenn(out), U64.up(64n, 1n), Nt.ge.lt(Pk.lenn(out), Nat.add(B, D), hOD), hFU)
              +eS = UP.ADDU32FIT(b, G1.dmax(n), hs64)
              +hb2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U64.to_nat(b2)), Nat.is_lt(Pk.lenn(out), Nat.add(B, D)), False{}, Equal.cong(Nat, Bool, u => Nat.is_lt(Pk.lenn(out), u), U64.to_nat(b2), Nat.add(B, D), eS), hOD)
              +eY = Equal.trans(L, List.drop(&2, U32, Y, D), List.drop(&2, U32, out, Nat.add(B, D)), List.drop(&2, U32, out, U64.to_nat(b2)), F1.dd(out, B, D), Equal.cong(Nat, L, u => List.drop(&2, U32, out, u), Nat.add(B, D), U64.to_nat(b2), Equal.sym(Nat, U64.to_nat(b2), Nat.add(B, D), eS)))
              +hsD = Fi.ge.trans(U32.to_nat(s), U32.to_nat(hcap(n)), D, GB1.UNF(s, hcap(n), hs), hD)
              %Equal.sym(U32, Rr.drop_for(n, s), G1.dmax(n), DM.DM(n, s, hs)) : GX1.GAD(Tar.AcRd{Tar.w_shift(GM.uw(wd), _), Rr.gs_next(Arr.AR.toArr(t), GM.up(gd), _), path}, F, files, out, z, W)
              (Tar.AcRd{Tar.w_shift(GM.uw(wd), G1.dmax(n)), Rr.gs_next(Arr.AR.toArr(t), GM.up(gd), G1.dmax(n)), path}, ({==}, (h0, (b2, (G, (H, (hb2, (gn, (ISN2(Arr.AR.toArr(t), GM.up(gd), G1.dmax(n)),
                (GWY(Tar.w_shift(GM.uw(wd), G1.dmax(n)), List.drop(&2, U32, Y, D), List.drop(&2, U32, out, U64.to_nat(b2)), eY, files, H, W, SHW(wd, G1.dmax(n), qd, hq, s, hsD, g, files, Y, H, W, k)), hF))))))))))

# Exported: a CGz window not at the input's end, refilled at s (at or above
# the cap, the want at or past s): the walk is at the source's next
# request, the want dmax(n) lower, its base dmax(n) higher
def RFG(+wd: GM.WantD, +t: Arr.D.BT, +n: U32, +gd: GM.GsD, +path: String, +s: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: GQ.gnxq(False{}, t, n, GM.up(gd), b, out, z, G), k: GX1.gwant(GM.uw(wd), files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    g: gge(wd, s), +hs: {U32.is_lt(s, hcap(n)) == False{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 0n), F) == True{} : Bool})
    -> GX1.GAD(Tar.refill(f, o, GM.uw(wd), s, Arr.AR.toArr(t), Tar.CGz{GM.up(gd), n, False{}, path}, x, v), F, files, out, z, W):
  RFG.k(wd, t, n, gd, path, s, f, o, x, v, F, files, out, z, W, b, G, H, h0, hb, hn, GQU(t, n, GM.up(gd), b, out, z, G, gn), k, g, hs, hF, DMX(n))
