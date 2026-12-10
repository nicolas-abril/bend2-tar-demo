# The plain round trip, a header want in a window: the head fits the
# window (FIT: at the input's end the window is all of Y; else 32 KiB
# past t), the window's bytes as Y's (UNP), offsets (OFF5), and the
# archive's end block read (HEND: hd_live or hd_fit then reach WEnd).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fi.bend as Fi
import ./rf.bend as RF
import ./lw.bend as LW
import ./wh.bend as WH
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px4.bend as P4
import ./px8.bend as P8

# zeros, split
def ZA(a: Nat, +b: Nat) -> {BL.zeros(Nat.add(a, b)) == BL.app(BL.zeros(a), BL.zeros(b)) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+r:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, BL.zeros(Nat.add(r, b)), BL.app(BL.zeros(r), BL.zeros(b)), ZA(r, b))

# where the head may end: at the input's end, Y's end; else 32 KiB past t
def wfit(e: Bool, +n: U32, +t: U32, +Y: List<&2, U32>) -> Type:
  match e:
    case True{}:
      {U32.to_nat(n) == Pk.lenn(Y) : Nat}
    case False{}:
      {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == True{} : Bool}

# the room case: t <= n - 32 KiB, so a head under 10240 bytes fits
def FITF(+n: U32, +t: U32, +L: Nat, +wf: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == True{} : Bool}, +hL1: {Nat.is_lt(L, 10240n) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), L)) == False{} : Bool}:
  +Tt = U32.to_nat(t)
  +N = U32.to_nat(n)
  +M = U32.to_nat((n - 32768 : U32))
  +h32 = Arr.BP.and.l(U32.is_lt(32768, n), U32.is_le(t, (n - 32768 : U32)), wf)
  +hle = Arr.BP.and.r(U32.is_lt(32768, n), U32.is_le(t, (n - 32768 : U32)), wf)
  +nlt = P2.UNT(32768, n, True{}, h32)
  +eM = Arr.BP.U.sub(n, 32768, Arr.V.Lt.asym(U32.to_nat(32768), N, nlt))
  +tm = W1.not.t(Nat.is_lt(M, Tt), Equal.trans(Bool, Bool.not(Nat.is_lt(M, Tt)), U32.is_le(t, (n - 32768 : U32)), True{}, Equal.sym(Bool, U32.is_le(t, (n - 32768 : U32)), Bool.not(Nat.is_lt(M, Tt)), Arr.BP.U.le(t, (n - 32768 : U32))), hle))
  +eN = Arr.V.Sub.back(N, U32.to_nat(32768), Arr.V.Lt.asym(U32.to_nat(32768), N, nlt))
  +le1 = Nt.add.le(Tt, L, M, U32.to_nat(32768), Nt.nlt.le(Tt, M, tm), Nt.lt.le1(L, U32.to_nat(32768), Nt.ltB(L, 10239n, U32.to_nat(32768), hL1, {==})))
  +eS = Equal.trans(Nat, Nat.add(M, U32.to_nat(32768)), Nat.add(U32.to_nat(32768), M), N, Arr.C4.Nat.add_comm(M, U32.to_nat(32768)), Equal.trans(Nat, Nat.add(U32.to_nat(32768), M), Nat.add(U32.to_nat(32768), Nat.sub(N, U32.to_nat(32768))), N, Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(32768), z), M, Nat.sub(N, U32.to_nat(32768)), eM), eN))
  Nt.le.flip(Nat.add(Tt, L), N, Nt.le.rwb(Nat.add(Tt, L), Nat.add(M, U32.to_nat(32768)), N, eS, le1))

# a head of L bytes (L < 10240, in Y from t) ends in the window
def FIT(e: Bool, +n: U32, +t: U32, +Y: List<&2, U32>, +L: Nat, wf: wfit(e, n, t, Y), +hL1: {Nat.is_lt(L, 10240n) == True{} : Bool}, +hL2: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, Y, U32.to_nat(t))), L) == False{} : Bool}, +hTY: {Nat.is_lt(Pk.lenn(Y), U32.to_nat(t)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), L)) == False{} : Bool}:
  match e:
    case True{}:
      +Tt = U32.to_nat(t)
      +D = Pk.lenn(List.drop(&2, U32, Y, Tt))
      +eY = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(Y), Nat.add(Tt, D), wf, P2.LDT(Y, Tt, hTY))
      +le = Nt.add.le.r(Tt, L, D, Nt.nlt.le(L, D, hL2))
      Nt.le.flip(Nat.add(Tt, L), U32.to_nat(n), Nt.le.rwb(Nat.add(Tt, L), Nat.add(Tt, D), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Nat.add(Tt, D), eY), le))
    case False{}:
      FITF(n, t, L, wf, hL1)

# a < b (as Nats), b < c: a < c (c kept abstract: a big literal is never expanded)
def LTT(+a: U32, +b: U32, +c: U32, +h1: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, c), Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{}, Arr.AR.u32.lt(a, c), Arr.BP.lt.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), h1, P2.UNT(b, c, True{}, h2)))

# the data's offset: ((t + el) - 512) + 512 is t + el
def OFF5(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: U32, +el: U32, +E: Nat, +he: {U32.to_nat(el) == E : Nat}, +h512: {Nat.is_lt(E, 512n) == False{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(t), E), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat((((t + el : U32) - 512 : U32) + 512 : U32)) == Nat.add(U32.to_nat(t), E) : Nat}:
  +Tt = U32.to_nat(t)
  +TE = Nat.add(Tt, E)
  +u1 = Lk.uadd(d, h2, t, el, Tt, E, {==}, he, hB)
  +ge = Nt.le.flip(512n, TE, Nt.le.trans(512n, E, TE, Nt.nlt.le(512n, E, h512), Nt.le.addl(Tt, E)))
  +s1 = Equal.trans(Nat, U32.to_nat(((t + el : U32) - 512 : U32)), Nat.sub(U32.to_nat((t + el : U32)), U32.to_nat(512)), Nat.sub(TE, 512n),
    Arr.BP.U.sub((t + el : U32), 512, Equal.trans(Bool, Nat.is_lt(U32.to_nat((t + el : U32)), U32.to_nat(512)), Nat.is_lt(TE, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat((t + el : U32)), TE, u1), ge)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), U32.to_nat((t + el : U32)), TE, u1))
  +eb = Equal.trans(Nat, Nat.add(Nat.sub(TE, 512n), 512n), Nat.add(512n, Nat.sub(TE, 512n)), TE, Arr.C4.Nat.add_comm(Nat.sub(TE, 512n), 512n), Arr.V.Sub.back(TE, 512n, ge))
  Equal.trans(Nat, U32.to_nat((((t + el : U32) - 512 : U32) + 512 : U32)), Nat.add(Nat.sub(TE, 512n), 512n), TE,
    Lk.uadd(d, h2, ((t + el : U32) - 512 : U32), 512, Nat.sub(TE, 512n), 512n, s1, {==}, Nt.lt.sub(Nat.add(Nat.sub(TE, 512n), 512n), TE, Lk.Bd(d), eb, hB)), eb)

# the window's bytes are Y's first n
def UNP(+tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +n: U32, +Y: List<&2, U32>, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hu: {List.take(&2, U32, Y, U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>})
    -> {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, Y, U32.to_nat(n)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(tr), n), Lk.UL(18n, tr, U32.to_nat(n), []), List.take(&2, U32, Y, U32.to_nat(n)), RF.RF3(tr, hp, n, U32.to_nat(n), {==}, P8.NBD(n, hn)), Equal.sym(List<&2, U32>, List.take(&2, U32, Y, U32.to_nat(n)), Lk.UL(18n, tr, U32.to_nat(n), []), hu))

# the window's bytes are large
def BIG(+X: List<&2, U32>, +B: U32, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +n: U32, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hbig: {BL.large(X) == True{} : Bool})
    -> {BL.large(BL.unpack(Arr.AR.toArr(tr), n)) == True{} : Bool}:
  Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(tr), n)), BL.large(List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n))), True{},
    Equal.cong(List<&2, U32>, Bool, z => BL.large(z), BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)), UNP(tr, hp, n, List.drop(&2, U32, X, U32.to_nat(B)), hn, hu)),
    LW.LWN(X, U32.to_nat(B), U32.to_nat(n), hbig))

# the potential at a head: the fuel left is positive
def POS(+x: Nat, +p: Nat, +h: {Nat.is_lt(Nat.add(x, 1n), 1n+p) == True{} : Bool}) -> {Nat.is_lt(0n, p) == True{} : Bool}:
  Nt.lt.k(x, 1n, 1n+p, h)

# N = T + (L + m), m what follows the head in the window
def NTL(+N: Nat, +Tt: Nat, +L: Nat, +h: {Nat.is_lt(N, Nat.add(Tt, L)) == False{} : Bool}) -> {N == Nat.add(Tt, Nat.add(L, Nat.sub(N, Nat.add(Tt, L)))) : Nat}:
  Equal.trans(Nat, N, Nat.add(Nat.add(Tt, L), Nat.sub(N, Nat.add(Tt, L))), Nat.add(Tt, Nat.add(L, Nat.sub(N, Nat.add(Tt, L)))),
    Equal.sym(Nat, Nat.add(Nat.add(Tt, L), Nat.sub(N, Nat.add(Tt, L))), N, Arr.V.Sub.back(N, Nat.add(Tt, L), h)),
    Arr.C4.Nat.add_assoc(Tt, L, Nat.sub(N, Nat.add(Tt, L))))

# The end block
# -------------

def ERD(+X: List<&2, U32>, +B: U32, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +n: U32, +t: U32, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hbig: {BL.large(X) == True{} : Bool},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat},
    +hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.zeros(512n)))) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(tr), t, n) == Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}} : Ustar.Hdr}:
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Tt = U32.to_nat(t)
  +N = U32.to_nat(n)
  +Z5 = BL.zeros(512n)
  +m = Nat.sub(N, Nat.add(Tt, Pk.lenn(Z5)))
  +hw = Equal.trans(Ls, BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, Y, N), List.take(&2, U32, Y, Nat.add(Tt, Nat.add(Pk.lenn(Z5), m))), UNP(tr, hp, n, Y, hn, hu),
    Equal.cong(Nat, Ls, z => List.take(&2, U32, Y, z), N, Nat.add(Tt, Nat.add(Pk.lenn(Z5), m)), NTL(N, Tt, Pk.lenn(Z5), hf)))
  +hd = Equal.trans(Ls, List.drop(&2, U32, Y, Tt), BL.zeros(1024n), BL.app(Z5, Z5), h1, ZA(512n, 512n))
  +lt = P2.DNL(Y, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, Tt))), Nat.is_lt(0n, Pk.lenn(BL.zeros(1024n))), True{}, Equal.cong(Ls, Bool, z => Nat.is_lt(0n, Pk.lenn(z)), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), h1), {==}))
  +hT = Fi.LT0(Y, Tt, Arr.V.Lt.asym(Tt, Pk.lenn(Y), lt))
  WH.RE(Arr.AR.toArr(tr), n, Y, Tt, m, Z5, hw, hd, hT, BIG(X, B, tr, hp, n, hn, hu, hbig), t, {==}, q, h4)
