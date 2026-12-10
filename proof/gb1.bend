# tar x on damaged gzip input (tar_gz_bad), the parts that do not look at
# the walk: (1) each refill tar makes on gzip'd input asks a drop that the
# gzip drive (drive.bend) makes too, for a request of at least 32 KiB (RQ:
# a witness w with drop_for(n, s) == drop_for(n, w)): a head that runs past
# the window is refilled at t >= 32 KiB (w = t); every other refill asks
# at or above drop_for's cap (h = n - 32768, or 0), whose drop is the
# drive's with no requests (dm.bend's DM, w = 2^32 - 1): a header not 32
# KiB before the window's end (CHG), data past the window's end (CDT), the
# archive's end (CEND). (2) The drive one step at a time (dnext, dst; DC:
# a step more is a step after), and a drive that has stopped stays put at
# any fuel (DEN). (3) The drop requests, appended one at a time (ap, APA),
# all of at least 32 KiB (AGA).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/LAWS.bend as UL
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./dm.bend as DM

# U32 order through to_nat
# ------------------------

def ULF(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}) -> {U32.is_lt(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), False{}, Arr.AR.u32.lt(a, b), h)

def UNT(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

def UNF(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

# nothing is below 0
def UL0(+a: U32) -> {U32.is_lt(a, 0) == False{} : Bool}:
  ULF(a, 0, Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(0)), Nat.is_lt(U32.to_nat(a), 0n), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(a), x), U32.to_nat(0), 0n, Arr.BP.U.zero()), Nt.lt0(U32.to_nat(a))))

# k < n: n - k is N - K
def SUBN(+n: U32, +k: U32, +h: {U32.is_lt(k, n) == True{} : Bool}) -> {U32.to_nat((n - k : U32)) == Nat.sub(U32.to_nat(n), U32.to_nat(k)) : Nat}:
  Arr.BP.U.sub(n, k, Arr.V.Lt.asym(U32.to_nat(k), U32.to_nat(n), UNT(k, n, h)))

# N - K <= N
def SLE(+N: Nat, +K: Nat, +hk: {Nat.is_lt(N, K) == False{} : Bool}) -> {Nat.is_lt(N, Nat.sub(N, K)) == False{} : Bool}:
  Nt.le.flip(Nat.sub(N, K), N, Nt.le.rwb(Nat.sub(N, K), Nat.add(K, Nat.sub(N, K)), N, Arr.V.Sub.back(N, K, hk), Nt.le.addl(K, Nat.sub(N, K))))

# 0 < a - b when b < a
def SUBP(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(a, b)) == True{} : Bool}:
  match a, b:
    case 0n, k:
      Nt.clash.lt0({Nat.is_lt(0n, Nat.sub(0n, k)) == True{} : Bool}, k, h)
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      SUBP(p, q, h)

# T >= N and S <= N give T >= S
def NLT2(+T: Nat, +S: Nat, +N: Nat, b: Bool, +e: {Nat.is_lt(T, S) == b : Bool}, +hTN: {Nat.is_lt(T, N) == False{} : Bool}, +hNS: {Nat.is_lt(N, S) == False{} : Bool}) -> {Nat.is_lt(T, S) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      Nt.clash.ft({Nat.is_lt(T, S) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(T, N), True{}, Equal.sym(Bool, Nat.is_lt(T, N), False{}, hTN), Nt.lt.le(S, T, N, e, Nt.nlt.le(S, N, hNS))))

# The refill sites
# ----------------

# the archive's end: s = n
def CEND(+n: U32, +k: U32, c: Bool, +ec: {U32.is_lt(k, n) == c : Bool}) -> {U32.is_lt(n, Rr.pick(c, (n - k : U32), 0)) == False{} : Bool}:
  match c:
    case False{}:
      UL0(n)
    case True{}:
      ULF(n, (n - k : U32), Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat((n - k : U32))), Nat.is_lt(U32.to_nat(n), Nat.sub(U32.to_nat(n), U32.to_nat(k))), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(n), x), U32.to_nat((n - k : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(k)), SUBN(n, k, ec)), SLE(U32.to_nat(n), U32.to_nat(k), Arr.V.Lt.asym(U32.to_nat(k), U32.to_nat(n), UNT(k, n, ec)))))

# a header with less than k bytes after it in the window: t > n - k
def CHG(+t: U32, +n: U32, +k: U32, c: Bool, +ec: {U32.is_lt(k, n) == c : Bool}, +h: {(c && U32.is_le(t, (n - k : U32))) == False{} : Bool}) -> {U32.is_lt(t, Rr.pick(c, (n - k : U32), 0)) == False{} : Bool}:
  match c:
    case False{}:
      UL0(t)
    case True{}:
      ULF(t, (n - k : U32), Arr.V.Lt.asym(U32.to_nat((n - k : U32)), U32.to_nat(t), Nt.not.f(Nat.is_lt(U32.to_nat((n - k : U32)), U32.to_nat(t)), Equal.trans(Bool, False{}, U32.is_le(t, (n - k : U32)), Bool.not(Nat.is_lt(U32.to_nat((n - k : U32)), U32.to_nat(t))), Equal.sym(Bool, U32.is_le(t, (n - k : U32)), False{}, h), Arr.BP.U.le(t, (n - k : U32))))))

# t >= n is at or above the cap
def CLE(+t: U32, +n: U32, +k: U32, c: Bool, +ec: {U32.is_lt(k, n) == c : Bool}, +h: {U32.is_lt(t, n) == False{} : Bool}) -> {U32.is_lt(t, Rr.pick(c, (n - k : U32), 0)) == False{} : Bool}:
  match c:
    case False{}:
      UL0(t)
    case True{}:
      ULF(t, (n - k : U32), Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat((n - k : U32))), Nat.is_lt(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(k))), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(t), x), U32.to_nat((n - k : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(k)), SUBN(n, k, ec)), NLT2(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(k)), U32.to_nat(n), Nat.is_lt(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(k))), {==}, UNF(t, n, h), SLE(U32.to_nat(n), U32.to_nat(k), Arr.V.Lt.asym(U32.to_nat(k), U32.to_nat(n), UNT(k, n, ec))))))

# n - t is not 0 when t < n
def NZ(+n: U32, +t: U32, +h: {U32.is_lt(t, n) == True{} : Bool}, +e: {U32.is_eq((n - t : U32), 0) == True{} : Bool}) -> Empty:
  +z = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat((n - t : U32)), 0n, Equal.sym(Nat, U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), SUBN(n, t, h)), Equal.trans(Nat, U32.to_nat((n - t : U32)), U32.to_nat(0), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), (n - t : U32), 0, Nt.ueq((n - t : U32), 0, e)), Arr.BP.U.zero()))
  +p = SUBP(U32.to_nat(n), U32.to_nat(t), UNT(t, n, h))
  Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, Nat.is_lt(0n, Nat.sub(U32.to_nat(n), U32.to_nat(t))), False{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.sub(U32.to_nat(n), U32.to_nat(t))), True{}, p), Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), Nat.sub(U32.to_nat(n), U32.to_nat(t)), 0n, z)))

# data to take, none taken though some is left: the window ends at or
# before t
def TK2(+l: U32, +n: U32, +t: U32, +ht: {U32.is_lt(t, n) == True{} : Bool}, c2: Bool, +ec2: {U32.is_lt(l, (n - t : U32)) == c2 : Bool}, +hd: {U32.is_eq(l, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.pick(c2, l, (n - t : U32)), 0) == True{} : Bool}) -> Empty:
  match c2:
    case True{}:
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_eq(l, 0), False{}, Equal.sym(Bool, U32.is_eq(l, 0), True{}, hn), hd))
    case False{}:
      NZ(n, t, ht, hn)

def TK1(+l: U32, +n: U32, +t: U32, c1: Bool, +ec1: {U32.is_lt(t, n) == c1 : Bool}, +hd: {U32.is_eq(l, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.umin(l, Tar.pick(c1, (n - t : U32), 0)), 0) == True{} : Bool}) -> {U32.is_lt(t, n) == False{} : Bool}:
  match c1:
    case False{}:
      ec1
    case True{}:
      Empty.absurd({U32.is_lt(t, n) == False{} : Bool}, TK2(l, n, t, ec1, U32.is_lt(l, (n - t : U32)), {==}, hd, hn))

def CDT(+l: U32, +n: U32, +t: U32, +k: U32, +hd: {U32.is_eq(l, 0) == False{} : Bool}, +hn: {U32.is_eq(Tar.umin(l, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == True{} : Bool}) -> {U32.is_lt(t, Rr.pick(U32.is_lt(k, n), (n - k : U32), 0)) == False{} : Bool}:
  CLE(t, n, k, U32.is_lt(k, n), {==}, TK1(l, n, t, U32.is_lt(t, n), {==}, hd, hn))

# min(L, R) = 0 with L > 0: R = 0
def MZ(L: Nat, R: Nat, +hL: {Nat.is_eq(L, 0n) == False{} : Bool}, +e: {Nat.min(L, R) == 0n : Nat}) -> {R == 0n : Nat}:
  match L, R:
    case 0n, r:
      Arr.C1.Bool.clash.tf({r == 0n : Nat}, hL)
    case 1n+a, 0n:
      {==}
    case 1n+a, 1n+b:
      Arr.C1.Bool.clash.ft({1n+b == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.min(a, b), 0n, e))

# a U64 left to take, none taken from the window: t >= n
def TKU(c: Bool, +left: U64.U64, +t: U32, +n: U32, +ec: {U32.is_lt(t, n) == c : Bool}, +hl: {U64.is_zero(left) == False{} : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.pick(c, (n - t : U32), 0)), 0) == True{} : Bool}) -> {U32.is_lt(t, n) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +m = (n - t : U32)
      +e0 = Nt.ueq(U64.clamp(left, m), 0, hn)
      +e1 = Equal.trans(Nat, Nat.min(U64.to_nat(left), U32.to_nat(m)), U32.to_nat(U64.clamp(left, m)), 0n, Equal.sym(Nat, U32.to_nat(U64.clamp(left, m)), Nat.min(U64.to_nat(left), U32.to_nat(m)), UL.clamp(left, m)),
        Equal.trans(Nat, U32.to_nat(U64.clamp(left, m)), U32.to_nat(0), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), U64.clamp(left, m), 0, e0), Arr.BP.U.zero()))
      +hL = Equal.trans(Bool, Nat.is_eq(U64.to_nat(left), 0n), U64.is_zero(left), False{}, Equal.sym(Bool, U64.is_zero(left), Nat.is_eq(U64.to_nat(left), 0n), UL.is_zero(left)), hl)
      +e2 = MZ(U64.to_nat(left), U32.to_nat(m), hL, e1)
      +z = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(m), 0n, Equal.sym(Nat, U32.to_nat(m), Nat.sub(U32.to_nat(n), U32.to_nat(t)), SUBN(n, t, ec)), e2)
      +p = SUBP(U32.to_nat(n), U32.to_nat(t), UNT(t, n, ec))
      Empty.absurd({U32.is_lt(t, n) == False{} : Bool}, Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, Nat.is_lt(0n, Nat.sub(U32.to_nat(n), U32.to_nat(t))), False{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.sub(U32.to_nat(n), U32.to_nat(t))), True{}, p), Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), Nat.sub(U32.to_nat(n), U32.to_nat(t)), 0n, z))))

# data (or a skip) left past the window's end: at or above the cap
def CDU(+left: U64.U64, +n: U32, +t: U32, +k: U32, +hd: {U64.is_zero(left) == False{} : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == True{} : Bool}) -> {U32.is_lt(t, Rr.pick(U32.is_lt(k, n), (n - k : U32), 0)) == False{} : Bool}:
  CLE(t, n, k, U32.is_lt(k, n), {==}, TKU(U32.is_lt(t, n), left, t, n, {==}, hd, hn))

# a drop asked, as a drive request of at least 32 KiB
def RQ(+n: U32, +s: U32) -> Type:
  Sigma<&2, &2, U32, w => Sigma<&2, &2, {Rr.drop_for(n, s) == Rr.drop_for(n, w) : U32}, _ => {U32.is_le(32768, w) == True{} : Bool}>>

# at or above the cap: the drive's with no requests
def RQC(+n: U32, +s: U32, +h: {U32.is_lt(s, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)) == False{} : Bool}) -> RQ(n, s):
  (4294967295, (DM.DM(n, s, h), {==}))

# at least 32 KiB: itself
def RQF(+n: U32, +s: U32, +h: {U32.is_le(32768, s) == True{} : Bool}) -> RQ(n, s):
  (s, ({==}, h))

# The drive, a step at a time
# ---------------------------

def dnext(ds: Dr.Ds, +z: List<&2, U32>, +lim: U32) -> Dr.Ds:
  match ds:
    case Dr.DQ{q, ss, base, acc}:
      Dr.dstep(lim, q, z, ss, base, acc)
    case Dr.DEnd{acc, st}:
      Dr.DEnd{acc, st}

# m steps
def dst(m: Nat, ds: Dr.Ds, +z: List<&2, U32>, +lim: U32) -> Dr.Ds:
  match m:
    case 0n:
      ds
    case 1n+p:
      dst(p, dnext(ds, z, lim), z, lim)

# a step more is a step after
def DC(m: Nat, -ds: Dr.Ds, +z: List<&2, U32>, +lim: U32) -> {dst(1n+m, ds, z, lim) == dnext(dst(m, ds, z, lim), z, lim) : Dr.Ds}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      DC(p, dnext(ds, z, lim), z, lim)

# a stopped drive at any fuel
def DEK(F: Nat, -acc: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>, +lim: U32) -> {Dr.drive(F, Dr.DEnd{acc, st}, z, lim) == Dr.Dv{List.reverse(&2, Dr.Wv, acc), st} : Dr.Dv}:
  match F:
    case 0n:
      {==}
    case 1n+p:
      {==}

def den.e(+X: Nat, -acc: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>, +lim: U32, -R: Dr.Dv, ih: {Dr.drive(X, Dr.DEnd{acc, st}, z, lim) == R : Dr.Dv}) -> {Dr.drive(1n+X, Dr.DEnd{acc, st}, z, lim) == R : Dr.Dv}:
  Equal.trans(Dr.Dv, Dr.drive(1n+X, Dr.DEnd{acc, st}, z, lim), Dr.drive(X, Dr.DEnd{acc, st}, z, lim), R, Equal.trans(Dr.Dv, Dr.drive(1n+X, Dr.DEnd{acc, st}, z, lim), Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}, Dr.drive(X, Dr.DEnd{acc, st}, z, lim), DEK(1n+X, acc, st, z, lim), Equal.sym(Dr.Dv, Dr.drive(X, Dr.DEnd{acc, st}, z, lim), Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}, DEK(X, acc, st, z, lim))), ih)

# a drive that stopped after m steps stops there at fuel m + F
def DEN(m: Nat, ds: Dr.Ds, +z: List<&2, U32>, +lim: U32, +F: Nat, -A: List<&2, Dr.Wv>, -st: Rr.Rs, e: {dst(m, ds, z, lim) == Dr.DEnd{A, st} : Dr.Ds}) -> {Dr.drive(Nat.add(m, F), ds, z, lim) == Dr.Dv{List.reverse(&2, Dr.Wv, A), st} : Dr.Dv}:
  match m:
    case 0n:
      %Equal.sym(Dr.Ds, ds, Dr.DEnd{A, st}, e) : {Dr.drive(F, _, z, lim) == Dr.Dv{List.reverse(&2, Dr.Wv, A), st} : Dr.Dv}
      DEK(F, A, st, z, lim)
    case 1n+(+p):
      match ds:
        case Dr.DQ{q, ss, base, acc}:
          DEN(p, Dr.dstep(lim, q, z, ss, base, acc), z, lim, F, A, st, e)
        case Dr.DEnd{acc, s2}:
          den.e(Nat.add(p, F), acc, s2, z, lim, Dr.Dv{List.reverse(&2, Dr.Wv, A), st}, DEN(p, Dr.DEnd{acc, s2}, z, lim, F, A, st, e))

# The requests
# ------------

def ap(xs: List<&2, U32>, +ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Con{h, ap(t, ys)}

def APA(xs: List<&2, U32>, +w: U32, +r: List<&2, U32>) -> {ap(ap(xs, [w]), r) == ap(xs, Con{w, r}) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, ap(ap(t, [w]), r), ap(t, Con{w, r}), APA(t, w, r))

def AGA(xs: List<&2, U32>, +r: List<&2, U32>, +h1: {Dr.all_ge(xs, 32768) == True{} : Bool}, +h2: {Dr.all_ge(r, 32768) == True{} : Bool}) -> {Dr.all_ge(ap(xs, r), 32768) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+h, +t}:
      %Equal.sym(Bool, U32.is_le(32768, h), True{}, Arr.BP.and.l(U32.is_le(32768, h), Dr.all_ge(t, 32768), h1)) : {(_ && Dr.all_ge(ap(t, r), 32768)) == True{} : Bool}
      AGA(t, r, Arr.BP.and.r(U32.is_le(32768, h), Dr.all_ge(t, 32768), h1), h2)

def AG1(+w: U32, +h: {U32.is_le(32768, w) == True{} : Bool}) -> {Dr.all_ge([w], 32768) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(32768, w), True{}, h) : {(_ && True{}) == True{} : Bool}
  {==}
