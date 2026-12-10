# tar x's first window and gzip's magic: the run's test on its first window
# (Gzip.is_gzip of the window filled from offset 0 with min(size, wcap)
# bytes) is world.bend's gz_in test on the input (gralha-gzip-frame's SPEC
# ids_ok: the first two bytes are 31, 139). The window is the packed take
# of the input (WIN); with two bytes or more the window has at least two
# (the size count len64 never falls below its start: GE), so the window's
# bytes 0 and 1 (sk1's BV through BYT) are the input's (A0, A1), and the
# magic word's low 16 bits are theirs (MW0): MT (magic) and MF (none).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/bytes.bend as By
import ../../bend2-libs/proof-kit/bits.bend as Bits
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/proof/gch1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./sk1.bend as S1
import ./aw.bend as Aw

# Nat and U32 helpers
# -------------------

def UNTm(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

# a cut is no longer than asked
def TKL(xs: List<&2, U32>, k: Nat) -> {Nat.is_lt(Pk.lenn(List.take(&2, U32, xs, k)), 1n+k) == True{} : Bool}:
  match xs, k:
    case Nil{}, k:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+p:
      TKL(t, p)

def PB(+d: Nat) -> {Arr.AR.P2(2n+d) == Lk.Bd(d) : Nat}:
  {==}

# W < 4 2^d
def BDG(+W: U32, +d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h: {U32.is_lt(W, Arr.AR.A.pow(2n+d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(W), Lk.Bd(d)) == True{} : Bool}:
  +E = Equal.trans(Nat, U32.to_nat(Arr.AR.A.pow(2n+d)), Arr.AR.P2(2n+d), Lk.Bd(d), Arr.AR.pow.val(2n+d, hd), PB(d))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(W), Lk.Bd(d)), Nat.is_lt(U32.to_nat(W), U32.to_nat(Arr.AR.A.pow(2n+d))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(W), y), Lk.Bd(d), U32.to_nat(Arr.AR.A.pow(2n+d)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(2n+d)), Lk.Bd(d), E)), UNTm(W, Arr.AR.A.pow(2n+d), h))

def BD18() -> {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(18n)) == True{} : Bool}:
  BDG(Tar.wcap(), 18n, {==}, {==})

# the smaller of a and b is at most b
def MINle(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+x, 0n:
      {==}
    case 1n+x, 1n+y:
      MINle(x, y)

# both above 1: so is the smaller
def MIN2(a: Nat, b: Nat, +ha: {Nat.is_lt(1n, a) == True{} : Bool}, +hb: {Nat.is_lt(1n, b) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.min(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.min(0n, b)) == True{} : Bool}, ha)
    case 1n+a1:
      match a1:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.min(1n, b)) == True{} : Bool}, ha)
        case 1n+a2:
          match b:
            case 0n:
              Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.min(2n+a2, 0n)) == True{} : Bool}, hb)
            case 1n+b1:
              match b1:
                case 0n:
                  Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.min(2n+a2, 1n)) == True{} : Bool}, hb)
                case 1n+b2:
                  {==}

# clamp is min (the u64 law, by its proof's case lemma)
def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# The size count
# --------------

# a count step never goes down
def INC(+c: U64.U64, b: Bool, +eb: {U64.carry(c, U64.from_u32(1)) == b : Bool}) -> {Nat.is_lt(U64.to_nat(c), 1n+U64.to_nat(Bool.pick(U64.U64, b, c, U64.add(c, U64.from_u32(1))))) == True{} : Bool}:
  match b:
    case True{}:
      Nt.le.refl(U64.to_nat(c))
    case False{}:
      +C = U64.to_nat(c)
      %Equal.sym(Nat, U64.to_nat(U64.add(c, U64.from_u32(1))), Nat.add(C, U64.to_nat(U64.from_u32(1))), UP.ADDNC(c, U64.from_u32(1), eb)) : {Nat.is_lt(C, 1n+_) == True{} : Bool}
      Nt.lt.succ(C, Nat.add(C, 1n), Lk.lt.addk(C, 0n))

def INCS(+c: U64.U64) -> {Nat.is_lt(U64.to_nat(c), 1n+U64.to_nat(Tar.inc_sat(c))) == True{} : Bool}:
  INC(c, U64.carry(c, U64.from_u32(1)), {==})

# the count of xs from acc is at least acc
def GE(xs: List<&2, U32>, +acc: U64.U64) -> {Nat.is_lt(U64.to_nat(acc), 1n+U64.to_nat(Tar.len64(xs, acc))) == True{} : Bool}:
  match xs:
    case Nil{}:
      Nt.le.refl(U64.to_nat(acc))
    case Con{h, +t}:
      Nt.le.trans(U64.to_nat(acc), U64.to_nat(Tar.inc_sat(acc)), U64.to_nat(Tar.len64(t, Tar.inc_sat(acc))), INCS(acc), GE(t, Tar.inc_sat(acc)))

# two bytes or more: a size of at least 2
def FS2(+x: U32, +y: U32, +s: List<&2, U32>) -> {Nat.is_lt(1n, U64.to_nat(Tar.fsize(Con{x, Con{y, s}}))) == True{} : Bool}:
  GE(s, Tar.inc_sat(Tar.inc_sat(U64.zero())))

# The window
# ----------

# (the room stays a variable: 1048560 is never expanded)
def KWg(+x: U64.U64, +room: U32) -> {Nat.is_lt(U32.to_nat(U64.clamp(x, room)), 1n+U32.to_nat(room)) == True{} : Bool}:
  +F = U64.to_nat(x)
  +W = U32.to_nat(room)
  %Equal.sym(Nat, U32.to_nat(U64.clamp(x, room)), Nat.min(F, W), CLAMP(x, room)) : {Nat.is_lt(_, 1n+W) == True{} : Bool}
  MINle(F, W)

def KW(+z: List<&2, U32>) -> {Nat.is_lt(U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap())), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}:
  KWg(Tar.fsize(z), Tar.wcap())

def K2g(+x: U64.U64, +room: U32, +hx: {Nat.is_lt(1n, U64.to_nat(x)) == True{} : Bool}, +hr: {Nat.is_lt(1n, U32.to_nat(room)) == True{} : Bool}) -> {Nat.is_lt(1n, U32.to_nat(U64.clamp(x, room))) == True{} : Bool}:
  +F = U64.to_nat(x)
  +W = U32.to_nat(room)
  %Equal.sym(Nat, U32.to_nat(U64.clamp(x, room)), Nat.min(F, W), CLAMP(x, room)) : {Nat.is_lt(1n, _) == True{} : Bool}
  MIN2(F, W, hx, hr)

def HL(+z: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), [])), Lk.Bd(18n)) == True{} : Bool}:
  +L = Pk.lenn(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))))
  +h1 = Nt.le.trans(L, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap())), U32.to_nat(Tar.wcap()), TKL(z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), KW(z))
  +h2 = Nt.lelt(L, U32.to_nat(Tar.wcap()), Lk.Bd(18n), h1, BD18())
  %Equal.sym(Nat, Pk.lenn(Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), [])), Pk.lenn(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap())))), Lk.ro.len0(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))))) : {Nat.is_lt(_, Lk.Bd(18n)) == True{} : Bool}
  h2

def DZ0(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, U64.to_nat(U64.zero())) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# the run's first window is Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))
def WIN(+z: List<&2, U32>) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))) : Array<U32>}:
  +e0 = Equal.cong(List<&2, U32>, Array<U32>, xs => Tar.wb_go(List.take(&2, U32, xs, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, z, U64.to_nat(U64.zero())), z, DZ0(z))
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), e0, Aw.wb.new(18n, {==}, {==}, List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), HL(z)))

# with two bytes or more, the window holds both
def K2(+x: U32, +y: U32, +s: List<&2, U32>) -> {Nat.is_lt(1n, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))) == True{} : Bool}:
  K2g(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap(), FS2(x, y, s), UNTm(1, Tar.wcap(), {==}))

def A0(+x: U32, +y: U32, +s: List<&2, U32>, k: Nat, +hk: {Nat.is_lt(1n, k) == True{} : Bool}) -> {Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, k), 0n) == U32.and(x, 255) : U32}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, 0n), 0n) == U32.and(x, 255) : U32}, hk)
    case 1n+k1:
      match k1:
        case 0n:
          Arr.C1.Bool.clash.ft({Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, 1n), 0n) == U32.and(x, 255) : U32}, hk)
        case 1n+k2:
          {==}

def A1(+x: U32, +y: U32, +s: List<&2, U32>, k: Nat, +hk: {Nat.is_lt(1n, k) == True{} : Bool}) -> {Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, k), 1n) == U32.and(y, 255) : U32}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, 0n), 1n) == U32.and(y, 255) : U32}, hk)
    case 1n+k1:
      match k1:
        case 0n:
          Arr.C1.Bool.clash.ft({Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, 1n), 1n) == U32.and(y, 255) : U32}, hk)
        case 1n+k2:
          {==}

# Bytes of the packed window
# --------------------------

def bd0(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

def bd1(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# byte P of the packed list, read through BV
def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +X: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {S1.BV(Pk.packr(d, Lk.rev_onto(X, [])), j) == Lk.at(X, P) : U32}:
  +rs = Lk.rev_onto(X, [])
  +t = Pk.packr(d, rs)
  +e = Equal.trans(Array<U32> & U32, (Arr.AR.toArr(t), S1.BV(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, P)), Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), S1.BV(t, j)), S1.BA(t, j)), Lk.RDB(d, hd, rs, hl, j, P, hj, hp))
  Equal.trans(U32, S1.BV(t, j), Pk.Sp(rs, P), Lk.at(X, P), Equal.cong(Array<U32> & U32, U32, snd, (Arr.AR.toArr(t), S1.BV(t, j)), (Arr.AR.toArr(t), Pk.Sp(rs, P)), e), Lk.SPX([], X, P))

# The magic word
# --------------

law Z24:
  for a: U32
  {U32.shln(U32.shln(a, 24n), 8n) == 0 : U32}

def Z24(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or0(+w: U32) -> {U32.or(w, 0) == w : U32}:
  match w:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, x, Word.zero(32n)), x, Bits.or_zero(32n, x))

def b0m.w(+s: U32) -> {By.byte0(U32.and(255, s)) == By.byte0(s) : Word(8n)}:
  match s:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def b0m(+s: U32) -> {By.byte0(U32.and(s, 255)) == By.byte0(s) : Word(8n)}:
  Equal.trans(Word(8n), By.byte0(U32.and(s, 255)), By.byte0(U32.and(255, s)), By.byte0(s), Equal.cong(U32, Word(8n), v => By.byte0(v), U32.and(s, 255), U32.and(255, s), By.and_comm(s, 255)), b0m.w(s))

def b4c(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +e0: {a0 == b0 : Word(8n)}, +e1: {a1 == b1 : Word(8n)}, +e2: {a2 == b2 : Word(8n)}, +e3: {a3 == b3 : Word(8n)}) -> {By.b4(a0, a1, a2, a3) == By.b4(b0, b1, b2, b3) : U32}:
  Equal.trans(U32, By.b4(a0, a1, a2, a3), By.b4(b0, a1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(w, a1, a2, a3), a0, b0, e0),
    Equal.trans(U32, By.b4(b0, a1, a2, a3), By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(b0, w, a2, a3), a1, b1, e1),
      Equal.trans(U32, By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, w, a3), a2, b2, e2),
        Equal.cong(Word(8n), U32, w => By.b4(b0, b1, b2, w), a3, b3, e3))))

# the magic test's word is G0's low two bytes (word 1 is shifted out)
def MW0(+G0: U32, +G1: U32) -> {U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535) == By.b4(By.byte0(U32.and(G0, 255)), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), Word.zero(8n), Word.zero(8n)) : U32}:
  +H = U32.shln(U32.shln(G1, 24n), 8n)
  +B0 = By.byte0(G0)
  +B1 = By.byte1(G0)
  +B2 = By.byte2(G0)
  +B3 = By.byte3(G0)
  +Z = Word.zero(8n)
  +eV = Equal.trans(U32, U32.or(G0, H), U32.or(G0, 0), G0, Equal.cong(U32, U32, z => U32.or(G0, z), H, 0, Z24(G1)), or0(G0))
  +es = By.split(G0)
  +e16 = Equal.trans(U32, U32.and(U32.or(G0, H), 65535), U32.and(By.b4(B0, B1, B2, B3), 65535), By.b4(B0, B1, Z, Z), Equal.cong(U32, U32, u => U32.and(u, 65535), U32.or(G0, H), By.b4(B0, B1, B2, B3), Equal.trans(U32, U32.or(G0, H), G0, By.b4(B0, B1, B2, B3), eV, es)), H1.AND16(B0, B1, B2, B3))
  +q0 = Equal.sym(Word(8n), By.byte0(U32.and(G0, 255)), B0, b0m(G0))
  +s8 = Equal.trans(U32, U32.shrn(G0, 8n), U32.shrn(By.b4(B0, B1, B2, B3), 8n), By.b4(B1, B2, B3, Z), Equal.cong(U32, U32, u => U32.shrn(u, 8n), G0, By.b4(B0, B1, B2, B3), es), By.shr8(B0, B1, B2, B3))
  +p1 = Equal.trans(Word(8n), By.byte0(U32.shrn(G0, 8n)), By.byte0(By.b4(B1, B2, B3, Z)), B1, Equal.cong(U32, Word(8n), u => By.byte0(u), U32.shrn(G0, 8n), By.b4(B1, B2, B3, Z), s8), By.byte0_b4(B1, B2, B3, Z))
  +q1 = Equal.sym(Word(8n), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), B1, Equal.trans(Word(8n), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), By.byte0(U32.shrn(G0, 8n)), B1, b0m(U32.shrn(G0, 8n)), p1))
  +eW = b4c(B0, B1, Z, Z, By.byte0(U32.and(G0, 255)), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), Z, Z, q0, q1, {==}, {==})
  Equal.trans(U32, U32.and(U32.or(G0, H), 65535), By.b4(B0, B1, Z, Z), By.b4(By.byte0(U32.and(G0, 255)), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), Z, Z), e16, eW)

# the magic test of a packed array whose bytes 0 and 1 are c0, c1
def MAGW(+t: Arr.D.BT, +c0: U32, +c1: U32, +h0: {S1.BV(t, 0) == c0 : U32}, +h1: {S1.BV(t, 1) == c1 : U32}) -> {Gz.is_gzip(Arr.AR.toArr(t)) == (Arr.AR.toArr(t), U32.is_eq(By.b4(By.byte0(c0), By.byte0(c1), Word.zero(8n), Word.zero(8n)), 35615)) : Array<U32> & Bool}:
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +Z = Word.zero(8n)
  +X = U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535)
  +V = By.b4(By.byte0(c0), By.byte0(c1), Z, Z)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), S1.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), S1.GG(t, 1))
  +eh = b4c(By.byte0(U32.and(G0, 255)), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), Z, Z, By.byte0(c0), By.byte0(c1), Z, Z, Equal.cong(U32, Word(8n), u => By.byte0(u), S1.BV(t, 0), c0, h0), Equal.cong(U32, Word(8n), u => By.byte0(u), S1.BV(t, 1), c1, h1), {==}, {==})
  +ex = Equal.trans(U32, X, By.b4(By.byte0(U32.and(G0, 255)), By.byte0(U32.and(U32.shrn(G0, 8n), 255)), Z, Z), V, MW0(G0, G1), eh)
  +e3 = Equal.cong(U32, Array<U32> & Bool, u => (Arr.AR.toArr(t), U32.is_eq(u, 35615)), X, V, ex)
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(V, 35615)), e1,
    Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(X, 35615)), (Arr.AR.toArr(t), U32.is_eq(V, 35615)), e2, e3))

# The window's magic
# ------------------

# bytes 0 and 1 of the window of an input of two bytes or more
def W0(+x: U32, +y: U32, +s: List<&2, U32>) -> {S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 0) == U32.and(x, 255) : U32}:
  +b = BYT(18n, {==}, List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), HL(Con{x, Con{y, s}}), 0, 0n, {==}, bd0(Arr.AR.P2(18n), Arr.AR.p2.pos(18n)))
  Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 0), Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), 0n), U32.and(x, 255), b, A0(x, y, s, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap())), K2(x, y, s)))

def W1(+x: U32, +y: U32, +s: List<&2, U32>) -> {S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 1) == U32.and(y, 255) : U32}:
  +b = BYT(18n, {==}, List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), HL(Con{x, Con{y, s}}), 1, 1n, {==}, bd1(Arr.AR.P2(18n), Arr.AR.p2.pos(18n)))
  Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 1), Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), 1n), U32.and(y, 255), b, A1(x, y, s, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap())), K2(x, y, s)))

# input with gzip's magic (gz_in's ids_ok): the window has it
def MT(+z: List<&2, U32>, +h: {G.ids_ok(z) == True{} : Bool}) -> {Gz.is_gzip(Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), [])))) == (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), True{}) : Array<U32> & Bool}:
  match z:
    case Nil{}:
      Arr.C1.Bool.clash.ft({Gz.is_gzip(Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Nil{}, U32.to_nat(U64.clamp(Tar.fsize(Nil{}), Tar.wcap()))), [])))) == (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Nil{}, U32.to_nat(U64.clamp(Tar.fsize(Nil{}), Tar.wcap()))), []))), True{}) : Array<U32> & Bool}, h)
    case Con{+x, +r}:
      match r:
        case Nil{}:
          Arr.C1.Bool.clash.ft({Gz.is_gzip(Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Nil{}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Nil{}}), Tar.wcap()))), [])))) == (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Nil{}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Nil{}}), Tar.wcap()))), []))), True{}) : Array<U32> & Bool}, h)
        case Con{+y, +s}:
          +hx = Nt.ueq(x, 31, Arr.BP.and.l(U32.is_eq(x, 31), U32.is_eq(y, 139), h))
          +hy = Nt.ueq(y, 139, Arr.BP.and.r(U32.is_eq(x, 31), U32.is_eq(y, 139), h))
          +h0 = Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 0), U32.and(x, 255), 31, W0(x, y, s), Equal.cong(U32, U32, u => U32.and(u, 255), x, 31, hx))
          +h1 = Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 1), U32.and(y, 255), 139, W1(x, y, s), Equal.cong(U32, U32, u => U32.and(u, 255), y, 139, hy))
          MAGW(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, U32.to_nat(U64.clamp(Tar.fsize(Con{x, Con{y, s}}), Tar.wcap()))), [])), 31, 139, h0, h1)

# ... and the run's window term
def MTW(+z: List<&2, U32>, +h: {G.ids_ok(z) == True{} : Bool}) -> {Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)) == (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), True{}) : Array<U32> & Bool}:
  Equal.trans(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), Gz.is_gzip(Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), [])))), (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), True{}), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gz.is_gzip(a), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), WIN(z)), MT(z, h))
