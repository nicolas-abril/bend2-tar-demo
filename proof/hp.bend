# Ustar's header reader keeps its array: header_at_x of any array (every
# array is toArr of a Data tree t, ustar's wb.bend MIR) answers a header
# holding that same array (HX), whatever bytes it reads. tar x hands the
# window back to the gzip source after reading headers in it, and the
# source's next window depends on the array's bytes (its history), so the
# walk on damaged input is the drive's only if the reads keep the array.
# Each reader below is mirrored over t (hsm, hzm, hkm: Array.get is GG,
# Words.byte_at is BAM) and each header step answers an HD, a Hdr's Data
# fields, beside toArr(t) (HK).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64

# The loops
# ---------

def hsm(+t: Arr.D.BT, k: Nat, +acc: String, +j: U32) -> String:
  match k:
    case 0n:
      acc
    case 1n+p:
      hsm(t, p, SCon{Chr{WB.MB(t, U32.to_nat(j))}, acc}, (j + 1 : U32))

def HS(+t: Arr.D.BT, k: Nat, +acc: String, +j: U32) -> {Ustar.hs_loop(k, Ustar.Hs2{Arr.AR.toArr(t), acc}, j) == Ustar.Hs2{Arr.AR.toArr(t), hsm(t, k, acc, j)} : Ustar.Hs2}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat(j))), WB.BAM(t, j, U32.to_nat(j), {==})) : {Ustar.hs_loop(p, Ustar.hs_cons(_, acc), (j + 1 : U32)) == Ustar.Hs2{Arr.AR.toArr(t), hsm(t, 1n+p, acc, j)} : Ustar.Hs2}
      HS(t, p, SCon{Chr{WB.MB(t, U32.to_nat(j))}, acc}, (j + 1 : U32))

# the string bytes_str reads
def SS(+t: Arr.D.BT, +off: U32, +n: U32) -> String:
  Ustar.srev(hsm(t, U32.to_nat(n), "", off), "")

def BS(+t: Arr.D.BT, +off: U32, +n: U32) -> {Ustar.bytes_str(Arr.AR.toArr(t), off, n) == (Arr.AR.toArr(t), SS(t, off, n)) : Array<U32> & String}:
  %Equal.sym(Ustar.Hs2, Ustar.hs_loop(U32.to_nat(n), Ustar.Hs2{Arr.AR.toArr(t), ""}, off), Ustar.Hs2{Arr.AR.toArr(t), hsm(t, U32.to_nat(n), "", off)}, HS(t, U32.to_nat(n), "", off)) : {Ustar.hs_of(_) == (Arr.AR.toArr(t), SS(t, off, n)) : Array<U32> & String}
  {==}

def hzm(+t: Arr.D.BT, k: Nat, +z: Bool, +q: U32) -> Bool:
  match k:
    case 0n:
      z
    case 1n+p:
      hzm(t, p, z && U32.is_eq(Arr.D.bt.get(t, q), 0), (q + 1 : U32))

def HZ(+t: Arr.D.BT, k: Nat, +z: Bool, +q: U32) -> {Ustar.hz_loop(k, Ustar.Hz{Arr.AR.toArr(t), z}, q) == Ustar.Hz{Arr.AR.toArr(t), hzm(t, k, z, q)} : Ustar.Hz}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), WB.GG(t, q)) : {Ustar.hz_loop(p, Ustar.hz_at(_, z), (q + 1 : U32)) == Ustar.Hz{Arr.AR.toArr(t), hzm(t, 1n+p, z, q)} : Ustar.Hz}
      HZ(t, p, z && U32.is_eq(Arr.D.bt.get(t, q), 0), (q + 1 : U32))

def hkm(+t: Arr.D.BT, k: Nat, +s: U32, +j: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      hkm(t, p, (s + WB.MB(t, U32.to_nat(j)) : U32), (j + 1 : U32))

def HKL(+t: Arr.D.BT, k: Nat, +s: U32, +j: U32) -> {Ustar.hk_loop(k, Ustar.Hk{Arr.AR.toArr(t), s}, j) == Ustar.Hk{Arr.AR.toArr(t), hkm(t, k, s, j)} : Ustar.Hk}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat(j))), WB.BAM(t, j, U32.to_nat(j), {==})) : {Ustar.hk_loop(p, Ustar.hk_add(_, s), (j + 1 : U32)) == Ustar.Hk{Arr.AR.toArr(t), hkm(t, 1n+p, s, j)} : Ustar.Hk}
      HKL(t, p, (s + WB.MB(t, U32.to_nat(j)) : U32), (j + 1 : U32))

# Headers
# -------

type HD is Data:
  HD{name: String, size: U64.U64, kind: U32, off: U32, end: Bool}

def hmk(a: Array<U32>, d: HD) -> Ustar.Hdr:
  match d:
    case HD{name, size, kind, off, end}:
      Ustar.Hdr{a, name, size, kind, off, end}

# h holds toArr(t)
def HK(+t: Arr.D.BT, h: Ustar.Hdr) -> Type:
  Sigma<&2, &2, HD, d => {h == hmk(Arr.AR.toArr(t), d) : Ustar.Hdr}>

def HSZ(+t: Arr.D.BT, +ds: String, +name: String, +off: U32) -> HK(t, Ustar.hdr_size((Arr.AR.toArr(t), ds), name, off)):
  %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), (off + 156 : U32)), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat((off + 156 : U32)))), WB.BAM(t, (off + 156 : U32), U32.to_nat((off + 156 : U32)), {==})) : HK(t, Ustar.hdr_kind(_, name, Ustar.size_num(Ustar.head_digit(ds), ds), off))
  (HD{name, Ustar.size_num(Ustar.head_digit(ds), ds), WB.MB(t, U32.to_nat((off + 156 : U32))), off, False{}}, {==})

def HPRE(+t: Arr.D.BT, +raw: String, +name: String, +off: U32) -> HK(t, Ustar.hdr_pre((Arr.AR.toArr(t), raw), name, off)):
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), (off + 124 : U32), 12), (Arr.AR.toArr(t), SS(t, (off + 124 : U32), 12)), BS(t, (off + 124 : U32), 12)) : HK(t, Ustar.hdr_size(_, Ustar.hdr_path(name, Ustar.cstr(raw, "", Ustar.head_is(raw, 0))), off))
  HSZ(t, SS(t, (off + 124 : U32), 12), Ustar.hdr_path(name, Ustar.cstr(raw, "", Ustar.head_is(raw, 0))), off)

def HPRE0(z: Bool, +t: Arr.D.BT, +name: String, +off: U32) -> HK(t, Ustar.hdr_pre0(z, Arr.AR.toArr(t), name, off)):
  match z:
    case True{}:
      %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), (off + 124 : U32), 12), (Arr.AR.toArr(t), SS(t, (off + 124 : U32), 12)), BS(t, (off + 124 : U32), 12)) : HK(t, Ustar.hdr_size(_, name, off))
      HSZ(t, SS(t, (off + 124 : U32), 12), name, off)
    case False{}:
      %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), (off + 345 : U32), 155), (Arr.AR.toArr(t), SS(t, (off + 345 : U32), 155)), BS(t, (off + 345 : U32), 155)) : HK(t, Ustar.hdr_pre(_, name, off))
      HPRE(t, SS(t, (off + 345 : U32), 155), name, off)

def HNAME(+t: Arr.D.BT, +raw: String, +off: U32) -> HK(t, Ustar.hdr_name((Arr.AR.toArr(t), raw), off)):
  %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), (off + 345 : U32)), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat((off + 345 : U32)))), WB.BAM(t, (off + 345 : U32), U32.to_nat((off + 345 : U32)), {==})) : HK(t, Ustar.hdr_pfx(_, Ustar.cstr(raw, "", Ustar.head_is(raw, 0)), off))
  HPRE0(U32.is_eq(WB.MB(t, U32.to_nat((off + 345 : U32))), 0), t, Ustar.cstr(raw, "", Ustar.head_is(raw, 0)), off)

def HOK(ok: Bool, +t: Arr.D.BT, +off: U32) -> HK(t, Ustar.hdr_ok(ok, Arr.AR.toArr(t), off)):
  match ok:
    case True{}:
      %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), off, 100), (Arr.AR.toArr(t), SS(t, off, 100)), BS(t, off, 100)) : HK(t, Ustar.hdr_name(_, off))
      HNAME(t, SS(t, off, 100), off)
    case False{}:
      (HD{"", U64.zero(), Ustar.bad_kind(), off, False{}}, {==})

def HSUM(+t: Arr.D.BT, +sum: U32, +off: U32) -> HK(t, Ustar.hdr_sum((Arr.AR.toArr(t), sum), off)):
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), (off + 148 : U32), 8), (Arr.AR.toArr(t), SS(t, (off + 148 : U32), 8)), BS(t, (off + 148 : U32), 8)) : HK(t, Ustar.hdr_cmp(_, sum, off))
  HOK(Ustar.sum_ok(SS(t, (off + 148 : U32), 8), sum), t, off)

def HLIVE(zero: Bool, +t: Arr.D.BT, +off: U32) -> HK(t, Ustar.hdr_live((Arr.AR.toArr(t), zero), off)):
  match zero:
    case True{}:
      (HD{"", U64.zero(), 0, off, True{}}, {==})
    case False{}:
      %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(t), 0}, off), Ustar.Hk{Arr.AR.toArr(t), hkm(t, 148n, 0, off)}, HKL(t, 148n, 0, off)) : HK(t, Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off))
      %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(t), Ustar.ssum("        ", hkm(t, 148n, 0, off))}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(t), hkm(t, 356n, Ustar.ssum("        ", hkm(t, 148n, 0, off)), (off + 156 : U32))}, HKL(t, 356n, Ustar.ssum("        ", hkm(t, 148n, 0, off)), (off + 156 : U32))) : HK(t, Ustar.hdr_sum(Ustar.hk_of(_), off))
      HSUM(t, hkm(t, 356n, Ustar.ssum("        ", hkm(t, 148n, 0, off)), (off + 156 : U32)), off)

def HGO(past: Bool, +t: Arr.D.BT, +off: U32) -> HK(t, Ustar.hdr_go(Arr.AR.toArr(t), off, past)):
  match past:
    case True{}:
      (HD{"", U64.zero(), 0, off, True{}}, {==})
    case False{}:
      %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(t), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(t), hzm(t, 128n, True{}, (off >> 2n : U32))}, HZ(t, 128n, True{}, (off >> 2n : U32))) : HK(t, Ustar.hdr_live(Ustar.hz_of(_), off))
      HLIVE(hzm(t, 128n, True{}, (off >> 2n : U32)), t, off)

# header_at keeps the array
def HAT(+t: Arr.D.BT, +off: U32, +n: U32) -> HK(t, Ustar.header_at(Arr.AR.toArr(t), off, n)):
  HGO(U32.is_ge((off + 512 : U32), (n + 1 : U32)), t, off)

# Pax
# ---

def HREN(+t: Arr.D.BT, +p: String, -h: Ustar.Hdr, r: HK(t, h)) -> HK(t, Ustar.hx_rename(p, h)):
  match r:
    case (+d, +e):
      match d:
        case HD{+name, +size, +kind, +off, +end}:
          %Equal.sym(Ustar.Hdr, h, hmk(Arr.AR.toArr(t), HD{name, size, kind, off, end}), e) : HK(t, Ustar.hx_rename(p, _))
          (HD{Ustar.pick_s(String.eq(p, ""), name, p), size, kind, off, end}, {==})

# the size= record's value over a kept header
def HRZ(+t: Arr.D.BT, +z: U64.U64, ov: Bool, -h: Ustar.Hdr, r: HK(t, h)) -> HK(t, Ustar.hx_resize((z, ov), h)):
  match ov:
    case False{}:
      match r:
        case (+d, +e):
          match d:
            case HD{+name, +size, +kind, +off, +end}:
              %Equal.sym(Ustar.Hdr, h, hmk(Arr.AR.toArr(t), HD{name, size, kind, off, end}), e) : HK(t, Ustar.hx_resize((z, False{}), _))
              (HD{name, z, kind, off, end}, {==})
    case True{}:
      match r:
        case (+d, +e):
          match d:
            case HD{+name, +size, +kind, +off, +end}:
              %Equal.sym(Ustar.Hdr, h, hmk(Arr.AR.toArr(t), HD{name, size, kind, off, end}), e) : HK(t, Ustar.hx_resize((z, True{}), _))
              (HD{"", U64.zero(), Ustar.bad_kind(), off, False{}}, {==})

def HRES(+t: Arr.D.BT, v: U64.U64 & Bool, -h: Ustar.Hdr, r: HK(t, h)) -> HK(t, Ustar.hx_resize(v, h)):
  match v:
    case (z, ov):
      HRZ(t, z, ov, h, r)

def HSI(+t: Arr.D.BT, empty: Bool, +z: String, -h: Ustar.Hdr, r: HK(t, h)) -> HK(t, Ustar.hx_size_if(empty, z, h)):
  match empty:
    case True{}:
      r
    case False{}:
      HRES(t, Ustar.undec(z, U64.zero(), False{}, Ustar.head_digit_dec(z)), h, r)

# x: the records, then the header after the block, renamed and resized
def HXN(+t: Arr.D.BT, +off: U32, +m: U32, +next: U32, +n: U32) -> HK(t, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), m), next, n)):
  +S = SS(t, (off + 512 : U32), m)
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), m), (Arr.AR.toArr(t), S), BS(t, (off + 512 : U32), m)) : HK(t, Ustar.hx_name(_, next, n))
  HSI(t, String.eq(Ustar.pax_size(String.length(S), S, ""), ""), Ustar.pax_size(String.length(S), S, ""), Ustar.hx_rename(Ustar.pax_path(String.length(S), S, ""), Ustar.header_at(Arr.AR.toArr(t), next, n)),
    HREN(t, Ustar.pax_path(String.length(S), S, ""), Ustar.header_at(Arr.AR.toArr(t), next, n), HAT(t, next, n)))

# hx_cut and hx_post keep the array (a header past the window: more_kind)
def HCUT(c: Bool, +t: Arr.D.BT, +name: String, +size: U64.U64, +kind: U32, +off: U32, +end: Bool, +xoff: U32) -> HK(t, Ustar.hx_cut(c, Arr.AR.toArr(t), name, size, kind, off, end, xoff)):
  match c:
    case True{}:
      (HD{"", U64.zero(), Ustar.more_kind(), xoff, False{}}, {==})
    case False{}:
      (HD{name, size, kind, off, end}, {==})

def HPOST(+t: Arr.D.BT, +xoff: U32, -h: Ustar.Hdr, r: HK(t, h)) -> HK(t, Ustar.hx_post(xoff, h)):
  match r:
    case (+d, +e):
      match d:
        case HD{+name, +size, +kind, +off, +end}:
          %Equal.sym(Ustar.Hdr, h, hmk(Arr.AR.toArr(t), HD{name, size, kind, off, end}), e) : HK(t, Ustar.hx_post(xoff, _))
          HCUT(end || U32.is_eq(kind, 120) || U32.is_eq(kind, 103), t, name, size, kind, off, end, xoff)

# a header kept, classified and read on (ih: hx_kind on any class)
def HXG(+p: Nat, +t: Arr.D.BT, -h: Ustar.Hdr, +n: U32, r: HK(t, h), ih: @x: Bool -> @g: Bool -> @+name: String -> @+size: U64.U64 -> @+kind: U32 -> @+off: U32 -> @+end: Bool -> HK(t, Ustar.hx_kind(p, Ustar.Hx{x, g, Arr.AR.toArr(t), name, size, kind, off, end}, n))) -> HK(t, Ustar.hx_kind(p, Ustar.hx_class(h), n)):
  match r:
    case (+d, +e):
      match d:
        case HD{+name, +size, +kind, +off, +end}:
          %Equal.sym(Ustar.Hdr, h, hmk(Arr.AR.toArr(t), HD{name, size, kind, off, end}), e) : HK(t, Ustar.hx_kind(p, Ustar.hx_class(_), n))
          ih(U32.is_eq(kind, 120), U32.is_eq(kind, 103), name, size, kind, off, end)

# a g header's next: past the window (more_kind at off), or read on
def HGN(past: Bool, +p: Nat, +t: Arr.D.BT, +nx: U32, +off: U32, +n: U32, ih: @x: Bool -> @g: Bool -> @+name: String -> @+size: U64.U64 -> @+kind: U32 -> @+off: U32 -> @+end: Bool -> HK(t, Ustar.hx_kind(p, Ustar.Hx{x, g, Arr.AR.toArr(t), name, size, kind, off, end}, n))) -> HK(t, Ustar.hx_kind(p, Ustar.hx_gnext(past, Arr.AR.toArr(t), nx, off, n), n)):
  match past:
    case True{}:
      ih(False{}, False{}, "", U64.zero(), Ustar.more_kind(), off, False{})
    case False{}:
      HXG(p, t, Ustar.header_at(Arr.AR.toArr(t), nx, n), n, HAT(t, nx, n), ih)

def HXK(fuel: Nat, +t: Arr.D.BT, x: Bool, g: Bool, +name: String, +size: U64.U64, +kind: U32, +off: U32, +end: Bool, +n: U32) -> HK(t, Ustar.hx_kind(fuel, Ustar.Hx{x, g, Arr.AR.toArr(t), name, size, kind, off, end}, n)):
  match fuel:
    case 0n:
      (HD{name, size, kind, off, end}, {==})
    case 1n+(+p):
      match x:
        case True{}:
          HPOST(t, off, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(size, U64.from_u32(n)), U64.clamp(size, n), 0)), Ustar.hx_next(off, U64.clamp(size, n)), n), HXN(t, off, Ustar.pick(U64.le(size, U64.from_u32(n)), U64.clamp(size, n), 0), Ustar.hx_next(off, U64.clamp(size, n)), n))
        case False{}:
          match g:
            case True{}:
              HGN(U32.is_ge((Ustar.hx_next(off, U64.clamp(size, n)) + 512 : U32), (n + 1 : U32)), p, t, Ustar.hx_next(off, U64.clamp(size, n)), off, n, x2 => g2 => nm => sz => kd => of => en => HXK(p, t, x2, g2, nm, sz, kd, of, en, n))
            case False{}:
              (HD{name, size, kind, off, end}, {==})

# Exported: header_at_x of toArr(t) holds toArr(t)
def HX(+t: Arr.D.BT, +off: U32, +n: U32) -> HK(t, Ustar.header_at_x(Arr.AR.toArr(t), off, n)):
  HXG(1n+U32.to_nat((n / 512 : U32)), t, Ustar.header_at(Arr.AR.toArr(t), off, n), n, HAT(t, off, n), x2 => g2 => nm => sz => kd => of => en => HXK(1n+U32.to_nat((n / 512 : U32)), t, x2, g2, nm, sz, kd, of, en, n))
