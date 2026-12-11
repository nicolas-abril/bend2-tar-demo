# The gzip source's state (Rr.Gs) as Data: every Gs is up(d) of a GsD d
# (MGS), its arrays Data trees (sk1's MIR), as em.bend's MIRL does for
# sinks. A walk proof that both hands the source on (it is linear) and
# runs the drive from it (gz1's GW) uses up(d) twice.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/window.bend as Wd
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ./sk1.bend as S1

type HufD is Data:
  HufD{cnt: Arr.D.BT, sym: Arr.D.BT, fast: Arr.D.BT}

type HsD is Data:
  HsD{lit: HufD, dst: HufD}

type PhD is Data:
  PHeadD{}
  PHufD{hs: HsD}
  PStoD{left: U32}
  PEndD{}
  PFullD{ph: PhD}
  PInD{ph: PhD}

type BrD is Data:
  BrD{a: Arr.D.BT, pos: U32, n: U32, buf: U32, cnt: U32}

type WzD is Data:
  WzD{br: BrD, out: Arr.D.BT, pos: U32, ph: PhD, last: Bool}

type AtD is Data:
  AMemD{}
  ATrlD{}
  AHdrD{}
  AFirstD{}
  AScanD{flg: U32, hp: Rr.Hp}

type RsD is Data:
  RGoD{}
  RFullD{}
  RInD{}
  RDoneD{}
  RBadCrcD{}
  RBadSizeD{}
  RBadDataD{}

type RdD is Data:
  RdD{z: WzD, crc: U32, cnt: U32, total: U32, from: U32, at: AtD, eof: Bool, st: RsD}

type GsD is Data:
  GsD{r: RdD, g: Rr.Gi}

# Up
# --

def uhuf(+d: HufD) -> D.Huf:
  match d:
    case HufD{+c, +s, +f}:
      D.Huf{Arr.AR.toArr(c), Arr.AR.toArr(s), Arr.AR.toArr(f)}

def uhs(+d: HsD) -> D.Hs:
  match d:
    case HsD{+l, +r}:
      D.Hs{uhuf(l), uhuf(r)}

def uph(+d: PhD) -> Wd.Ph:
  match d:
    case PHeadD{}:
      Wd.PHead{}
    case PHufD{+hs}:
      Wd.PHuf{uhs(hs)}
    case PStoD{+left}:
      Wd.PSto{left}
    case PEndD{}:
      Wd.PEnd{}
    case PFullD{+ph}:
      Wd.PFull{uph(ph)}
    case PInD{+ph}:
      Wd.PIn{uph(ph)}

def ubr(+d: BrD) -> D.Br:
  match d:
    case BrD{+a, +pos, +n, +buf, +cnt}:
      D.Br{Arr.AR.toArr(a), pos, n, buf, cnt}

def uwz(+d: WzD) -> Wd.Wz:
  match d:
    case WzD{+br, +out, +pos, +ph, +last}:
      Wd.Wz{ubr(br), Arr.AR.toArr(out), pos, uph(ph), last}

def uat(+d: AtD) -> Rr.At:
  match d:
    case AMemD{}:
      Rr.AMem{}
    case ATrlD{}:
      Rr.ATrl{}
    case AHdrD{}:
      Rr.AHdr{}
    case AFirstD{}:
      Rr.AFirst{}
    case AScanD{flg, hp}:
      Rr.AScan{flg, hp}

def urs(+d: RsD) -> Rr.Rs:
  match d:
    case RGoD{}:
      Rr.RGo{}
    case RFullD{}:
      Rr.RFull{}
    case RInD{}:
      Rr.RIn{}
    case RDoneD{}:
      Rr.RDone{}
    case RBadCrcD{}:
      Rr.RBadCrc{}
    case RBadSizeD{}:
      Rr.RBadSize{}
    case RBadDataD{}:
      Rr.RBadData{}

def urd(+d: RdD) -> Rr.Rd:
  match d:
    case RdD{+z, +crc, +cnt, +total, +from, +at, +eof, +st}:
      Rr.Rd{uwz(z), crc, cnt, total, from, uat(at), eof, urs(st)}

def up(+d: GsD) -> Rr.Gs:
  match d:
    case GsD{+r, +g}:
      Rr.Gs{urd(r), g}

# Mirrors
# -------

def mhuf.k(-c: Array<U32>, -s: Array<U32>, -f: Array<U32>, rc: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == c : Array<U32>}>, rs: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == s : Array<U32>}>, rf: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == f : Array<U32>}>)
    -> Sigma<&2, &2, HufD, d => {uhuf(d) == D.Huf{c, s, f} : D.Huf}>:
  match rc:
    case (+tc, +ec):
      match rs:
        case (+ts, +es):
          match rf:
            case (+tf, +ef):
              %ec : Sigma<&2, &2, HufD, d => {uhuf(d) == D.Huf{_, s, f} : D.Huf}>
              %es : Sigma<&2, &2, HufD, d => {uhuf(d) == D.Huf{Arr.AR.toArr(tc), _, f} : D.Huf}>
              %ef : Sigma<&2, &2, HufD, d => {uhuf(d) == D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), _} : D.Huf}>
              (HufD{tc, ts, tf}, {==})

def MHUF(h: D.Huf) -> Sigma<&2, &2, HufD, d => {uhuf(d) == h : D.Huf}>:
  match h:
    case D.Huf{c, s, f}:
      mhuf.k(c, s, f, S1.MIR(c), S1.MIR(s), S1.MIR(f))

def mhs.k(-l: D.Huf, -r: D.Huf, rl: Sigma<&2, &2, HufD, d => {uhuf(d) == l : D.Huf}>, rr: Sigma<&2, &2, HufD, d => {uhuf(d) == r : D.Huf}>) -> Sigma<&2, &2, HsD, d => {uhs(d) == D.Hs{l, r} : D.Hs}>:
  match rl:
    case (+dl, +el):
      match rr:
        case (+dr, +er):
          %el : Sigma<&2, &2, HsD, d => {uhs(d) == D.Hs{_, r} : D.Hs}>
          %er : Sigma<&2, &2, HsD, d => {uhs(d) == D.Hs{uhuf(dl), _} : D.Hs}>
          (HsD{dl, dr}, {==})

def MHS(h: D.Hs) -> Sigma<&2, &2, HsD, d => {uhs(d) == h : D.Hs}>:
  match h:
    case D.Hs{l, r}:
      mhs.k(l, r, MHUF(l), MHUF(r))

def mph.h(-hs: D.Hs, r: Sigma<&2, &2, HsD, d => {uhs(d) == hs : D.Hs}>) -> Sigma<&2, &2, PhD, d => {uph(d) == Wd.PHuf{hs} : Wd.Ph}>:
  match r:
    case (+d, +e):
      %e : Sigma<&2, &2, PhD, x => {uph(x) == Wd.PHuf{_} : Wd.Ph}>
      (PHufD{d}, {==})

def mph.f(-p: Wd.Ph, r: Sigma<&2, &2, PhD, d => {uph(d) == p : Wd.Ph}>) -> Sigma<&2, &2, PhD, d => {uph(d) == Wd.PFull{p} : Wd.Ph}>:
  match r:
    case (+d, +e):
      %e : Sigma<&2, &2, PhD, x => {uph(x) == Wd.PFull{_} : Wd.Ph}>
      (PFullD{d}, {==})

def mph.i(-p: Wd.Ph, r: Sigma<&2, &2, PhD, d => {uph(d) == p : Wd.Ph}>) -> Sigma<&2, &2, PhD, d => {uph(d) == Wd.PIn{p} : Wd.Ph}>:
  match r:
    case (+d, +e):
      %e : Sigma<&2, &2, PhD, x => {uph(x) == Wd.PIn{_} : Wd.Ph}>
      (PInD{d}, {==})

def MPH(p: Wd.Ph) -> Sigma<&2, &2, PhD, d => {uph(d) == p : Wd.Ph}>:
  match p:
    case Wd.PHead{}:
      (PHeadD{}, {==})
    case Wd.PHuf{hs}:
      mph.h(hs, MHS(hs))
    case Wd.PSto{+left}:
      (PStoD{left}, {==})
    case Wd.PEnd{}:
      (PEndD{}, {==})
    case Wd.PFull{ph}:
      mph.f(ph, MPH(ph))
    case Wd.PIn{ph}:
      mph.i(ph, MPH(ph))

def mbr.k(-a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +cnt: U32, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> Sigma<&2, &2, BrD, d => {ubr(d) == D.Br{a, pos, n, buf, cnt} : D.Br}>:
  match r:
    case (+t, +e):
      %e : Sigma<&2, &2, BrD, d => {ubr(d) == D.Br{_, pos, n, buf, cnt} : D.Br}>
      (BrD{t, pos, n, buf, cnt}, {==})

def MBR(b: D.Br) -> Sigma<&2, &2, BrD, d => {ubr(d) == b : D.Br}>:
  match b:
    case D.Br{a, +pos, +n, +buf, +cnt}:
      mbr.k(a, pos, n, buf, cnt, S1.MIR(a))

def mwz.k(-br: D.Br, -out: Array<U32>, +pos: U32, -ph: Wd.Ph, +last: Bool, rb: Sigma<&2, &2, BrD, d => {ubr(d) == br : D.Br}>, ro: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == out : Array<U32>}>, rp: Sigma<&2, &2, PhD, d => {uph(d) == ph : Wd.Ph}>)
    -> Sigma<&2, &2, WzD, d => {uwz(d) == Wd.Wz{br, out, pos, ph, last} : Wd.Wz}>:
  match rb:
    case (+db, +eb):
      match ro:
        case (+to, +eo):
          match rp:
            case (+dp, +ep):
              %eb : Sigma<&2, &2, WzD, d => {uwz(d) == Wd.Wz{_, out, pos, ph, last} : Wd.Wz}>
              %eo : Sigma<&2, &2, WzD, d => {uwz(d) == Wd.Wz{ubr(db), _, pos, ph, last} : Wd.Wz}>
              %ep : Sigma<&2, &2, WzD, d => {uwz(d) == Wd.Wz{ubr(db), Arr.AR.toArr(to), pos, _, last} : Wd.Wz}>
              (WzD{db, to, pos, dp, last}, {==})

def MWZ(z: Wd.Wz) -> Sigma<&2, &2, WzD, d => {uwz(d) == z : Wd.Wz}>:
  match z:
    case Wd.Wz{br, out, +pos, ph, +last}:
      mwz.k(br, out, pos, ph, last, MBR(br), S1.MIR(out), MPH(ph))

def MAT(a: Rr.At) -> Sigma<&2, &2, AtD, d => {uat(d) == a : Rr.At}>:
  match a:
    case Rr.AMem{}:
      (AMemD{}, {==})
    case Rr.ATrl{}:
      (ATrlD{}, {==})
    case Rr.AHdr{}:
      (AHdrD{}, {==})
    case Rr.AFirst{}:
      (AFirstD{}, {==})
    case Rr.AScan{+flg, +hp}:
      (AScanD{flg, hp}, {==})

def MRS(s: Rr.Rs) -> Sigma<&2, &2, RsD, d => {urs(d) == s : Rr.Rs}>:
  match s:
    case Rr.RGo{}:
      (RGoD{}, {==})
    case Rr.RFull{}:
      (RFullD{}, {==})
    case Rr.RIn{}:
      (RInD{}, {==})
    case Rr.RDone{}:
      (RDoneD{}, {==})
    case Rr.RBadCrc{}:
      (RBadCrcD{}, {==})
    case Rr.RBadSize{}:
      (RBadSizeD{}, {==})
    case Rr.RBadData{}:
      (RBadDataD{}, {==})

def mrd.k(-z: Wd.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof: Bool, -st: Rr.Rs, rz: Sigma<&2, &2, WzD, d => {uwz(d) == z : Wd.Wz}>, ra: Sigma<&2, &2, AtD, d => {uat(d) == at : Rr.At}>, rs: Sigma<&2, &2, RsD, d => {urs(d) == st : Rr.Rs}>)
    -> Sigma<&2, &2, RdD, d => {urd(d) == Rr.Rd{z, crc, cnt, total, from, at, eof, st} : Rr.Rd}>:
  match rz:
    case (+dz, +ez):
      match ra:
        case (+da, +ea):
          match rs:
            case (+ds, +es):
              %ez : Sigma<&2, &2, RdD, d => {urd(d) == Rr.Rd{_, crc, cnt, total, from, at, eof, st} : Rr.Rd}>
              %ea : Sigma<&2, &2, RdD, d => {urd(d) == Rr.Rd{uwz(dz), crc, cnt, total, from, _, eof, st} : Rr.Rd}>
              %es : Sigma<&2, &2, RdD, d => {urd(d) == Rr.Rd{uwz(dz), crc, cnt, total, from, uat(da), eof, _} : Rr.Rd}>
              (RdD{dz, crc, cnt, total, from, da, eof, ds}, {==})

def MRD(r: Rr.Rd) -> Sigma<&2, &2, RdD, d => {urd(d) == r : Rr.Rd}>:
  match r:
    case Rr.Rd{z, +crc, +cnt, +total, +from, at, +eof, st}:
      mrd.k(z, crc, cnt, total, from, at, eof, st, MWZ(z), MAT(at), MRS(st))

def mgs.k(-r: Rr.Rd, +g: Rr.Gi, rr: Sigma<&2, &2, RdD, d => {urd(d) == r : Rr.Rd}>) -> Sigma<&2, &2, GsD, d => {up(d) == Rr.Gs{r, g} : Rr.Gs}>:
  match rr:
    case (+dr, +er):
      %er : Sigma<&2, &2, GsD, d => {up(d) == Rr.Gs{_, g} : Rr.Gs}>
      (GsD{dr, g}, {==})

# Exported: every source state is up of a Data one
def MGS(s: Rr.Gs) -> Sigma<&2, &2, GsD, d => {up(d) == s : Rr.Gs}>:
  match s:
    case Rr.Gs{r, +g}:
      mgs.k(r, g, MRD(r))

# The want
# --------

type WantD is Data:
  WHeadD{t: U32}
  WDataD{name: String, left: U64.U64, t: U32, pad: U32}
  WSkipD{left: U64.U64, t: U32, pad: U32}
  WEndD{}
  WMetaD{m: Tar.Mx, t: U32}

def uw(+d: WantD) -> Tar.Want:
  match d:
    case WHeadD{+t}:
      Tar.WHead{t}
    case WDataD{+name, +left, +t, +pad}:
      Tar.WData{name, left, t, pad}
    case WSkipD{+left, +t, +pad}:
      Tar.WSkip{left, t, pad}
    case WEndD{}:
      Tar.WEnd{}
    case WMetaD{+m, +t}:
      Tar.WMeta{m, t}

# Exported: every want is uw of a Data one
def MW(w: Tar.Want) -> Sigma<&2, &2, WantD, d => {uw(d) == w : Tar.Want}>:
  match w:
    case Tar.WHead{+t}:
      (WHeadD{t}, {==})
    case Tar.WData{+name, +left, +t, +pad}:
      (WDataD{name, left, t, pad}, {==})
    case Tar.WSkip{+left, +t, +pad}:
      (WSkipD{left, t, pad}, {==})
    case Tar.WEnd{}:
      (WEndD{}, {==})
    case Tar.WMeta{+m, +t}:
      (WMetaD{m, t}, {==})
