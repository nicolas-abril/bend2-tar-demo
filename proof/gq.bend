# tar x -z of good input: the drive's invariant. gzip-frame proved
# source_complete by an invariant of the drive's states (proof/gd1.bend's
# GQ): kept by a drive step (gd9's DSTEP), read out at the end (gdr's DRV).
# The round trip carries it (gq) in place of the bare read-out (gz1's gd),
# for one more fact: a window the reader shows holds at most lim bytes (its
# output window, R4.OW), so a header read in it sees a large window (ustar's
# read_head wants BL.large). NB: GQ at a window GWin{a, n, eof, s} gives n
# <= lim, through GOI (the reader stopped at RFull or RDone, at any place,
# with its output window's position pos at most lim: wpos).
import Base
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/proof/gd1.bend as Gq
import ../../bend2-libs/gzip-frame/proof/gd9.bend as G9
import ../../bend2-libs/gzip-frame/proof/gs0.bend as G0
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gsc.bend as Gc
import ../../bend2-libs/deflate/window.bend as Wn
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/proof/spec.bend as S
import ../../bend2-libs/deflate/proof/hblock.bend as Hb
import ../../bend2-libs/deflate/proof/outbuf.bend as Ob
import ../../bend2-libs/deflate/proof/wstep.bend as Ws
import ../../bend2-libs/deflate/proof/wput.bend as Wp
import ../../bend2-libs/deflate/proof/wacc.bend as Wc
import ../../bend2-libs/deflate/proof/stream.bend as St
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/gzip-frame/proof/gch2.bend as H2
import ../../bend2-libs/gzip-frame/proof/gsj.bend as Gj
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/gzip-frame/proof/gdr.bend as Gr
import ../../bend2-libs/gzip-frame/proof/gds.bend as Gs
import ../../bend2-libs/gzip-frame/proof/gdt.bend as Gt
import ../../bend2-libs/deflate/proof/hfix.bend as Hx
import ../../bend2-libs/deflate/proof/wu64.bend as Wu
import ../../bend2-libs/deflate/proof/wfill.bend as Wf
import ../../bend2-libs/byte-words/lists.bend as BL
import ../core.bend as Tar
import ./ap.bend as AP
import ./gz1.bend as G1
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/gzip-frame/proof/gzwd.bend as Gw
import ../../bend2-libs/gzip-frame/proof/gdz.bend as Gz
import ../../bend2-libs/gzip-frame/proof/gd0.bend as Gd
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/deflate/proof/wlim.bend as Wl
import ../../bend2-libs/deflate/proof/wratio.bend as Wr2
import ../../bend2-libs/deflate/proof/hb1.bend as Hb1

# A window's size
# ---------------

# a request's window holds at most lim bytes
def nbq(q: Rr.Gq, +lim: U32) -> Type:
  match q:
    case Rr.GWin{a, n, eof, s}:
      {U32.is_le(n, lim) == True{} : Bool}
    case _:
      Unit

# the output window's position
def wpos(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{br, out, pos, ph, last}:
      pos

def LTN(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a, b:
    case 0n, y:
      Nt.lt0(y)
    case 1n+x, 0n:
      Nt.lt0.no({Nat.is_lt(0n, 1n+x) == False{} : Bool}, x, h)
    case 1n+x, 1n+y:
      LTN(x, y, h)

# the Nat bound as U32.is_le
def ULE(+n: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {U32.is_le(n, lim) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(n, lim), Bool.not(Nat.is_lt(U32.to_nat(lim), U32.to_nat(n))), True{}, Arr.BP.U.le(n, lim), Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(U32.to_nat(lim), U32.to_nat(n)), False{}, LTN(U32.to_nat(n), U32.to_nat(lim), h)))

# a stop that shows the window: its position at most lim
def nbs(st: Rr.Rs, -zz: Wn.Wz, +lim: U32) -> Type:
  match st:
    case Rr.RFull{}:
      {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}
    case Rr.RDone{}:
      {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}
    case _:
      Unit

def OWB(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +Q: Nat, ow: R4.OW(os, pos, G, lim, Q)) -> {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match ow:
    case (+hp, r):
      match r:
        case (+hl, +hg):
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)), Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+U32.to_nat(lim)), U32.to_nat(pos), Pk.lenn(os), hp), hl)

def BND(-zz: Wn.Wz, +pos: U32, +lim: U32, +e: {wpos(zz) == pos : U32}, +b: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)), Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)), True{}, Equal.cong(U32, Bool, y => Nat.is_lt(U32.to_nat(y), 1n+U32.to_nat(lim)), wpos(zz), pos, e), b)

# at a byte (a header, a scan, a trailer)
def PB(-zz: Wn.Wz, -A: Array<U32>, +p: U32, +n: U32, -OA: Array<U32>, +pos: U32, +hz: {zz == Rr.at_byte(A, p, n, OA, pos) : Wn.Wz}) -> {wpos(zz) == pos : U32}:
  Equal.cong(Wn.Wz, U32, y => wpos(y), zz, Rr.at_byte(A, p, n, OA, pos), hz)

# Each place
# ----------

def NB.h(+K: R4.Km, -zz: Wn.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match h:
    case (+P, h1):
      match h1:
        case (+p, h2):
          match h2:
            case (+os, h3):
              match h3:
                case (+pos, h4):
                  match h4:
                    case (+done, h5):
                      match h5:
                        case (+Y, h6):
                          match h6:
                            case (+orest, h7):
                              match h7:
                                case (+hzz, h8):
                                  match h8:
                                    case (+hfrom, h9):
                                      match h9:
                                        case (+hp, h10):
                                          match h10:
                                            case (+hPN, h11):
                                              match h11:
                                                case (+ow, h12):
                                                  BND(zz, pos, lim, PB(zz, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos, hzz), OWB(os, pos, G, lim, Q, ow))

def NB.s(+K: R4.Km, -zz: Wn.Wz, +from: U32, +flg: U32, +hq: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RS(K, zz, from, flg, hq, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match h:
    case (+P, h1):
      match h1:
        case (+p, h2):
          match h2:
            case (+os, h3):
              match h3:
                case (+pos, h4):
                  match h4:
                    case (+done, h5):
                      match h5:
                        case (+X, h6):
                          match h6:
                            case (+R, h7):
                              match h7:
                                case (+o, h8):
                                  match h8:
                                    case (+tl, h9):
                                      match h9:
                                        case (+o2, h10):
                                          match h10:
                                            case (+hzz, h11):
                                              match h11:
                                                case (+hfrom, h12):
                                                  match h12:
                                                    case (+hp, h13):
                                                      match h13:
                                                        case (+hPN, h14):
                                                          match h14:
                                                            case (+ow, h15):
                                                              BND(zz, pos, lim, PB(zz, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos, hzz), OWB(os, pos, G, lim, Q, ow))

def NB.t(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match h:
    case (+P, h1):
      match h1:
        case (+p, h2):
          match h2:
            case (+os, h3):
              match h3:
                case (+pos, h4):
                  match h4:
                    case (+done, h5):
                      match h5:
                        case (+o, h6):
                          match h6:
                            case (+tl, h7):
                              match h7:
                                case (+o2, h8):
                                  match h8:
                                    case (+hzz, h9):
                                      match h9:
                                        case (+hfrom, h10):
                                          match h10:
                                            case (+hp, h11):
                                              match h11:
                                                case (+hPN, h12):
                                                  match h12:
                                                    case (+ow, h13):
                                                      BND(zz, pos, lim, PB(zz, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos, hzz), OWB(os, pos, G, lim, Q, ow))

def NB.m(+K: R4.Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RM(K, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {Nat.is_lt(U32.to_nat(wpos(zz)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match h:
    case (+os, h1):
      match h1:
        case (+pos, h2):
          match h2:
            case (+s, h3):
              match h3:
                case (+done, h4):
                  match h4:
                    case (+D, h5):
                      match h5:
                        case (+o, h6):
                          match h6:
                            case (+tl, h7):
                              match h7:
                                case (+o2, h8):
                                  match h8:
                                    case (+pad, h9):
                                      match h9:
                                        case (+B, h10):
                                          match h10:
                                            case (+k, h11):
                                              match h11:
                                                case (+hzz, h12):
                                                  match h12:
                                                    case (+hks, h13):
                                                      match h13:
                                                        case (+hfrom, h14):
                                                          match h14:
                                                            case (+ow, h15):
                                                              BND(zz, pos, lim, Equal.cong(Wn.Wz, U32, y => wpos(y), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), hzz), OWB(os, pos, G, lim, Q, ow))

# any place, at a stop that shows the window
def NB.p(+K: R4.Km, at: Rr.At, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, ra: R4.RA(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m))
    -> nbs(st, zz, lim):
  match at:
    case Rr.AMem{}:
      match st:
        case Rr.RFull{}:
          NB.m(K, zz, crc, cnt, from, eof, Rr.RFull{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RDone{}:
          NB.m(K, zz, crc, cnt, from, eof, Rr.RDone{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RGo{}:
          Unit{}
        case Rr.RIn{}:
          Unit{}
        case Rr.RBadCrc{}:
          Unit{}
        case Rr.RBadSize{}:
          Unit{}
        case Rr.RBadData{}:
          Unit{}
    case Rr.ATrl{}:
      match st:
        case Rr.RFull{}:
          NB.t(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RDone{}:
          NB.t(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RGo{}:
          Unit{}
        case Rr.RIn{}:
          Unit{}
        case Rr.RBadCrc{}:
          Unit{}
        case Rr.RBadSize{}:
          Unit{}
        case Rr.RBadData{}:
          Unit{}
    case Rr.AHdr{}:
      match st:
        case Rr.RFull{}:
          NB.h(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RDone{}:
          NB.h(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RGo{}:
          Unit{}
        case Rr.RIn{}:
          Unit{}
        case Rr.RBadCrc{}:
          Unit{}
        case Rr.RBadSize{}:
          Unit{}
        case Rr.RBadData{}:
          Unit{}
    case Rr.AFirst{}:
      match st:
        case Rr.RFull{}:
          NB.h(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RDone{}:
          NB.h(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RGo{}:
          Unit{}
        case Rr.RIn{}:
          Unit{}
        case Rr.RBadCrc{}:
          Unit{}
        case Rr.RBadSize{}:
          Unit{}
        case Rr.RBadData{}:
          Unit{}
    case Rr.AScan{+flg, +hq}:
      match st:
        case Rr.RFull{}:
          NB.s(K, zz, from, flg, hq, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RDone{}:
          NB.s(K, zz, from, flg, hq, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, ra)
        case Rr.RGo{}:
          Unit{}
        case Rr.RIn{}:
          Unit{}
        case Rr.RBadCrc{}:
          Unit{}
        case Rr.RBadSize{}:
          Unit{}
        case Rr.RBadData{}:
          Unit{}

# The request
# -----------

def NBF(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi, +lim: U32) -> nbq(Rr.gs_fill(t, g), lim):
  match t:
    case (a, +n, +p, r):
      Unit{}

def NBD(c: Rr.Rd & U32, +g: Rr.Gi, +lim: U32) -> nbq(Rr.gs_feed(c, g), lim):
  match c:
    case (r, +s):
      NBF(Rr.take_in(r), Rr.gi_moved(g, s), lim)

# the request for where the reader stopped, its invariant held
def NB.g(+K: R4.Km, r: Rr.Rd, +g: Rr.Gi, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, gr: G0.GR(K, r, d, z, I, N, n, eof, e, lim, Q, G, out))
    -> nbq(Rr.gs_after(r, g), lim):
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match zz:
        case Wn.Wz{br, out2, +pos, ph, last}:
          match st:
            case Rr.RFull{}:
              match gr:
                case (+m2, g1):
                  match g1:
                    case (+ri, +hng):
                      match ri:
                        case (+he2, r1):
                          match r1:
                            case (+hs, +ra):
                              ULE(pos, lim, NB.p(K, at, Wn.Wz{br, out2, pos, ph, last}, crc, cnt, from, eof, Rr.RFull{}, d, z, I, N, n, e, lim, Q, G, out, m2, ra))
            case Rr.RDone{}:
              match gr:
                case (+m2, g1):
                  match g1:
                    case (+ri, +hng):
                      match ri:
                        case (+he2, r1):
                          match r1:
                            case (+hs, +ra):
                              ULE(pos, lim, NB.p(K, at, Wn.Wz{br, out2, pos, ph, last}, crc, cnt, from, eof, Rr.RDone{}, d, z, I, N, n, e, lim, Q, G, out, m2, ra))
            case Rr.RGo{}:
              Unit{}
            case Rr.RIn{}:
              NBD(Rr.compact_in(Rr.Rd{Wn.Wz{br, out2, pos, ph, last}, crc, cnt, total, from, at, eof2, Rr.RIn{}}), g, lim)
            case Rr.RBadCrc{}:
              Unit{}
            case Rr.RBadSize{}:
              Unit{}
            case Rr.RBadData{}:
              Unit{}

# Exported: GQ at a request: a window there holds at most lim bytes
def NB(+KM: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +w: Bool, +f: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_tables() == D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hBK: {Nat.is_lt(Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -q: Rr.Gq, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +h: Gq.GQ(KM, Dr.DQ{q, ss, base, acc}, f, z, out, zn, cin, d, e, lim, Q, w))
    -> nbq(q, lim):
  match h:
    case (+k, q0):
      match q0:
        case (+x, q1):
          match q1:
            case (+m, q2):
              match q2:
                case (+I, q3):
                  match q3:
                    case (+N, q4):
                      match q4:
                        case (+n, q5):
                          match q5:
                            case (+eof, q6):
                              match q6:
                                case (+inb, q7):
                                  match q7:
                                    case (+G, q8):
                                      match q8:
                                        case (+hq, q9):
                                          match q9:
                                            case (+ri, q10):
                                              match q10:
                                                case (+hmk, q11):
                                                  match q11:
                                                    case (+hn, q12):
                                                      match q12:
                                                        case (+hi, q13):
                                                          match q13:
                                                            case (+hzI, q14):
                                                              match q14:
                                                                case (+hE, q15):
                                                                  match q15:
                                                                    case (+hN, q16):
                                                                      +hW15 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)), Nat.is_lt(Nat.add(15n, N), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(d)), Nat.add(N, 15n), Nat.add(15n, N), Arr.C4.Nat.add_comm(N, 15n)), hN)
                                                                      +hEd = G9.EWB(eof, N, Lk.Bd(d), hN)
                                                                      +hl3 = Equal.trans(Bool, Nat.is_lt(Nat.add(3n, U32.to_nat(lim)), Lk.Bd(e)), Nat.is_lt(Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(e)), Nat.add(3n, U32.to_nat(lim)), Nat.add(U32.to_nat(lim), 3n), Arr.C4.Nat.add_comm(3n, U32.to_nat(lim))), hlim3)
                                                                      +hlim = Nt.lt.addr(3n, U32.to_nat(lim), Lk.Bd(e), hl3)
                                                                      +hNB = Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hN)
                                                                      +hK = Nt.le.lt(Nat.add(N, 131072n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(N, Lk.Bd(d), 131072n, hNB), hBK)
                                                                      +hNU = Gc.ZKU(Nat.add(N, 1536n), N, 1536n, {==}, Nt.le.refl(Nat.add(N, 1536n)), hK)
                                                                      +hN64 = Gc.ZKU(Nat.add(N, 64n), N, 64n, {==}, Nt.le.refl(Nat.add(N, 64n)), hK)
                                                                      +gr = G0.GOI(KM, k, d, hd, hd2, z, I, N, n, hn, hzI, hW15, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, Gq.mk(x, d, z, I, N, n, e), m, ri, hmk)
                                                                      %Equal.sym(Rr.Gq, q, Rr.gs_after(Rr.go(k, Gq.mk(x, d, z, I, N, n, e), lim), Rr.Gi{inb, zn, cin}), hq) : nbq(_, lim)
                                                                      NB.g(KM, Rr.go(k, Gq.mk(x, d, z, I, N, n, e), lim), Rr.Gi{inb, zn, cin}, d, z, I, N, n, eof, e, lim, Q, G, out, gr)

# The tar run's instance
# ---------------------
# tar x -z reads the file z as Dr.run(fuel, z, [], 18, 2^20, 18) does: input
# windows of 2^18 words, the output window below Rr.out_lim(), Q = 2^15.

def HZN(+z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(U64.from_nat(List.length(&2, U32, z))) == Pk.lenn(z) : Nat}:
  Equal.trans(Nat, U64.to_nat(U64.from_nat(List.length(&2, U32, z))), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), U64.up(64n, 1n), {==}, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), U64.up(64n, 1n), True{}, Wu.LENL(z), hz)), Wu.LENL(z))
# the drive from q (no drop requests), its next window at out's byte b, at
# fuel G: the invariant (and z, out below 2^64, out bytes), and the drive
# read out (gz1's gd)
def gq(q: Rr.Gq, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  Sigma<&1, &1, List<&2, Dr.Wv>, A => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, hz => Sigma<&1, &1, {Sp.is_bytes(out) == True{} : Bool}, hbo => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hFU => Sigma<&1, &1, Bool, w => Sigma<&1, &1, Gq.GQ(R4.KOk{}, Dr.DQ{q, [], b, A}, G, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w), hg => {Dr.ok(out, Dr.drive(G, Dr.DQ{q, [], b, A}, z, Rr.out_lim())) == True{} : Bool}>>>>>>

# moved along an equation of drive states
def GQE(-a: Dr.Ds, -c: Dr.Ds, +e: {a == c : Dr.Ds}, +f: Nat, +w: Bool, +z: List<&2, U32>, +out: List<&2, U32>, h: Gq.GQ(R4.KOk{}, a, f, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w)) -> Gq.GQ(R4.KOk{}, c, f, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w):
  %e : Gq.GQ(R4.KOk{}, _, f, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w)
  h

# Exported: the drive read out (gz1's gd)
def GQD(-q: Rr.Gq, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, h: gq(q, b, out, z, G)) -> G1.gd(q, b, out, z, G):
  match h:
    case (+A, h1):
      match h1:
        case (+hz, h2):
          match h2:
            case (+hbo, h3):
              match h3:
                case (+hFU, h4):
                  match h4:
                    case (+w, h5):
                      match h5:
                        case (+hg, +e):
                          (A, e)

# no fuel: no read-out
def GBZ(-T: Type, -q: Rr.Gq, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: G1.gd(q, b, out, z, 0n)) -> T:
  match h:
    case (+A, +e):
      Arr.C1.Bool.clash.ft(T, e)

# after a window: the last ends out, else the invariant at the next request
def gnxq(eof: Bool, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  match eof:
    case True{}:
      {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(G1.wbs(t, n)))), List.length(&2, U32, out)) == True{} : Bool}
    case False{}:
      gq(Rr.gs_next(Arr.AR.toArr(t), s, G1.dmax(n)), U64.add_u32(b, G1.dmax(n)), out, z, G)

# a window shown: out's bytes from b on, at most lim of them; then the end
# or the next request
def gwq(eof: Bool, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  Sigma<&1, &1, {Dr.win_ok(out, Dr.Wv{b, G1.wbs(t, n)}) == True{} : Bool}, hw => Sigma<&1, &1, {U32.is_le(n, Rr.out_lim()) == True{} : Bool}, hn => gnxq(eof, t, n, s, b, out, z, G)>>

def GQW.c(+w: Bool, +eof: Bool, +t: Arr.D.BT, +n: U32, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G0: Nat, +A: List<&2, Dr.Wv>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hbo: {Sp.is_bytes(out) == True{} : Bool}, +hFU: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +hn: {U32.is_le(n, Rr.out_lim()) == True{} : Bool},
    +hg: Gq.GQ(R4.KOk{}, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, eof, s}, [], b, A}, 1n+G0, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w), +e: {Dr.ok(out, Dr.drive(1n+G0, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, eof, s}, [], b, A}, z, Rr.out_lim())) == True{} : Bool}, gv: G1.gwv(eof, t, n, s, b, out, z, G0)) -> gwq(eof, t, n, s, b, out, z, G0):
  match eof:
    case True{}:
      match gv:
        case (+hw, gx):
          (hw, (hn, gx))
    case False{}:
      match gv:
        case (+hw, gx):
          +W : Dr.Wv = Dr.Wv{b, G1.wbs(t, n)}
          -q2 = Rr.gs_next(Arr.AR.toArr(t), s, G1.dmax(n))
          +b2 = U64.add_u32(b, G1.dmax(n))
          +g2 = G9.DSTEP(R4.KOk{}, z, out, U64.from_nat(List.length(&2, U32, z)), HZN(z, hz), U64.up(64n, 1n), {==}, hz, 1048576, 18n, {==}, {==}, 18n, Rr.out_lim(), S.p2(15n), w, G0, hbo, hFU, {==}, {==}, Gt.LIM3R(), Gt.LIMQR(), {==}, S.p2(13n), Gt.HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), Gs.BK(18n, {==}), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, [], b, A, hg)
          +g3 = GQE(Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, [], b, A), Dr.DQ{q2, [], b2, Con{W, A}}, G1.DWF(t, n, s, b, A, z), G0, w, z, out, g2)
          +e1 = Equal.trans(Bool, Dr.ok(out, Dr.drive(G0, Dr.DQ{q2, [], b2, Con{W, A}}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(1n+G0, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, [], b, A}, z, Rr.out_lim())), True{},
            Equal.sym(Bool, Dr.ok(out, Dr.drive(1n+G0, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, [], b, A}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(G0, Dr.DQ{q2, [], b2, Con{W, A}}, z, Rr.out_lim())),
              Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(G0, y, z, Rr.out_lim())), Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, [], b, A), Dr.DQ{q2, [], b2, Con{W, A}}, G1.DWF(t, n, s, b, A, z))), e)
          (hw, (hn, (Con{W, A}, (hz, (hbo, (hFU, (w, (g3, e1))))))))

# Exported: a window shown, a drive step on
def GQW(G: Nat, +t: Arr.D.BT, +n: U32, +eof: Bool, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gq(Rr.GWin{Arr.AR.toArr(t), n, eof, s}, b, out, z, G)) -> G1.gd1(G, g => gwq(eof, t, n, s, b, out, z, g)):
  match G:
    case 0n:
      GBZ(G1.gd1(0n, g => gwq(eof, t, n, s, b, out, z, g)), Rr.GWin{Arr.AR.toArr(t), n, eof, s}, b, out, z, GQD(Rr.GWin{Arr.AR.toArr(t), n, eof, s}, b, out, z, 0n, h))
    case 1n+(+G0):
      match h:
        case (+A, h1):
          match h1:
            case (+hz, h2):
              match h2:
                case (+hbo, h3):
                  match h3:
                    case (+hFU, h4):
                      match h4:
                        case (+w, h5):
                          match h5:
                            case (+hg, +e):
                              (G0, ({==}, GQW.c(w, eof, t, n, s, b, out, z, G0, A, hz, hbo, hFU, NB(R4.KOk{}, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, {==}, {==}, 18n, Rr.out_lim(), S.p2(15n), w, 1n+G0, {==}, {==}, Gt.LIM3R(), {==}, 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), Gs.BK(18n, {==}), Rr.GWin{Arr.AR.toArr(t), n, eof, s}, [], b, A, hg), hg, e, G1.GW1(eof, t, n, s, b, out, z, G0, A, e))))

# a fill's and a yield's drive step
def DSF(-a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +b: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GFill{a, off, start, k, s}, z, [], b, A) == Dr.DQ{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), [], b, A} : Dr.Ds}:
  {==}

def DSY(-s: Rr.Gs, +b: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GYield{s}, z, [], b, A) == Dr.DQ{Rr.gs_go(s), [], b, A} : Dr.Ds}:
  {==}

# Exported: a fill answered
def GQL(G: Nat, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gq(Rr.GFill{a, off, start, k, s}, b, out, z, G))
    -> G1.gd1(G, g => gq(Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), b, out, z, g)):
  match G:
    case 0n:
      GBZ(G1.gd1(0n, g => gq(Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), b, out, z, g)), Rr.GFill{a, off, start, k, s}, b, out, z, GQD(Rr.GFill{a, off, start, k, s}, b, out, z, 0n, h))
    case 1n+(+G0):
      match h:
        case (+A, h1):
          match h1:
            case (+hz, h2):
              match h2:
                case (+hbo, h3):
                  match h3:
                    case (+hFU, h4):
                      match h4:
                        case (+w, h5):
                          match h5:
                            case (+hg, +e):
                              +g2 = G9.DSTEP(R4.KOk{}, z, out, U64.from_nat(List.length(&2, U32, z)), HZN(z, hz), U64.up(64n, 1n), {==}, hz, 1048576, 18n, {==}, {==}, 18n, Rr.out_lim(), S.p2(15n), w, G0, hbo, hFU, {==}, {==}, Gt.LIM3R(), Gt.LIMQR(), {==}, S.p2(13n), Gt.HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), Gs.BK(18n, {==}), Rr.GFill{a, off, start, k, s}, [], b, A, hg)
                              +g3 = GQE(Dr.dstep(Rr.out_lim(), Rr.GFill{a, off, start, k, s}, z, [], b, A), Dr.DQ{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), [], b, A}, DSF(a, off, start, k, s, b, A, z), G0, w, z, out, g2)
                              %Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), AP.WBP(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start)) : G1.gd1(1n+G0, g => gq(Rr.gs_fed(_, start, k, s), b, out, z, g))
                              (G0, ({==}, (A, (hz, (hbo, (hFU, (w, (g3, e))))))))

# Exported: a yield answered
def GQY(G: Nat, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gq(Rr.GYield{s}, b, out, z, G)) -> G1.gd1(G, g => gq(Rr.gs_go(s), b, out, z, g)):
  match G:
    case 0n:
      GBZ(G1.gd1(0n, g => gq(Rr.gs_go(s), b, out, z, g)), Rr.GYield{s}, b, out, z, GQD(Rr.GYield{s}, b, out, z, 0n, h))
    case 1n+(+G0):
      match h:
        case (+A, h1):
          match h1:
            case (+hz, h2):
              match h2:
                case (+hbo, h3):
                  match h3:
                    case (+hFU, h4):
                      match h4:
                        case (+w, h5):
                          match h5:
                            case (+hg, +e):
                              +g2 = G9.DSTEP(R4.KOk{}, z, out, U64.from_nat(List.length(&2, U32, z)), HZN(z, hz), U64.up(64n, 1n), {==}, hz, 1048576, 18n, {==}, {==}, 18n, Rr.out_lim(), S.p2(15n), w, G0, hbo, hFU, {==}, {==}, Gt.LIM3R(), Gt.LIMQR(), {==}, S.p2(13n), Gt.HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), Gs.BK(18n, {==}), Rr.GYield{s}, [], b, A, hg)
                              +g3 = GQE(Dr.dstep(Rr.out_lim(), Rr.GYield{s}, z, [], b, A), Dr.DQ{Rr.gs_go(s), [], b, A}, DSY(s, b, A, z), G0, w, z, out, g2)
                              (G0, ({==}, (A, (hz, (hbo, (hFU, (w, (g3, e))))))))

# Exported: damage never shows
def GQB(-T: Type, +G: Nat, st: Rr.Rs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +hn: {G1.isd(Rr.GBad{st}) == False{} : Bool}, h: gq(Rr.GBad{st}, b, out, z, G)) -> T:
  G1.GBD(T, G, st, b, out, z, hn, GQD(Rr.GBad{st}, b, out, z, G, h))

# The start
# ---------
# gzip-frame's CORE and TOPG (proof/gds.bend, proof/gdt.bend) build the
# drive's invariant at run's first request and read it out; these copies
# hand it back.

def GQ0.c(+KM: R4.Km, +fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(KM, True{}, z, out), +hbo: {Sp.is_bytes(out) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +k: U32, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +w: Bool,
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), W) == True{} : Bool},
    +big: {Dr.all_ge(ss, 32768) == True{} : Bool},
    +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hN: {Nat.is_lt(Nat.add(16n, U32.to_nat(k)), 1n+Lk.Bd(d)) == True{} : Bool},
    +hkz: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +mw: Gq.MW(w, U64.eq(U64.from_u32(k), zn), U32.to_nat(k), cin, d),
    +lim: U32, +hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 3n), Lk.Bd(18n)) == True{} : Bool}, +Q: Nat, +hlimQ: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat},
    +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_tables() == D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool},
    +hqo: {Nat.is_lt(Pk.lenn(out), 1n+Wc.qm(Q, Pk.lenn(z))) == True{} : Bool}, 
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> Gq.GQ(KM, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, zn, cin, lim), ss, U64.zero(), []}, fuel, z, out, zn, cin, d, 18n, lim, Q, w):
  +N = U32.to_nat(k)
  +L = Pk.lenn(z)
  +LO = Pk.lenn(out)
  +eof0 = U64.eq(U64.from_u32(k), zn)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +hNB = Nt.lelt(N, Nat.add(15n, N), Lk.Bd(d), Nt.le.addl(15n, N), hN)
  +hE = Equal.sym(Bool, eof0, Nat.is_eq(N, L), Wu.EQ(U64.from_u32(k), zn, N, L, Wu.FROM32(k), hzn))
  +S0 = Nat.sub(L, Nat.add(0n, N))
  +M4 = Nat.mul(4n, L)
  +qS = Wc.qm(Q, S0)
  +qM = Wc.qm(Q, M4)
  +qP = Wc.qm(Q, P)
  +qL = Wc.qm(Q, L)
  +f1 = Wc.QMM(Q, S0, L, Hb1.sub.le(L, Nat.add(0n, N)))
  +f2 = hqo
  +f3 = Nt.le.trans(Nat.add(qS, LO), Nat.add(qL, LO), Nat.add(qL, qL), Nt.add.le.l(qS, qL, LO, f1), Nt.add.le.r(qL, LO, qL, f2))
  +hLL = Nt.add.le.r(L, L, Nat.mul(3n, L), Nt.le.addr(L, Nat.mul(2n, L)))
  +f4 = Nt.le.rwb(Nat.add(qS, LO), Nat.add(qL, qL), Wc.qm(Q, Nat.add(L, L)), Equal.sym(Nat, Wc.qm(Q, Nat.add(L, L)), Nat.add(qL, qL), Wl.QADD(Q, L, L)), f3)
  +f5 = Nt.le.trans(Nat.add(qS, LO), Wc.qm(Q, Nat.add(L, L)), qM, f4, Wc.QMM(Q, Nat.add(L, L), M4, hLL))
  +hQ0 = Wf.RWR(0n, Q, S.p2(15n), True{}, Equal.sym(Nat, S.p2(15n), Q, hQ), {==})
  +hP0 = Wf.RWR(0n, P, Arr.AR.P2(20n), True{}, Equal.sym(Nat, Arr.AR.P2(20n), P, hp20), {==})
  +f6 = Nt.lelt(Nat.add(qS, LO), qM, Nat.add(qM, qP), f5, Wf.RWL(qM, Nat.add(qM, 0n), Nat.add(qM, qP), True{}, Equal.sym(Nat, Nat.add(qM, 0n), qM, Arr.C4.Nat.add_zero(qM)), Nt.lt.addl(qM, 0n, qP, Wr2.QPOS(Q, P, hQ0, hP0))))
  +f7 = Wf.RWR(Nat.add(qS, LO), Wc.qm(Q, Nat.add(M4, P)), Nat.add(qM, qP), True{}, Wl.QADD(Q, M4, P), f6)
  +hfuel = Nt.LTLE(Nat.add(qS, LO), Wc.qm(Q, Nat.add(M4, P)), Wc.qm(Q, fuel), f7, Wc.QMM(Q, Nat.add(M4, P), fuel, Wt.LEL(Nat.add(M4, P), fuel, hf)))
  +hfm = Wf.RWL(Nat.add(qS, Nat.sub(LO, 0n)), Nat.add(qS, LO), Wc.qm(Q, fuel), True{}, Equal.cong(Nat, Nat, y => Nat.add(qS, y), Nat.sub(LO, 0n), LO, Gd.SUB0(LO)), hfuel)
  (Nat.add(N, 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, (Nat.add(3n, Nat.sub(N, 0n)), (0n, (N, (k, (eof0, (U64.zero(), ([],
      (Gs.HQ0(z, d, hd, h2, k, hNB, zn, cin, lim),
      (({==}, ({==}, (0n, (0, ([], (0, ([], (z, (out, ({==}, ({==}, ({==}, (Nt.lt0(N), (({==}, ({==}, {==})), ({==}, ({==}, (Wt.DROP0(z), (ch, {==})))))))))))))))))),
      (Gs.M38(N), ({==}, ({==}, (hkz, (hE, (hN, (mw, ({==}, ({==}, (big, hfm)))))))))))))))))))))

def GQ0.t(+KM: R4.Km, +fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(KM, True{}, z, out), +hbo: {Sp.is_bytes(out) == True{} : Bool}, +hqo: {Nat.is_lt(Pk.lenn(out), 1n+Wc.qm(S.p2(15n), Pk.lenn(z))) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, a: Bool,
    +ha: {Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, d))))) == a : Bool},
    +h: {Bool.or(a, Bool.and(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))))) == True{} : Bool},
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), W) == True{} : Bool},
    +big: {Dr.all_ge(ss, 32768) == True{} : Bool},
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> Sigma<&1, &1, Bool, w => Gq.GQ(KM, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 16 : U32)))), Array.new(U32, d, 0), 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 16 : U32)), U64.from_nat(List.length(&2, U32, z)), cin, Rr.out_lim()), ss, U64.zero(), []}, fuel, z, out, U64.from_nat(List.length(&2, U32, z)), cin, d, 18n, Rr.out_lim(), S.p2(15n), w)>:
  match a:
    case True{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +L = Pk.lenn(z)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), L, Wu.FROMNAT(List.length(&2, U32, z), W, hW, Wf.RWL(List.length(&2, U32, z), L, W, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +c1 = Arr.BP.and.l(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +r1 = Arr.BP.and.r(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +hd29 = Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h3 = Arr.BP.and.r(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h2 = Wt.LT29b(d, hd29)
      (False{}, GQ0.c(KM, fuel, z, out, ch, hbo, ss, d, cin, U64.clamp(zn, (cin - 16 : U32)), zn, hzn, False{}, W, hW, hz, ho, big, hd29, Gt.A16W(zn, cin, L, hzn, c1, d, h2, h3), Gt.KZ(z, zn, cin, hzn), Gt.WEOF(zn, cin, L, hzn, c1),
        Rr.out_lim(), Gt.LIM3R(), S.p2(15n), Gt.LIMQR(), {==}, S.p2(13n), Gt.HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), hqo, P, hp20, hf))
    case False{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +L = Pk.lenn(z)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), L, Wu.FROMNAT(List.length(&2, U32, z), W, hW, Wf.RWL(List.length(&2, U32, z), L, W, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +b0 = Arr.BP.and.l(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +r0 = Arr.BP.and.r(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +b1 = Arr.BP.and.l(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +b2 = Arr.BP.and.l(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +b3 = Arr.BP.and.r(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +edd = Pk.eq.true(d, din, b0)
      +b1d = Equal.trans(Bool, Nat.is_lt(9n, d), Nat.is_lt(9n, din), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(9n, x), d, din, edd), b1)
      +b2d = Equal.trans(Bool, Nat.is_lt(d, 28n), Nat.is_lt(din, 28n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 28n), d, din, edd), b2)
      +b3d = Equal.trans(Bool, U32.is_eq(cin, U32.shln(4, d)), U32.is_eq(cin, U32.shln(4, din)), True{}, Equal.cong(Nat, Bool, x => U32.is_eq(cin, U32.shln(4, x)), d, din, edd), b3)
      +hd29 = Nt.lt.succ(d, 28n, b2d)
      +h2 = Wt.LT29b(d, hd29)
      +hC = Wt.BCN(cin, d, h2, b3d)
      +h4 = Gt.A4K(d, b1d)
      (True{}, GQ0.c(KM, fuel, z, out, ch, hbo, ss, d, cin, U64.clamp(zn, (cin - 16 : U32)), zn, hzn, True{}, W, hW, hz, ho, big, hd29, Gt.K16W(zn, cin, L, hzn, Lk.Bd(d), hC, h4), Gt.KZ(z, zn, cin, hzn), (hC, (h4, Gt.HOR(zn, cin, L, hzn, Lk.Bd(d), hC, h4))),
        Rr.out_lim(), Gt.LIM3R(), S.p2(15n), Gt.LIMQR(), {==}, S.p2(13n), Gt.HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTH(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), hqo, P, hp20, hf))

def OR2(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# tar's run: inputs of 2^20 bytes, d = din = 18
def INP(+z: List<&2, U32>) -> {Dr.inputs_ok(z, 18n, 1048576, 18n) == True{} : Bool}:
  OR2(Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((1048576 - 16 : U32))), Bool.and(Nat.is_lt(18n, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, 18n))))), Bool.and(Nat.is_eq(18n, 18n), Bool.and(Nat.is_lt(9n, 18n), Bool.and(Nat.is_lt(18n, 28n), U32.is_eq(1048576, U32.shln(4, 18n))))), {==})

# tar's first window: z's first bytes, at most 2^20 - 16
def K0(+z: List<&2, U32>) -> U32:
  U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32))

def GQS.p(+z: List<&2, U32>, +out: List<&2, U32>, +fuel: Nat, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hbo: {Sp.is_bytes(out) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool},
    r: Sigma<&1, &1, Bool, w => Gq.GQ(R4.KOk{}, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)))), Array.new(U32, 18n, 0), 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)), U64.from_nat(List.length(&2, U32, z)), 1048576, Rr.out_lim()), [], U64.zero(), []}, fuel, z, out, U64.from_nat(List.length(&2, U32, z)), 1048576, 18n, 18n, Rr.out_lim(), S.p2(15n), w)>,
    +e: {Dr.ok(out, Dr.drive(fuel, Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K0(z))), Array.new(U32, 18n, 0), 0), K0(z), U64.from_nat(List.length(&2, U32, z)), 1048576), [], U64.zero(), []}, z, Rr.out_lim())) == True{} : Bool})
    -> gq(Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K0(z))), Array.new(U32, 18n, 0), 0), K0(z), U64.from_nat(List.length(&2, U32, z)), 1048576), U64.zero(), out, z, fuel):
  match r:
    case (+w, hg):
      ([], (hz, (hbo, (ho, (w, (GQE(Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)))), Array.new(U32, 18n, 0), 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)), U64.from_nat(List.length(&2, U32, z)), 1048576, Rr.out_lim()), [], U64.zero(), []}, Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K0(z))), Array.new(U32, 18n, 0), 0), K0(z), U64.from_nat(List.length(&2, U32, z)), 1048576), [], U64.zero(), []}, {==}, fuel, w, z, out, hg), e))))))

# Exported: the invariant at tar's first request, good input z (the
# library's law source_complete for the read-out)
def GQS(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +fuel: Nat, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Arr.AR.P2(20n)), fuel) == True{} : Bool})
    -> gq(Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K0(z))), Array.new(U32, 18n, 0), 0), K0(z), U64.from_nat(List.length(&2, U32, z)), 1048576), U64.zero(), out, z, fuel):
  +hbo = Gw.GZB(1n+Pk.lenn(z), z, out, Nt.lt.self(Pk.lenn(z)), v)
  +hqo = Gz.GRAT(1n+Pk.lenn(z), z, out, S.p2(15n), {==}, Nt.lt.self(Pk.lenn(z)), v)
  +a = Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((1048576 - 16 : U32))), Bool.and(Nat.is_lt(18n, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, 18n)))))
  +e = GzL.source_complete(z, out, v, hz, ho, [], {==}, 18n, 1048576, 18n, INP(z), Arr.AR.P2(20n), {==}, fuel, hf)
  GQS.p(z, out, fuel, hz, hbo, ho, GQ0.t(R4.KOk{}, fuel, z, out, v, hbo, hqo, [], 18n, 1048576, 18n, a, {==}, INP(z), U64.up(64n, 1n), {==}, hz, ho, {==}, Arr.AR.P2(20n), {==}, hf), e)
