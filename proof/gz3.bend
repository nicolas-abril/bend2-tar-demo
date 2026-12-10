# tar x -z of good input: the source's requests are never GBad{RDone}
# (gz1's isd): gs_after makes GBad only of the damage statuses, so every
# request tar makes (gs_start, gs_next, gs_fed, gs_go, at any output limit)
# has isd == False, which gz1's GBD needs to rule damage out of a read-out
# drive.
import Base
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ./gz1.bend as G1

def ISW(t: Array<U32> & U32 & Rr.Rd, e: Bool, +g: Rr.Gi) -> {G1.isd(Rr.gs_win(t, e, g)) == False{} : Bool}:
  match t:
    case (a, +pos, r):
      {==}

def ISF(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi) -> {G1.isd(Rr.gs_fill(t, g)) == False{} : Bool}:
  match t:
    case (a, +n, +p, r):
      {==}

def ISD(c: Rr.Rd & U32, +g: Rr.Gi) -> {G1.isd(Rr.gs_feed(c, g)) == False{} : Bool}:
  match c:
    case (r, +s):
      ISF(Rr.take_in(r), Rr.gi_moved(g, s))

# where the reader stopped: a window, a fill, a yield, or real damage
def ISA(r: Rr.Rd, +g: Rr.Gi) -> {G1.isd(Rr.gs_after(r, g)) == False{} : Bool}:
  match r:
    case Rr.Rd{z, +crc, +cnt, +total, +from, at, eof, st}:
      match st:
        case Rr.RFull{}:
          ISW(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}), False{}, g)
        case Rr.RDone{}:
          ISW(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}), True{}, g)
        case Rr.RGo{}:
          {==}
        case Rr.RIn{}:
          ISD(Rr.compact_in(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}), g)
        case Rr.RBadCrc{}:
          {==}
        case Rr.RBadSize{}:
          {==}
        case Rr.RBadData{}:
          {==}

# Exported: tar's requests to the source
def ISS(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32, +lim: U32) -> {G1.isd(Rr.gs_start_l(a, k, size, cin, lim)) == False{} : Bool}:
  ISA(Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), size), 18n), lim), Rr.Gi{U64.zero(), size, cin})

def ISN(a: Array<U32>, s: Rr.Gs, +d: U32, +lim: U32) -> {G1.isd(Rr.gs_next_l(a, s, d, lim)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(Rr.slide(Rr.put(a, r), d), lim), g)

def ISFD(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs, +lim: U32) -> {G1.isd(Rr.gs_fed_l(a, start, k, s, lim)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(Rr.fed(a, (start + k : U32), U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(g), start), k), Rr.gi_size(g)), r), lim), g)

def ISG(s: Rr.Gs, +lim: U32) -> {G1.isd(Rr.gs_go_l(s, lim)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(r, lim), g)
