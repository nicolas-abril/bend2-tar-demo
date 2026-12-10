# tar x -z of good input: the source's requests are never GBad{RDone}
# (gz1's isd): gs_after makes GBad only of the damage statuses, so every
# request tar makes (gs_start, gs_next, gs_fed, gs_go) has isd == False,
# which gz1's GBD needs to rule damage out of a read-out drive.
import Base
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ./gz1.bend as G1

def ISW(t: Array<U32> & U32 & Rr.Rd, e: Bool, +g: Rr.Gi) -> {G1.isd(Rr.gs_win(t, e, g)) == False{} : Bool}:
  match t:
    case (a, +pos, r):
      {==}

def ISF(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi) -> {G1.isd(Rr.gs_fill(t, g)) == False{} : Bool}:
  match t:
    case (a, +n, +p, r):
      {==}

def ISF1(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi) -> {G1.isd(Rr.gs_feed1(t, g)) == False{} : Bool}:
  match t:
    case (a, +n, +p, r):
      ISF(Rr.take_in(Rr.grow_if(U32.is_le((Rr.gi_cin(g) - 16 : U32), n), Rr.fed(a, n, False{}, r), Nat.add(Rr.gi_din(g), 1n))), Rr.gi_grown(U32.is_le((Rr.gi_cin(g) - 16 : U32), n), g))

def ISD(c: Rr.Rd & U32, +g: Rr.Gi) -> {G1.isd(Rr.gs_feed(c, g)) == False{} : Bool}:
  match c:
    case (r, +s):
      ISF1(Rr.take_in(r), Rr.gi_moved(g, s))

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
def ISS(a: Array<U32>, +k: U32, +size: U32, +cin: U32, din: Nat) -> {G1.isd(Rr.gs_start(a, k, size, cin, din)) == False{} : Bool}:
  ISA(Rr.more(Rr.start(a, k, U32.is_eq(k, size), 18n), Rr.out_lim()), Rr.Gi{0, size, cin, din})

def ISN(a: Array<U32>, s: Rr.Gs, +d: U32) -> {G1.isd(Rr.gs_next(a, s, d)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(Rr.slide(Rr.put(a, r), d), Rr.out_lim()), g)

def ISFD(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs) -> {G1.isd(Rr.gs_fed(a, start, k, s)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(Rr.fed(a, (start + k : U32), U32.is_eq((Rr.gi_inb(g) + start + k : U32), Rr.gi_size(g)), r), Rr.out_lim()), g)

def ISG(s: Rr.Gs) -> {G1.isd(Rr.gs_go(s)) == False{} : Bool}:
  match s:
    case Rr.Gs{r, +g}:
      ISA(Rr.more(r, Rr.out_lim()), g)
