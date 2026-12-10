# tar x -z of good input, the drive's side. gzip-frame's drive (drive.bend)
# of the file z with no drop requests (ss = []: each window drops all it
# may, Rr.drop_for(n, 4294967295), which is what tar drops at every refill
# of good input), at a request q with the next window at output base b and
# the windows A before: gd(q, b) says some fuel G ends that drive read out
# (Dr.ok against out, source_complete's conclusion). A window shown (GW)
# holds out's bytes from b on (its win_ok); the last ends out, else gd
# holds at the drive's next request; a fill (GF) or a yield (GY) answered
# keeps gd. Every Dr.drive / Dr.dstep the gz round trip uses is in this
# file (gd, DR, GW, GF, GY and the start, GS).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../core.bend as Tar
import ./ap.bend as AP
import ./gb2.bend as G2
import ../../bend2-libs/u64/u64.bend as U64

# the drive from q, base b, windows A before, at fuel G, reads out
def gd(q: Rr.Gq, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  Sigma<&1, &1, List<&2, Dr.Wv>, A => {Dr.ok(out, Dr.drive(G, Dr.DQ{q, [], b, A}, z, Rr.out_lim())) == True{} : Bool}>

# one drive step done: the fuel was 1 + G1
def gd1(+G: Nat, T: @g: Nat -> Type) -> Type:
  Sigma<&1, &1, Nat, G1 => Sigma<&1, &1, {G == 1n+G1 : Nat}, e => T(G1)>>

# Windows before
# --------------

# a drive state with the windows acc before its own
def dpre(+acc: List<&2, Dr.Wv>, ds: Dr.Ds) -> Dr.Ds:
  match ds:
    case Dr.DQ{q, ss, base, A}:
      Dr.DQ{q, ss, base, List.append(&2, Dr.Wv, A, acc)}
    case Dr.DEnd{A, st}:
      Dr.DEnd{List.append(&2, Dr.Wv, A, acc), st}

# a drive's result with the windows acc (latest first) in front
def dcat(+acc: List<&2, Dr.Wv>, v: Dr.Dv) -> Dr.Dv:
  match v:
    case Dr.Dv{ws, st}:
      Dr.Dv{List.reverse.go(&2, Dr.Wv, acc, ws), st}

def RGA(xs: List<&2, Dr.Wv>, +ys: List<&2, Dr.Wv>, +r: List<&2, Dr.Wv>) -> {List.reverse.go(&2, Dr.Wv, List.append(&2, Dr.Wv, xs, ys), r) == List.reverse.go(&2, Dr.Wv, ys, List.reverse.go(&2, Dr.Wv, xs, r)) : List<&2, Dr.Wv>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RGA(t, ys, Con{h, r})

def RVE(+A: List<&2, Dr.Wv>, +acc: List<&2, Dr.Wv>, -st: Rr.Rs) -> {Dr.Dv{List.reverse(&2, Dr.Wv, List.append(&2, Dr.Wv, A, acc)), st} == dcat(acc, Dr.Dv{List.reverse(&2, Dr.Wv, A), st}) : Dr.Dv}:
  Equal.cong(List<&2, Dr.Wv>, Dr.Dv, l => Dr.Dv{l, st}, List.reverse.go(&2, Dr.Wv, List.append(&2, Dr.Wv, A, acc), []), List.reverse.go(&2, Dr.Wv, acc, List.reverse.go(&2, Dr.Wv, A, [])), RGA(A, acc, []))

# Windows read out
# ----------------

def wc(+out: List<&2, U32>, +x: Dr.Wv, +w: Dr.Wv, +ys: List<&2, Dr.Wv>, +h: {Dr.wins_ok(Con{x, Con{w, ys}}, out) == True{} : Bool}) -> {Dr.wins_ok(Con{w, ys}, out) == True{} : Bool}:
  match x:
    case Dr.Wv{+b, +bs}:
      Arr.BP.and.r(Dr.win_ok(out, Dr.Wv{b, bs}), Dr.wins_ok(Con{w, ys}, out), h)

# the windows after A's, read out
def WMS(+out: List<&2, U32>, A: List<&2, Dr.Wv>, +w: Dr.Wv, +ys: List<&2, Dr.Wv>, +h: {Dr.wins_ok(List.reverse.go(&2, Dr.Wv, A, Con{w, ys}), out) == True{} : Bool}) -> {Dr.wins_ok(Con{w, ys}, out) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{+x, At}:
      wc(out, x, w, ys, WMS(out, At, x, Con{w, ys}, h))

# the first of them holds out's bytes
def W0(+out: List<&2, U32>, +w: Dr.Wv, ys: List<&2, Dr.Wv>, +h: {Dr.wins_ok(Con{w, ys}, out) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  match w:
    case Dr.Wv{+b, +bs}:
      match ys:
        case Nil{}:
          Arr.BP.and.l(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), h)
        case Con{+y, +yt}:
          Arr.BP.and.l(Dr.win_ok(out, Dr.Wv{b, bs}), Dr.wins_ok(Con{y, yt}, out), h)

# the last window ends out
def WL(+out: List<&2, U32>, +b: U64.U64, +bs: List<&2, U32>, +h: {Dr.wins_ok([Dr.Wv{b, bs}], out) == True{} : Bool}) -> {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)) == True{} : Bool}:
  Arr.BP.and.r(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), h)

# a read-out drive's result, the window w and A before it in front
def OKW(+out: List<&2, U32>, +w: Dr.Wv, +A: List<&2, Dr.Wv>, v: Dr.Dv, +h: {Dr.ok(out, dcat(Con{w, A}, v)) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  match v:
    case Dr.Dv{+ws, st}:
      match st:
        case Rr.RDone{}:
          W0(out, w, ws, WMS(out, A, w, ws, h))
        case Rr.RGo{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Rr.RFull{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Rr.RIn{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Rr.RBadCrc{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Rr.RBadSize{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Rr.RBadData{}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)

# a drive with the window w and A before it, read out: w holds out's bytes
def DON(+p: Nat, r: U32 & List<&2, U32>, a: Array<U32>, +n: U32, s: Rr.Gs, +base: U64.U64, +W2: Dr.Wv, +B: List<&2, Dr.Wv>, +z: List<&2, U32>, +out: List<&2, U32>, +w: Dr.Wv, +A: List<&2, Dr.Wv>,
    ih: @ds: Dr.Ds -> @+hd: {Dr.ok(out, Dr.drive(p, dpre(Con{w, A}, ds), z, Rr.out_lim())) == True{} : Bool} -> {Dr.win_ok(out, w) == True{} : Bool},
    +h: {Dr.ok(out, Dr.drive(p, Dr.dw_next(r, a, n, s, base, Con{W2, List.append(&2, Dr.Wv, B, Con{w, A})}, Rr.out_lim()), z, Rr.out_lim())) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  match r:
    case (+want, +ss):
      ih(Dr.DQ{Rr.gs_next(a, s, Rr.drop_for(n, want)), ss, U64.add_u32(base, Rr.drop_for(n, want)), Con{W2, B}}, h)

def DOW(+p: Nat, g: Dr.Gb, +n: U32, eof: Bool, s: Rr.Gs, +ss: List<&2, U32>, +base: U64.U64, +B: List<&2, Dr.Wv>, +z: List<&2, U32>, +out: List<&2, U32>, +w: Dr.Wv, +A: List<&2, Dr.Wv>,
    ih: @ds: Dr.Ds -> @+hd: {Dr.ok(out, Dr.drive(p, dpre(Con{w, A}, ds), z, Rr.out_lim())) == True{} : Bool} -> {Dr.win_ok(out, w) == True{} : Bool},
    +h: {Dr.ok(out, Dr.drive(p, Dr.dw_win(g, n, eof, s, ss, base, List.append(&2, Dr.Wv, B, Con{w, A}), Rr.out_lim()), z, Rr.out_lim())) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  match g:
    case Dr.Gb{a, +bs}:
      match eof:
        case True{}:
          ih(Dr.DEnd{Con{Dr.Wv{base, List.reverse(&2, U32, bs)}, B}, Rr.RDone{}}, h)
        case False{}:
          DON(p, Dr.ask(ss), a, n, s, base, Dr.Wv{base, List.reverse(&2, U32, bs)}, B, z, out, w, A, ih, h)

def DOE(+out: List<&2, U32>, +w: Dr.Wv, +A: List<&2, Dr.Wv>, +B: List<&2, Dr.Wv>, st: Rr.Rs, +h: {Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, List.append(&2, Dr.Wv, B, Con{w, A})), st}) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  OKW(out, w, A, Dr.Dv{List.reverse(&2, Dr.Wv, B), st}, Equal.trans(Bool, Dr.ok(out, dcat(Con{w, A}, Dr.Dv{List.reverse(&2, Dr.Wv, B), st})), Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, List.append(&2, Dr.Wv, B, Con{w, A})), st}), True{},
    Equal.sym(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, List.append(&2, Dr.Wv, B, Con{w, A})), st}), Dr.ok(out, dcat(Con{w, A}, Dr.Dv{List.reverse(&2, Dr.Wv, B), st})),
      Equal.cong(Dr.Dv, Bool, y => Dr.ok(out, y), Dr.Dv{List.reverse(&2, Dr.Wv, List.append(&2, Dr.Wv, B, Con{w, A})), st}, dcat(Con{w, A}, Dr.Dv{List.reverse(&2, Dr.Wv, B), st}), RVE(B, Con{w, A}, st))), h))

def DOK(F: Nat, ds: Dr.Ds, +z: List<&2, U32>, +out: List<&2, U32>, +w: Dr.Wv, +A: List<&2, Dr.Wv>, +h: {Dr.ok(out, Dr.drive(F, dpre(Con{w, A}, ds), z, Rr.out_lim())) == True{} : Bool}) -> {Dr.win_ok(out, w) == True{} : Bool}:
  match F:
    case 0n:
      match ds:
        case Dr.DQ{q, ss, base, +B}:
          Arr.C1.Bool.clash.ft({Dr.win_ok(out, w) == True{} : Bool}, h)
        case Dr.DEnd{+B, st}:
          DOE(out, w, A, B, st, h)
    case 1n+(+p):
      match ds:
        case Dr.DQ{q, +ss, +base, +B}:
          match q:
            case Rr.GWin{a, +n, eof, s}:
              DOW(p, Dr.get_bytes(U32.to_nat(n), Dr.Gb{a, []}, 0), n, eof, s, ss, base, B, z, out, w, A, d => +hd => DOK(p, d, z, out, w, A, hd), h)
            case Rr.GFill{a, +off, +start, +k, s}:
              DOK(p, Dr.DQ{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), ss, base, B}, z, out, w, A, h)
            case Rr.GYield{s}:
              DOK(p, Dr.DQ{Rr.gs_go(s), ss, base, B}, z, out, w, A, h)
            case Rr.GBad{st}:
              DOK(p, Dr.DEnd{B, st}, z, out, w, A, h)
        case Dr.DEnd{+B, st}:
          DOE(out, w, A, B, st, h)

# Steps
# -----

# the window toArr(t)'s n bytes, read by the drive
def wbs(+t: Arr.D.BT, +n: U32) -> List<&2, U32>:
  List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))

# all a window of n bytes may drop
def dmax(+n: U32) -> U32:
  Rr.drop_for(n, 4294967295)

def DWF(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +b: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, [], b, A) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, dmax(n)), [], U64.add_u32(b, dmax(n)), Con{Dr.Wv{b, wbs(t, n)}, A}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, False{}, s, [], b, A, Rr.out_lim()) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, dmax(n)), [], U64.add_u32(b, dmax(n)), Con{Dr.Wv{b, wbs(t, n)}, A}} : Dr.Ds}
  {==}

def DWT(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +b: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], b, A) == Dr.DEnd{Con{Dr.Wv{b, wbs(t, n)}, A}, Rr.RDone{}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, True{}, s, [], b, A, Rr.out_lim()) == Dr.DEnd{Con{Dr.Wv{b, wbs(t, n)}, A}, Rr.RDone{}} : Dr.Ds}
  {==}

def DEK(F: Nat, -acc: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>) -> {Dr.drive(F, Dr.DEnd{acc, st}, z, Rr.out_lim()) == Dr.Dv{List.reverse(&2, Dr.Wv, acc), st} : Dr.Dv}:
  match F:
    case 0n:
      {==}
    case 1n+p:
      {==}

# after a window: the last ends out, else the drive goes on
def gnx(eof: Bool, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  match eof:
    case True{}:
      {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(wbs(t, n)))), List.length(&2, U32, out)) == True{} : Bool}
    case False{}:
      gd(Rr.gs_next(Arr.AR.toArr(t), s, dmax(n)), U64.add_u32(b, dmax(n)), out, z, G)

def gwv(eof: Bool, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  Sigma<&1, &1, {Dr.win_ok(out, Dr.Wv{b, wbs(t, n)}) == True{} : Bool}, h => gnx(eof, t, n, s, b, out, z, G)>

def GW1(eof: Bool, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, +A: List<&2, Dr.Wv>, +e: {Dr.ok(out, Dr.drive(1n+G, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, eof, s}, [], b, A}, z, Rr.out_lim())) == True{} : Bool}) -> gwv(eof, t, n, s, b, out, z, G):
  match eof:
    case True{}:
      +W : Dr.Wv = Dr.Wv{b, wbs(t, n)}
      +e1 = Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, Con{W, A}), Rr.RDone{}}), Dr.ok(out, Dr.drive(1n+G, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, [], b, A}, z, Rr.out_lim())), True{},
        Equal.sym(Bool, Dr.ok(out, Dr.drive(1n+G, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, [], b, A}, z, Rr.out_lim())), Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, Con{W, A}), Rr.RDone{}}),
          Equal.cong(Dr.Dv, Bool, y => Dr.ok(out, y), Dr.drive(G, Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], b, A), z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, Con{W, A}), Rr.RDone{}},
            Equal.trans(Dr.Dv, Dr.drive(G, Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], b, A), z, Rr.out_lim()), Dr.drive(G, Dr.DEnd{Con{W, A}, Rr.RDone{}}, z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, Con{W, A}), Rr.RDone{}},
              Equal.cong(Dr.Ds, Dr.Dv, y => Dr.drive(G, y, z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], b, A), Dr.DEnd{Con{W, A}, Rr.RDone{}}, DWT(t, n, s, b, A, z)),
              DEK(G, Con{W, A}, Rr.RDone{}, z)))), e)
      +e2 = WMS(out, A, W, [], e1)
      (W0(out, W, [], e2), WL(out, b, wbs(t, n), e2))
    case False{}:
      +W : Dr.Wv = Dr.Wv{b, wbs(t, n)}
      -q2 = Rr.gs_next(Arr.AR.toArr(t), s, dmax(n))
      +b2 = U64.add_u32(b, dmax(n))
      +e1 = Equal.trans(Bool, Dr.ok(out, Dr.drive(G, Dr.DQ{q2, [], b2, Con{W, A}}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(1n+G, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, [], b, A}, z, Rr.out_lim())), True{},
        Equal.sym(Bool, Dr.ok(out, Dr.drive(1n+G, Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, [], b, A}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(G, Dr.DQ{q2, [], b2, Con{W, A}}, z, Rr.out_lim())),
          Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(G, y, z, Rr.out_lim())), Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, [], b, A), Dr.DQ{q2, [], b2, Con{W, A}}, DWF(t, n, s, b, A, z))), e)
      (DOK(G, Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, dmax(n)), [], b2, []}, z, out, W, A, e1), (Con{W, A}, e1))

# a window shown: its bytes are out's from b on, and after it the drive
# ends or goes on, a step on
def GW(G: Nat, +t: Arr.D.BT, +n: U32, eof: Bool, s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gd(Rr.GWin{Arr.AR.toArr(t), n, eof, s}, b, out, z, G)) -> gd1(G, g => gwv(eof, t, n, s, b, out, z, g)):
  match G:
    case 0n:
      match h:
        case (+A, +e):
          Arr.C1.Bool.clash.ft(gd1(0n, g => gwv(eof, t, n, s, b, out, z, g)), e)
    case 1n+(+G1):
      match h:
        case (+A, +e):
          (G1, ({==}, GW1(eof, t, n, s, b, out, z, G1, A, e)))

# a fill answered (tar's fill, wb_go, is the drive's)
def GF(G: Nat, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gd(Rr.GFill{a, off, start, k, s}, b, out, z, G)) -> gd1(G, g => gd(Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), b, out, z, g)):
  match G:
    case 0n:
      match h:
        case (+A, +e):
          Arr.C1.Bool.clash.ft(gd1(0n, g => gd(Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, s), b, out, z, g)), e)
    case 1n+(+G1):
      match h:
        case (+A, +e):
          %Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start), AP.WBP(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), a, start)) : gd1(1n+G1, g => gd(Rr.gs_fed(_, start, k, s), b, out, z, g))
          (G1, ({==}, (A, e)))

# a yield answered
def GY(G: Nat, -s: Rr.Gs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, h: gd(Rr.GYield{s}, b, out, z, G)) -> gd1(G, g => gd(Rr.gs_go(s), b, out, z, g)):
  match G:
    case 0n:
      match h:
        case (+A, +e):
          Arr.C1.Bool.clash.ft(gd1(0n, g => gd(Rr.gs_go(s), b, out, z, g)), e)
    case 1n+(+G1):
      match h:
        case (+A, +e):
          (G1, ({==}, (A, e)))

# the source's damage request, never GBad{RDone} (gs_after makes only
# bad ones: the walk carries isd(q) == False for its requests)
def isd(q: Rr.Gq) -> Bool:
  match q:
    case Rr.GBad{st}:
      match st:
        case Rr.RDone{}:
          True{}
        case _:
          False{}
    case _:
      False{}

def GBE(-T: Type, F: Nat, st: Rr.Rs, -A: List<&2, Dr.Wv>, +out: List<&2, U32>, +z: List<&2, U32>, +hn: {isd(Rr.GBad{st}) == False{} : Bool}, +e: {Dr.ok(out, Dr.drive(F, Dr.DEnd{A, st}, z, Rr.out_lim())) == True{} : Bool}) -> T:
  match F:
    case 0n:
      match st:
        case Rr.RGo{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RFull{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RIn{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RDone{}:
          Arr.C1.Bool.clash.tf(T, hn)
        case Rr.RBadCrc{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RBadSize{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RBadData{}:
          Arr.C1.Bool.clash.ft(T, e)
    case 1n+p:
      match st:
        case Rr.RGo{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RFull{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RIn{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RDone{}:
          Arr.C1.Bool.clash.tf(T, hn)
        case Rr.RBadCrc{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RBadSize{}:
          Arr.C1.Bool.clash.ft(T, e)
        case Rr.RBadData{}:
          Arr.C1.Bool.clash.ft(T, e)

# damage: a read-out drive never meets it
def GBD(-T: Type, G: Nat, st: Rr.Rs, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +hn: {isd(Rr.GBad{st}) == False{} : Bool}, h: gd(Rr.GBad{st}, b, out, z, G)) -> T:
  match G:
    case 0n:
      match h:
        case (+A, +e):
          Arr.C1.Bool.clash.ft(T, e)
    case 1n+(+G1):
      match h:
        case (+A, +e):
          GBE(T, G1, st, A, out, z, hn, e)

# the start: a read-out drive from Dr.run's start (gb2's d0, its first
# window's array a0 abstract: see gb4's HAT) is gd at the source's first
# request, at base 0
def GS(+z: List<&2, U32>, +out: List<&2, U32>, -a0: Array<U32>, +F: Nat, +h: {Dr.ok(out, Dr.drive(F, G2.d0(z, a0, []), z, Rr.out_lim())) == True{} : Bool})
    -> gd(Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)))), a0, 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)), U64.from_nat(List.length(&2, U32, z)), 1048576), U64.zero(), out, z, F):
  ([], h)
