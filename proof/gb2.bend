# tar x on gzip'd input, in lockstep with gzip-frame's drive (drive.bend)
# of the same input z, read from the world [in: z]. The drive's start with
# requests ss is d0(z, a0, ss) (Dr.run's, input windows of 1 MiB, 2^18
# words; the output window decoded below Rr.out_lim()).
# The invariant (xi): a state of tar's run waiting for an answer has the
# drive, after some m steps from d0(z, a0, ap(L, rest)) for every rest (L: the
# drop requests tar made so far, each at least 32 KiB), at the request
# tar's state answers next: a fill (gs_fed), a yield (gs_go), or the
# window tar is reading (GWin, the array tar holds; also across tar's own
# yields, SOWin / SORd); a run that stopped died, or finished with the
# drive stopped at RDone (DN). The walk in a window keeps the drive's GWin
# (the array is toArr(t) for a Data tree t: ustar's MIR; header reads keep
# it, hp's HX; a put or an append reads it, ap's RBP), and leaves it at a
# refill, one drive step later, dropping what the drive drops for the next
# request (gb1's RQ at each site).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ./ap.bend as AP
import ./hp.bend as HP
import ./gb1.bend as G1

# The drive's side
# ----------------

def wz(+z: List<&2, U32>) -> List<&2, Tar.Wf>:
  [Tar.Wf{"in", z}]

# Dr.run(fuel, z, ss, 18, 1048576, 18)'s start
def d0(+z: List<&2, U32>, a0: Array<U32>, ss: List<&2, U32>) -> Dr.Ds:
  +n = U64.from_nat(List.length(&2, U32, z))
  +k = U64.clamp(n, (1048576 - 16 : U32))
  Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), a0, 0), k, n, 1048576, Rr.out_lim()), ss, U64.zero(), []}

# after m steps from the start with the requests L then any rest, the
# drive is at q
def DE(+z: List<&2, U32>, -a0: Array<U32>, +L: List<&2, U32>, q: Rr.Gq) -> Type:
  Sigma<&1, &1, Nat, m => Sigma<&1, &1, U64.U64, B => Sigma<&1, &1, List<&2, Dr.Wv>, A => @+rest: List<&2, U32> -> {G1.dst(m, d0(z, a0, G1.ap(L, rest)), z, Rr.out_lim()) == Dr.DQ{q, rest, B, A} : Dr.Ds}>>>

# for some requests L, each at least 32 KiB
def DL(+z: List<&2, U32>, -a0: Array<U32>, q: Rr.Gq) -> Type:
  Sigma<&1, &1, List<&2, U32>, L => Sigma<&1, &1, {Dr.all_ge(L, 32768) == True{} : Bool}, h => DE(z, a0, L, q)>>

# the drive stopped at RDone, its requests L then none
def DN(+z: List<&2, U32>, -a0: Array<U32>) -> Type:
  Sigma<&1, &1, List<&2, U32>, L => Sigma<&1, &1, {Dr.all_ge(L, 32768) == True{} : Bool}, h => Sigma<&1, &1, Nat, m => Sigma<&1, &1, List<&2, Dr.Wv>, A => {G1.dst(m, d0(z, a0, G1.ap(L, [])), z, Rr.out_lim()) == Dr.DEnd{A, Rr.RDone{}} : Dr.Ds}>>>>

# The invariant
# -------------

# the drive at tar's window a of the gzip source s
def wg(+z: List<&2, U32>, -a0: Array<U32>, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, a: Array<U32>) -> Type:
  Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GWin{a, n, eof, s})>

def wi(src: Tar.Src, a: Array<U32>, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match src:
    case Tar.CGz{s, n, eof, path}:
      wg(z, a0, s, n, eof, path, a)
    case Tar.CFile{n, base, size, path}:
      Empty
    case Tar.CIn{n, base, eof, path}:
      Empty

def xin(inner: Tar.St, src: Tar.Src, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match inner:
    case Tar.SWalk{p, a, off, size, n, x, v}:
      wi(src, a, z, a0)
    case Tar.SXSay{p, a, name, off, size, n, x, v}:
      wi(src, a, z, a0)
    case _:
      Empty

def xrun(st: Tar.St, ans: Tar.Ans, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match st:
    case Tar.SOFeed{w, s, start, k, path, f, o, x, v}:
      match ans:
        case Tar.AArr{a}:
          Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.gs_fed(a, start, k, s))>
        case _:
          Empty
    case Tar.SOYield{w, s, path, f, o, x, v}:
      match ans:
        case Tar.ANum{k}:
          Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.gs_go(s))>
        case _:
          Empty
    case Tar.SOArr{w, src, f, o, x, v}:
      match ans:
        case Tar.AArr{a}:
          wi(src, a, z, a0)
        case _:
          Empty
    case Tar.SOIn{inner, src, f, o}:
      match ans:
        case Tar.AGo{}:
          xin(inner, src, z, a0)
        case _:
          Empty
    case Tar.SOWin{w, a, src, o, x, v}:
      match ans:
        case Tar.ANum{k}:
          wi(src, a, z, a0)
        case _:
          Empty
    case Tar.SORd{w, q, path, o, x, v}:
      match ans:
        case Tar.ANum{k}:
          Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, q)>
        case _:
          Empty
    case _:
      Empty

def xstop(st: Tar.St, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match st:
    case Tar.SDie{}:
      Unit
    case Tar.SEnd{}:
      DN(z, a0)
    case _:
      Empty

def xs(stop: Bool, st: Tar.St, ans: Tar.Ans, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match stop:
    case True{}:
      xstop(st, z, a0)
    case False{}:
      xrun(st, ans, z, a0)

def xi(t: Tar.Xt, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}, w}:
      Sigma<&1, &1, {w == wz(z) : List<&2, Tar.Wf>}, h => xs(stop, st, ans, z, a0)>

# a request whose answer (from the world [in: z], any files) keeps it
def gi(g: Tar.Go, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  @files: List<&2, Tar.Wf> -> xi(Tar.xt_turn_w(g, files, wz(z)), z, a0)

def ai(act: Tar.Act, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  match act:
    case Tar.AcGo{g}:
      gi(g, z, a0)
    case Tar.AcWin{w, a, src}:
      wi(src, a, z, a0)
    case Tar.AcRd{w, q, path}:
      Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, q)>

# what the walk does next, as its value, equation and fact
def AD(e: Tar.Act, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  Sigma<&1, &1, Tar.Act, y => Sigma<&1, &1, {e == y : Tar.Act}, h => ai(y, z, a0)>>

# Drive steps
# -----------

# one step more
def DS1(m: Nat, -D: Dr.Ds, +z: List<&2, U32>, -a0: Array<U32>, -q: Rr.Gq, -rest: List<&2, U32>, -B: U64.U64, -A: List<&2, Dr.Wv>, de: {G1.dst(m, D, z, Rr.out_lim()) == Dr.DQ{q, rest, B, A} : Dr.Ds}) -> {G1.dst(1n+m, D, z, Rr.out_lim()) == Dr.dstep(Rr.out_lim(), q, z, rest, B, A) : Dr.Ds}:
  Equal.trans(Dr.Ds, G1.dst(1n+m, D, z, Rr.out_lim()), G1.dnext(G1.dst(m, D, z, Rr.out_lim()), z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), q, z, rest, B, A), G1.DC(m, D, z, Rr.out_lim()), Equal.cong(Dr.Ds, Dr.Ds, y => G1.dnext(y, z, Rr.out_lim()), G1.dst(m, D, z, Rr.out_lim()), Dr.DQ{q, rest, B, A}, de))

# a window that is not the last, its next drop asked
def GWF(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +w0: U32, +rest: List<&2, U32>, +B: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, Con{w0, rest}, B, A) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, False{}, s, Con{w0, rest}, B, A, Rr.out_lim()) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  {==}

# the last window: the drive ends, every member checked
def GWT(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +rest: List<&2, U32>, +B: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, rest, B, A) == Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, True{}, s, rest, B, A, Rr.out_lim()) == Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}} : Dr.Ds}
  {==}

# a fill: the same bytes into the same array
def FILE(+t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +rest: List<&2, U32>, +B: U64.U64, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.out_lim(), Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A) == Dr.DQ{Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, s), rest, B, A} : Dr.Ds}:
  %Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), AP.WBP(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start)) : {Dr.dstep(Rr.out_lim(), Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A) == Dr.DQ{Rr.gs_fed(_, start, k, s), rest, B, A} : Dr.Ds}
  {==}

# The window's requests
# ---------------------

# a put of k bytes of toArr(t) from j: the array comes back
def XPUT(+name: String, +t: Arr.D.BT, +k: Nat, +j: U32, -st: Tar.St, +files: List<&2, Tar.Wf>, +z: List<&2, U32>, -a0: Array<U32>, h: xs(False{}, st, Tar.AArr{Arr.AR.toArr(t)}, z, a0)) -> xi(Tar.Xt{st, Tar.xr_put(name, Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), []}, j), files), wz(z)}, z, a0):
  %Equal.sym(Tar.Rb, Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), []}, j), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, k, [], j)}, AP.RBP(t, k, [], j)) : xi(Tar.Xt{st, Tar.xr_put(name, _, files), wz(z)}, z, a0)
  ({==}, h)

def XAPP(+name: String, +t: Arr.D.BT, +k: Nat, +j: U32, -st: Tar.St, +files: List<&2, Tar.Wf>, +z: List<&2, U32>, -a0: Array<U32>, h: xs(False{}, st, Tar.AArr{Arr.AR.toArr(t)}, z, a0)) -> xi(Tar.Xt{st, Tar.xr_append(name, Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), []}, j), files), wz(z)}, z, a0):
  %Equal.sym(Tar.Rb, Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), []}, j), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, k, [], j)}, AP.RBP(t, k, [], j)) : xi(Tar.Xt{st, Tar.xr_append(name, _, files), wz(z)}, z, a0)
  ({==}, h)

# a member's put, cut to the window
def CUTD(+name: String, +t: Arr.D.BT, +off: U32, +size: U64.U64, +nc: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.cut(Tar.QPut{name, Arr.AR.toArr(t), (off + 512 : U32), 0}, off, size, nc, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  fs => XPUT(name, t, U32.to_nat(U64.clamp(size, Tar.room_at((off + 512 : U32), nc))), (off + 512 : U32), Tar.SOArr{Tar.WData{name, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), nc))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), nc)) : U32), Ustar.padding(size)}, Tar.CGz{s, n, eof, path}, f, o, x, v}, fs, z, a0, hw)

def WPD(bad: Bool, +c: String, v: Bool, +t: Arr.D.BT, +raw: String, +size: U64.U64, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_put(bad, v, 0n, Arr.AR.toArr(t), c, raw, size, off, n), Tar.CGz{s, n, eof, path}, f, o), z, a0):
  match bad:
    case True{}:
      fs => ({==}, hw)
    case False{}:
      match v:
        case True{}:
          fs => ({==}, hw)
        case False{}:
          CUTD(c, t, off, size, n, n, s, eof, path, f, o, True{}, False{}, z, a0, hw)

def WED(x: Bool, reg: Bool, v: Bool, +t: Arr.D.BT, +name: String, +size: U64.U64, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_emit(x, reg, v, 0n, Arr.AR.toArr(t), name, size, off, n), Tar.CGz{s, n, eof, path}, f, o), z, a0):
  match x:
    case False{}:
      fs => ({==}, hw)
    case True{}:
      match reg:
        case False{}:
          fs => ({==}, hw)
        case True{}:
          WPD(Tar.unsafe(Tar.clean(name, Ustar.head_is(name, 47))), Tar.clean(name, Ustar.head_is(name, 47)), v, t, name, size, off, n, s, eof, path, f, o, z, a0, hw)

def WSD(bad: Bool, x: Bool, reg: Bool, v: Bool, +t: Arr.D.BT, +name: String, +size: U64.U64, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_sum(bad, x, reg, v, 0n, Arr.AR.toArr(t), name, size, off, n), Tar.CGz{s, n, eof, path}, f, o), z, a0):
  match bad:
    case True{}:
      fs => ({==}, Unit{})
    case False{}:
      WED(x, reg, v, t, name, size, off, n, s, eof, path, f, o, z, a0, hw)

# a member's header decided
def WRD(+t: Arr.D.BT, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, False{}}, n, x, v), Tar.CGz{s, n, eof, path}, f, o), z, a0):
  WSD(U32.is_eq(kind, Ustar.bad_kind()), x, U32.is_eq(kind, 48) || U32.is_eq(kind, 0), v, t, name, size, off, n, s, eof, path, f, o, z, a0, hw)

# The refill: one drive step, the drop the drive makes for w0
# ----------------------------------------------------------

def RFE(+z: List<&2, U32>, -a0: Array<U32>, +L: List<&2, U32>, +w0: U32, +rest: List<&2, U32>, +m: Nat, +B: U64.U64, +A: List<&2, Dr.Wv>, +t: Arr.D.BT, +n: U32, -s: Rr.Gs, +s0: U32, de: {G1.dst(m, d0(z, a0, G1.ap(L, Con{w0, rest})), z, Rr.out_lim()) == Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, Con{w0, rest}, B, A} : Dr.Ds}, +ed: {Rr.drop_for(n, s0) == Rr.drop_for(n, w0) : U32}) -> {G1.dst(1n+m, d0(z, a0, G1.ap(G1.ap(L, [w0]), rest)), z, Rr.out_lim()) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, s0)), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}:
  %Equal.sym(U32, Rr.drop_for(n, s0), Rr.drop_for(n, w0), ed) : {G1.dst(1n+m, d0(z, a0, G1.ap(G1.ap(L, [w0]), rest)), z, Rr.out_lim()) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, _), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  %Equal.sym(List<&2, U32>, G1.ap(G1.ap(L, [w0]), rest), G1.ap(L, Con{w0, rest}), G1.APA(L, w0, rest)) : {G1.dst(1n+m, d0(z, a0, _), z, Rr.out_lim()) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, Con{w0, rest})), z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, Con{w0, rest}, B, A), Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, U64.add_u32(B, Rr.drop_for(n, w0)), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}},
    DS1(m, d0(z, a0, G1.ap(L, Con{w0, rest})), z, a0, Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, Con{w0, rest}, B, A, de),
    GWF(t, n, s, w0, rest, B, A, z, a0))

# the refilled window: the drive one step on, its requests L then w0
def RFD(w: Tar.Want, +o: U64.U64, +s0: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t)), rq: G1.RQ(n, s0)) -> AD(Tar.refill(f, o, w, s0, Arr.AR.toArr(t), Tar.CGz{s, n, False{}, path}, x, v), z, a0):
  match hw:
    case (hp, dl):
      match dl:
        case (+L, r1):
          match r1:
            case (+hL, r2):
              match r2:
                case (+m, r3):
                  match r3:
                    case (+B, r4):
                      match r4:
                        case (+A, de):
                          match rq:
                            case (+w0, r5):
                              match r5:
                                case (+ed, +h0):
                                  (Tar.refill(f, o, w, s0, Arr.AR.toArr(t), Tar.CGz{s, n, False{}, path}, x, v), ({==}, (hp, (G1.ap(L, [w0]), (G1.AGA(L, [w0], hL, G1.AG1(w0, h0)), (1n+m, (U64.add_u32(B, Rr.drop_for(n, w0)), (Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, +rest => RFE(z, a0, L, w0, rest, m, B, A, t, n, s, s0, de(Con{w0, rest}), ed)))))))))

# The window
# ----------

# a member's header: a pax or GNU header's read (WMeta), a name past 65536
# bytes (stop), or walk_next's decision
def HND(long: Bool, +name: String, +size: U64.U64, +kind: U32, +off: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_name(long, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match long:
    case True{}:
      (Tar.hd_name(True{}, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, fs => ({==}, Unit{})))
    case False{}:
      (Tar.hd_name(False{}, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, WRD(t, name, size, kind, off, n, s, eof, path, f, o, x, v, z, a0, hw)))

def HKD(meta: Bool, +name: String, +size: U64.U64, +kind: U32, +off: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_kind(meta, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match meta:
    case True{}:
      (Tar.hd_kind(True{}, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
    case False{}:
      HND(U32.is_lt(65536, Ustar.slen(name, 0)), name, size, kind, off, t, s, n, eof, path, f, o, x, v, z, a0, hw)

# A pax or GNU header's read (WMeta)
# ----------------------------------

# a scan of the window keeps its array
def MSAR(k: Nat, +m: Tar.Mx, g: Bool, +tt: U32, +t: Arr.D.BT) -> Sigma<&2, &2, Tar.Mx, m2 => Sigma<&2, &2, Bool, g2 => Sigma<&2, &2, U32, t2 => {Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(t), g}, tt) == (Tar.Ms{m2, Arr.AR.toArr(t), g2}, t2) : Tar.Ms & U32}>>>:
  match k:
    case 0n:
      (m, (g, (tt, {==})))
    case 1n+(+p):
      match g:
        case False{}:
          (m, (False{}, (tt, {==})))
        case True{}:
          +c = WB.MB(t, U32.to_nat(tt))
          %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), tt), (Arr.AR.toArr(t), c), WB.BAM(t, tt, U32.to_nat(tt), {==})) : Sigma<&2, &2, Tar.Mx, m2 => Sigma<&2, &2, Bool, g2 => Sigma<&2, &2, U32, t2 => {Tar.mx_scan(p, Tar.ms_byte(_, m), (tt + 1 : U32)) == (Tar.Ms{m2, Arr.AR.toArr(t), g2}, t2) : Tar.Ms & U32}>>>
          MSAR(p, Tar.mx_byte(m, c), Tar.mx_bytes(Tar.mx_byte(m, c)), (tt + 1 : U32), t)

def MSCD(k: Nat, +m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), r: Sigma<&2, &2, Tar.Mx, m2 => Sigma<&2, &2, Bool, g2 => Sigma<&2, &2, U32, t2 => {Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(t), True{}}, tt) == (Tar.Ms{m2, Arr.AR.toArr(t), g2}, t2) : Tar.Ms & U32}>>>) -> AD(Tar.mx_scanned(Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(t), True{}}, tt), Tar.CGz{s, n, eof, path}), z, a0):
  match r:
    case (+m2, r1):
      match r1:
        case (g2, r2):
          match r2:
            case (+t2, e):
              %Equal.sym(Tar.Ms & U32, Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(t), True{}}, tt), (Tar.Ms{m2, Arr.AR.toArr(t), g2}, t2), e) : AD(Tar.mx_scanned(_, Tar.CGz{s, n, eof, path}), z, a0)
              (Tar.mx_scanned((Tar.Ms{m2, Arr.AR.toArr(t), g2}, t2), Tar.CGz{s, n, eof, path}), ({==}, hw))

def MMBD(+m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_member(m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +mpath, +pl, +hp, +msize, +hs, +err}:
      match d:
        case HP.HD{+name, +size, +kind, +off, +end}:
          (Tar.mt_member(Tar.Mx{md, left, pad, rl, dg, key, mpath, pl, hp, msize, hs, err}, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, end}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, WRD(t, Ustar.pick_s(hp, Ustar.srev(mpath, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, n, s, eof, path, f, o, x, v, z, a0, hw)))

def MKXD(sk: Bool, lh: Bool, +m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_kind(True{}, sk, lh, m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +mpath, +pl, +hp, +msize, +hs, +err}:
      match d:
        case HP.HD{+name, +size, +kind, +off, +end}:
          (Tar.mt_kind(True{}, sk, lh, Tar.Mx{md, left, pad, rl, dg, key, mpath, pl, hp, msize, hs, err}, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, end}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))

def MKSD(lh: Bool, +m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_kind(False{}, True{}, lh, m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +mpath, +pl, +hp, +msize, +hs, +err}:
      match d:
        case HP.HD{+name, +size, +kind, +off, +end}:
          (Tar.mt_kind(False{}, True{}, lh, Tar.Mx{md, left, pad, rl, dg, key, mpath, pl, hp, msize, hs, err}, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, end}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))

def MKLD(+m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_kind(False{}, False{}, True{}, m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +mpath, +pl, +hp, +msize, +hs, +err}:
      match d:
        case HP.HD{+name, +size, +kind, +off, +end}:
          (Tar.mt_kind(False{}, False{}, True{}, Tar.Mx{md, left, pad, rl, dg, key, mpath, pl, hp, msize, hs, err}, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, end}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))

def MKDD(xh: Bool, sk: Bool, lh: Bool, +m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_kind(xh, sk, lh, m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match xh:
    case True{}:
      MKXD(sk, lh, m, d, t, s, n, eof, path, f, o, x, v, z, a0, hw)
    case False{}:
      match sk:
        case True{}:
          MKSD(lh, m, d, t, s, n, eof, path, f, o, x, v, z, a0, hw)
        case False{}:
          match lh:
            case True{}:
              MKLD(m, d, t, s, n, eof, path, f, o, x, v, z, a0, hw)
            case False{}:
              MMBD(m, d, t, s, n, eof, path, f, o, x, v, z, a0, hw)

def MHRD(+m: Tar.Mx, d: HP.HD, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_hdr(m, HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match d:
    case HP.HD{+name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (Tar.mt_hdr(m, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, True{}}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
        case False{}:
          MKDD(U32.is_eq(kind, 120), U32.is_eq(kind, 103) || U32.is_eq(kind, 75), U32.is_eq(kind, 76), m, HP.HD{name, size, kind, off, False{}}, t, s, n, eof, path, f, o, x, v, z, a0, hw)

def MHRX(+m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), r: HP.HK(t, Ustar.header_at(Arr.AR.toArr(t), tt, n))) -> AD(Tar.mt_hdr(m, Ustar.header_at(Arr.AR.toArr(t), tt, n), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match r:
    case (d, e):
      %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(t), tt, n), HP.hmk(Arr.AR.toArr(t), d), e) : AD(Tar.mt_hdr(m, _, n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0)
      MHRD(m, d, t, s, n, eof, path, f, o, x, v, z, a0, hw)

def MHDD(far: Bool, fits: Bool, +m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hr: {(U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32))) == far : Bool}) -> AD(Tar.mt_head(far, eof, fits, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, n, f, o, x, v), z, a0):
  match far:
    case True{}:
      MHRX(m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, HP.HAT(t, tt, n))
    case False{}:
      match fits:
        case True{}:
          match eof:
            case True{}:
              MHRX(m, tt, t, s, n, True{}, path, f, o, x, v, z, a0, hw, HP.HAT(t, tt, n))
            case False{}:
              RFD(Tar.WMeta{m, tt}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CHG(tt, n, 32768, U32.is_lt(32768, n), {==}, hr)))
        case False{}:
          match eof:
            case True{}:
              (Tar.mt_head(False{}, True{}, False{}, m, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, tt, n, f, o, x, v), ({==}, fs => ({==}, Unit{})))
            case False{}:
              RFD(Tar.WMeta{m, tt}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CHG(tt, n, 32768, U32.is_lt(32768, n), {==}, hr)))

def MTKD(md: Tar.Md, +m: Tar.Mx, +tt: U32, +room: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_take(md, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, room), z, a0):
  match md:
    case Tar.MHead{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))
    case Tar.MSkip{}:
      (Tar.mt_take(Tar.MSkip{}, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, room), ({==}, hw))
    case Tar.MLen{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))
    case Tar.MKey{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))
    case Tar.MPath{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))
    case Tar.MSize{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))
    case Tar.MVal{}:
      (Tar.mt_take(Tar.MVal{}, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, room), ({==}, hw))
    case Tar.MName{}:
      MSCD(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, MSAR(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), m, True{}, tt, t))

# no room left in the window: t at or past its end
def TK0(c: Bool, +tt: U32, +n: U32, +ec: {U32.is_lt(tt, n) == c : Bool}, +hn: {U32.is_eq(Tar.pick(c, (n - tt : U32), 0), 0) == True{} : Bool}) -> {U32.is_lt(tt, n) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      Empty.absurd({U32.is_lt(tt, n) == False{} : Bool}, G1.NZ(n, tt, ec, hn))

def MDT0D(none: Bool, +m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_data(True{}, none, eof, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, Tar.room_at(tt, n), f, o, x, v), z, a0):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +mpath, +pl, +hp, +msize, +hs, +err}:
      (Tar.mt_data(True{}, none, eof, Tar.Mx{md, left, pad, rl, dg, key, mpath, pl, hp, msize, hs, err}, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, Tar.room_at(tt, n), f, o, x, v), ({==}, hw))

def MDTD(done: Bool, none: Bool, +m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hn: {U32.is_eq(Tar.room_at(tt, n), 0) == none : Bool}) -> AD(Tar.mt_data(done, none, eof, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, Tar.room_at(tt, n), f, o, x, v), z, a0):
  match done:
    case True{}:
      MDT0D(none, m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw)
    case False{}:
      match none:
        case False{}:
          MTKD(Tar.mx_md_of(m), m, tt, Tar.room_at(tt, n), t, s, n, eof, path, f, o, x, v, z, a0, hw)
        case True{}:
          match eof:
            case True{}:
              (Tar.mt_data(False{}, True{}, True{}, m, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, tt, Tar.room_at(tt, n), f, o, x, v), ({==}, fs => ({==}, Unit{})))
            case False{}:
              RFD(Tar.WMeta{m, tt}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CLE(tt, n, 32768, U32.is_lt(32768, n), {==}, TK0(U32.is_lt(tt, n), tt, n, {==}, hn))))

def MERD(e1: Bool, e2: Bool, md: Tar.Md, +m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_err(e1, e2, md, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, n, Tar.room_at(tt, n), eof, f, o, x, v), z, a0):
  match e1:
    case True{}:
      (Tar.mt_err(True{}, e2, md, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, n, Tar.room_at(tt, n), eof, f, o, x, v), ({==}, fs => ({==}, Unit{})))
    case False{}:
      match e2:
        case True{}:
          (Tar.mt_err(False{}, True{}, md, m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, n, Tar.room_at(tt, n), eof, f, o, x, v), ({==}, fs => ({==}, Unit{})))
        case False{}:
          match md:
            case Tar.MHead{}:
              MHDD(U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32)), U32.is_lt(tt, n) && U32.is_le(512, Tar.room_at(tt, n)), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MSkip{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MLen{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MKey{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MPath{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MSize{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MVal{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})
            case Tar.MName{}:
              MDTD(U64.is_zero(Tar.mx_left(m)), U32.is_eq(Tar.room_at(tt, n), 0), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw, {==})

def MGD(+m: Tar.Mx, +tt: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.mt_go(m, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, tt, n, eof, f, o, x, v), z, a0):
  MERD(U32.is_eq(Tar.mx_err(m), 1), U32.is_eq(Tar.mx_err(m), 2), Tar.mx_md_of(m), m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw)

def HLD(d: HP.HD, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_live(HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match d:
    case HP.HD{+name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (Tar.hd_live(Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, True{}}, n, Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
        case False{}:
          HKD(Tar.meta_kind(kind), name, size, kind, off, t, s, n, eof, path, f, o, x, v, z, a0, hw)

def HLX(+t: Arr.D.BT, +tt: U32, +n: U32, r: HP.HK(t, Ustar.header_at_x(Arr.AR.toArr(t), tt, n)), s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(t), tt, n), n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match r:
    case (d, e):
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), tt, n), HP.hmk(Arr.AR.toArr(t), d), e) : AD(Tar.hd_live(_, n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0)
      HLD(d, t, n, s, eof, path, f, o, x, v, z, a0, hw)

# a head read where the window holds 32 KiB past it: walked if it fits,
# refilled at tt (at least 32 KiB) if far, else larger than the window
def HIND(fits: Bool, far: Bool, +t: Arr.D.BT, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t)), +hf: {U32.is_le(32768, tt) == far : Bool}) -> AD(Tar.hd_in(fits, far, Arr.AR.toArr(t), name, size, kind, off, end, tt, n, Tar.CGz{s, n, False{}, path}, f, o, x, v), z, a0):
  match fits:
    case True{}:
      HLD(HP.HD{name, size, kind, off, end}, t, n, s, False{}, path, f, o, x, v, z, a0, hw)
    case False{}:
      match far:
        case True{}:
          RFD(Tar.WHead{tt}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQF(n, tt, hf))
        case False{}:
          (Tar.hd_in(False{}, False{}, Arr.AR.toArr(t), name, size, kind, off, end, tt, n, Tar.CGz{s, n, False{}, path}, f, o, x, v), ({==}, fs => ({==}, Unit{})))

def HFD(d: HP.HD, +t: Arr.D.BT, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t))) -> AD(Tar.hd_fit(HP.hmk(Arr.AR.toArr(t), d), tt, n, Tar.CGz{s, n, False{}, path}, f, o, x, v), z, a0):
  match d:
    case HP.HD{+name, +size, +kind, +off, +end}:
      HIND(end || (U32.is_lt(off, 4294966784) && U32.is_le((off + 512 : U32), n)), U32.is_le(32768, tt), t, name, size, kind, off, end, tt, n, s, path, f, o, x, v, z, a0, hw, {==})

def HFX(+t: Arr.D.BT, +tt: U32, +n: U32, r: HP.HK(t, Ustar.header_at_x(Arr.AR.toArr(t), tt, n)), s: Rr.Gs, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t))) -> AD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(t), tt, n), tt, n, Tar.CGz{s, n, False{}, path}, f, o, x, v), z, a0):
  match r:
    case (d, e):
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), tt, n), HP.hmk(Arr.AR.toArr(t), d), e) : AD(Tar.hd_fit(_, tt, n, Tar.CGz{s, n, False{}, path}, f, o, x, v), z, a0)
      HFD(d, t, tt, n, s, path, f, o, x, v, z, a0, hw)

def HGD(eof: Bool, room: Bool, +t: Arr.D.BT, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hr: {(U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32))) == room : Bool}) -> AD(Tar.hd_go(eof, room, Arr.AR.toArr(t), tt, n, Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match eof:
    case True{}:
      HLX(t, tt, n, HP.HX(t, tt, n), s, True{}, path, f, o, x, v, z, a0, hw)
    case False{}:
      match room:
        case True{}:
          HFX(t, tt, n, HP.HX(t, tt, n), s, path, f, o, x, v, z, a0, hw)
        case False{}:
          RFD(Tar.WHead{tt}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CHG(tt, n, 32768, U32.is_lt(32768, n), {==}, hr)))

def DTD(done: Bool, none: Bool, +eof: Bool, +name: String, +left: U64.U64, +tt: U32, +pad: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hd: {U64.is_zero(left) == done : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.room_at(tt, n)), 0) == none : Bool}) -> AD(Tar.dt_go(done, none, eof, name, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match done:
    case True{}:
      (Tar.dt_go(True{}, none, eof, name, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
    case False{}:
      match none:
        case False{}:
          (Tar.dt_go(False{}, False{}, eof, name, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, fs => XAPP(name, t, U32.to_nat(U64.clamp(left, Tar.room_at(tt, n))), tt, Tar.SOArr{Tar.WData{name, U64.sub_u32(left, U64.clamp(left, Tar.room_at(tt, n))), (tt + U64.clamp(left, Tar.room_at(tt, n)) : U32), pad}, Tar.CGz{s, n, eof, path}, f, o, x, v}, fs, z, a0, hw)))
        case True{}:
          match eof:
            case True{}:
              (Tar.dt_go(False{}, True{}, True{}, name, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, f, o, x, v), ({==}, fs => ({==}, Unit{})))
            case False{}:
              RFD(Tar.WData{name, left, tt, pad}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CDU(left, n, tt, 32768, hd, hn)))

def SKD(done: Bool, none: Bool, +eof: Bool, +left: U64.U64, +tt: U32, +pad: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hd: {U64.is_zero(left) == done : Bool}, +hn: {U32.is_eq(U64.clamp(left, Tar.room_at(tt, n)), 0) == none : Bool}) -> AD(Tar.sk_go(done, none, eof, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match done:
    case True{}:
      (Tar.sk_go(True{}, none, eof, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
    case False{}:
      match none:
        case False{}:
          (Tar.sk_go(False{}, False{}, eof, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), ({==}, hw))
        case True{}:
          match eof:
            case True{}:
              (Tar.sk_go(False{}, True{}, True{}, left, U64.clamp(left, Tar.room_at(tt, n)), tt, pad, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, f, o, x, v), ({==}, fs => ({==}, Unit{})))
            case False{}:
              RFD(Tar.WSkip{left, tt, pad}, o, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CDU(left, n, tt, 32768, hd, hn)))

# the last window read: the drive ends at RDone
def FIND(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +path: String, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, True{}, path, Arr.AR.toArr(t))) -> DN(z, a0):
  match hw:
    case (hp, dl):
      match dl:
        case (+L, r1):
          match r1:
            case (+hL, r2):
              match r2:
                case (+m, r3):
                  match r3:
                    case (+B, r4):
                      match r4:
                        case (+A, de):
                          (L, (hL, (1n+m, (Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, [])), z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], B, A), Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}}, DS1(m, d0(z, a0, G1.ap(L, [])), z, a0, Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, [], B, A, de([])), GWT(t, n, s, [], B, A, z, a0))))))

def EGD(eof: Bool, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.end_go(eof, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, o, x, v), z, a0):
  match eof:
    case True{}:
      (Tar.end_go(True{}, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, f, o, x, v), ({==}, fs => ({==}, FIND(t, n, s, path, z, a0, hw))))
    case False{}:
      RFD(Tar.WEnd{}, o, n, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, n, G1.CEND(n, 32768, U32.is_lt(32768, n), {==})))

def WWD(w: Tar.Want, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.win_want(w, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, n, eof, f, o, x, v), z, a0):
  match w:
    case Tar.WHead{+tt}:
      HGD(eof, U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32)), t, tt, n, s, path, f, o, x, v, z, a0, hw, {==})
    case Tar.WData{+name, +left, +tt, +pad}:
      DTD(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(tt, n)), 0), eof, name, left, tt, pad, t, s, n, path, f, o, x, v, z, a0, hw, {==}, {==})
    case Tar.WSkip{+left, +tt, +pad}:
      SKD(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(tt, n)), 0), eof, left, tt, pad, t, s, n, path, f, o, x, v, z, a0, hw, {==}, {==})
    case Tar.WEnd{}:
      EGD(eof, t, s, n, path, f, o, x, v, z, a0, hw)
    case Tar.WMeta{+m, +tt}:
      MGD(m, tt, t, s, n, eof, path, f, o, x, v, z, a0, hw)

# the window's array, as toArr(t)
def WGT(+z: List<&2, U32>, -a0: Array<U32>, -s: Rr.Gs, +n: U32, +eof: Bool, +path: String, -a: Array<U32>, +t: Arr.D.BT, +e: {Arr.AR.toArr(t) == a : Array<U32>}, h: wg(z, a0, s, n, eof, path, a)) -> wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)):
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e) : wg(z, a0, s, n, eof, path, _)
  h

def WIG(w: Tar.Want, -a: Array<U32>, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, hw: wg(z, a0, s, n, eof, path, a)) -> AD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), w, a, f, o, x, v), z, a0):
  match r:
    case (+t, +e):
      %e : AD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), w, _, f, o, x, v), z, a0)
      WWD(w, t, s, n, eof, path, f, o, x, v, z, a0, WGT(z, a0, s, n, eof, path, a, t, e, hw))

def WIND(src: Tar.Src, w: Tar.Want, a: Array<U32>, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wi(src, a, z, a0)) -> AD(Tar.win_go(Tar.src_win(src), w, a, f, o, x, v), z, a0):
  match src:
    case Tar.CGz{s, +n, +eof, +path}:
      WIG(w, a, s, n, eof, path, f, o, x, v, z, a0, WB.MIR(a), hw)
    case Tar.CFile{n, base, size, path}:
      Empty.absurd(AD(Tar.win_go(Tar.src_win(Tar.CFile{n, base, size, path}), w, a, f, o, x, v), z, a0), hw)
    case Tar.CIn{n, base, eof, path}:
      Empty.absurd(AD(Tar.win_go(Tar.src_win(Tar.CIn{n, base, eof, path}), w, a, f, o, x, v), z, a0), hw)

# The source's requests
# ---------------------

def FILLD(+files: List<&2, Tar.Wf>, +f: Nat, +o: U64.U64, -w: Tar.Want, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, dl: DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})) -> xi(Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, Arr.AR.toArr(t), start, k}, Tar.SOFeed{w, s, start, k, "in", f, o, x, v}}, files, wz(z)), z, a0):
  match dl:
    case (+L, r1):
      match r1:
        case (+hL, r2):
          match r2:
            case (+m, r3):
              match r3:
                case (+B, r4):
                  match r4:
                    case (+A, de):
                      ({==}, ({==}, (L, (hL, (1n+m, (B, (A, +rest => Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, rest)), z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A), Dr.DQ{Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, s), rest, B, A}, DS1(m, d0(z, a0, G1.ap(L, rest)), z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, rest, B, A, de(rest)), FILE(t, off, start, k, s, rest, B, A, z, a0)))))))))

def YLD(+files: List<&2, Tar.Wf>, +f: Nat, +o: U64.U64, -w: Tar.Want, -s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GYield{s})>) -> xi(Tar.xt_turn_w(Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, path, f, o, x, v}}, files, wz(z)), z, a0):
  match h:
    case (hp, dl):
      match dl:
        case (+L, r1):
          match r1:
            case (+hL, r2):
              match r2:
                case (+m, r3):
                  match r3:
                    case (+B, r4):
                      match r4:
                        case (+A, de):
                          ({==}, (hp, (L, (hL, (1n+m, (B, (A, +rest => DS1(m, d0(z, a0, G1.ap(L, rest)), z, a0, Rr.GYield{s}, rest, B, A, de(rest)))))))))

# a fill asked: its array as toArr(t)
def HFT(+z: List<&2, U32>, -a0: Array<U32>, -a: Array<U32>, +t: Arr.D.BT, +e: {Arr.AR.toArr(t) == a : Array<U32>}, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +path: String, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{a, off, start, k, s})>) -> Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})>:
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e) : Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{_, off, start, k, s})>
  h

# the fill from the file "in" (not the standard input)
def RFIN(+f: Nat, +o: U64.U64, w: Tar.Want, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, dl: DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})) -> AD(Tar.rd_step(f, o, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, "in", x, v), z, a0):
  (Tar.rd_step(f, o, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, "in", x, v), ({==}, fs => FILLD(fs, f, o, w, t, off, start, k, s, x, v, z, a0, dl)))

def RFP(+f: Nat, +o: U64.U64, w: Tar.Want, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})>) -> AD(Tar.rd_step(f, o, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, path, x, v), z, a0):
  match h:
    case (+hp, dl):
      %Equal.sym(String, path, "in", hp) : AD(Tar.rd_step(f, o, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, _, x, v), z, a0)
      RFIN(f, o, w, t, off, start, k, s, x, v, z, a0, dl)

def RFIL(+f: Nat, +o: U64.U64, w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{a, off, start, k, s})>) -> AD(Tar.rd_step(f, o, w, Rr.GFill{a, off, start, k, s}, path, x, v), z, a0):
  match r:
    case (+t, +e):
      %e : AD(Tar.rd_step(f, o, w, Rr.GFill{_, off, start, k, s}, path, x, v), z, a0)
      RFP(f, o, w, t, off, start, k, s, path, x, v, z, a0, HFT(z, a0, a, t, e, off, start, k, s, path, h))

def RDD(+f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, q)>) -> AD(Tar.rd_step(f, o, w, q, path, x, v), z, a0):
  match q:
    case Rr.GWin{a, n, eof, s}:
      (Tar.rd_step(f, o, w, Rr.GWin{a, n, eof, s}, path, x, v), ({==}, h))
    case Rr.GFill{a, +off, +start, +k, s}:
      RFIL(f, o, w, a, off, start, k, s, path, x, v, z, a0, WB.MIR(a), h)
    case Rr.GYield{s}:
      (Tar.rd_step(f, o, w, Rr.GYield{s}, path, x, v), ({==}, fs => YLD(fs, f, o, w, s, path, x, v, z, a0, h)))
    case Rr.GBad{st}:
      (Tar.rd_step(f, o, w, Rr.GBad{st}, path, x, v), ({==}, fs => ({==}, Unit{})))

# a request as its value, equation and fact
def GD(e: Tar.Go, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  Sigma<&1, &1, Tar.Go, y => Sigma<&1, &1, {e == y : Tar.Go}, h => gi(y, z, a0)>>

# the inner fuel spent: a yield (the window or the reader kept), or the
# step limit
def PKW(zb: Bool, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hy: wi(src, a, z, a0)) -> GD(Tar.park_win(zb, o, w, a, src, x, v), z, a0):
  match zb:
    case True{}:
      (Tar.park_win(True{}, o, w, a, src, x, v), ({==}, fs => ({==}, Unit{})))
    case False{}:
      (Tar.park_win(False{}, o, w, a, src, x, v), ({==}, fs => ({==}, hy)))

def PKR(zb: Bool, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hy: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, q)>) -> GD(Tar.park_rd(zb, o, w, q, path, x, v), z, a0):
  match zb:
    case True{}:
      (Tar.park_rd(True{}, o, w, q, path, x, v), ({==}, fs => ({==}, Unit{})))
    case False{}:
      (Tar.park_rd(False{}, o, w, q, path, x, v), ({==}, fs => ({==}, hy)))

# the walk until its next request keeps the invariant
def PLD(+F: Nat, +o: U64.U64, -act0: Tar.Act, +z: List<&2, U32>, -a0: Array<U32>, r: AD(act0, z, a0), +x: Bool, +v: Bool) -> GD(Tar.pl_go(F, o, act0, x, v), z, a0):
  match F:
    case 0n:
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GD(Tar.pl_go(0n, o, _, x, v), z, a0)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GD(Tar.pl_go(0n, o, _, x, v), z, a0)
                  PKW(U64.is_zero(o), o, w, a, src, x, v, z, a0, hy)
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GD(Tar.pl_go(0n, o, _, x, v), z, a0)
                  PKR(U64.is_zero(o), o, w, b, path, x, v, z, a0, hy)
    case 1n+(+p):
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GD(Tar.pl_go(1n+p, o, _, x, v), z, a0)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GD(Tar.pl_go(1n+p, o, _, x, v), z, a0)
                  PLD(p, o, Tar.win_go(Tar.src_win(src), w, a, p, o, x, v), z, a0, WIND(src, w, a, p, o, x, v, z, a0, hy), x, v)
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GD(Tar.pl_go(1n+p, o, _, x, v), z, a0)
                  PLD(p, o, Tar.rd_step(p, o, w, b, path, x, v), z, a0, RDD(p, o, w, b, path, x, v, z, a0, hy), x, v)
