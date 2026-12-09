# tar x on gzip'd input, in lockstep with gzip-frame's drive (drive.bend)
# of the same input z, read from the world [in: z]. The drive's start with
# requests ss is d0(z, a0, ss) (Dr.run's, input windows of 1 MiB, 2^18 words).
# The invariant (xi): a state of tar's run waiting for an answer has the
# drive, after some m steps from d0(z, a0, ap(L, rest)) for every rest (L: the
# drop requests tar made so far, each at least 32 KiB), at the request
# tar's state answers next: a fill (gs_fed), a yield (gs_go), or the
# window tar is reading (GWin, the array tar holds); a run that stopped
# died, or finished with the drive stopped at RDone (DN). The walk in a
# window keeps the drive's GWin (the array is toArr(t) for a Data tree t:
# ustar's MIR; header reads keep it, hp's HX; a put or an append reads it,
# ap's RBP), and leaves it at a refill, one drive step later, dropping
# what the drive drops for the next request (gb1's RQ at each site).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/wb.bend as WB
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
  +n = BL.len(z)
  +k = Dr.pick(U32.is_lt(n, (1048576 - 16 : U32)), n, (1048576 - 16 : U32))
  Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), a0, 0), k, n, 1048576, 18n), ss, 0, []}

# after m steps from the start with the requests L then any rest, the
# drive is at q
def DE(+z: List<&2, U32>, -a0: Array<U32>, +L: List<&2, U32>, q: Rr.Gq) -> Type:
  Sigma<&1, &1, Nat, m => Sigma<&1, &1, U32, B => Sigma<&1, &1, List<&2, Dr.Wv>, A => @+rest: List<&2, U32> -> {G1.dst(m, d0(z, a0, G1.ap(L, rest)), z) == Dr.DQ{q, rest, B, A} : Dr.Ds}>>>

# for some requests L, each at least 32 KiB
def DL(+z: List<&2, U32>, -a0: Array<U32>, q: Rr.Gq) -> Type:
  Sigma<&1, &1, List<&2, U32>, L => Sigma<&1, &1, {Dr.all_ge(L, 32768) == True{} : Bool}, h => DE(z, a0, L, q)>>

# the drive stopped at RDone, its requests L then none
def DN(+z: List<&2, U32>, -a0: Array<U32>) -> Type:
  Sigma<&1, &1, List<&2, U32>, L => Sigma<&1, &1, {Dr.all_ge(L, 32768) == True{} : Bool}, h => Sigma<&1, &1, Nat, m => Sigma<&1, &1, List<&2, Dr.Wv>, A => {G1.dst(m, d0(z, a0, G1.ap(L, [])), z) == Dr.DEnd{A, Rr.RDone{}} : Dr.Ds}>>>>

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
    case Tar.CMem{n}:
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
    case Tar.SOFeed{w, s, start, k, path, f, x, v}:
      match ans:
        case Tar.AArr{a}:
          Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.gs_fed(a, start, k, s))>
        case _:
          Empty
    case Tar.SOYield{w, s, path, f, x, v}:
      match ans:
        case Tar.ANum{k}:
          Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.gs_go(s))>
        case _:
          Empty
    case Tar.SOArr{w, src, f, x, v}:
      match ans:
        case Tar.AArr{a}:
          wi(src, a, z, a0)
        case _:
          Empty
    case Tar.SOIn{inner, src, f}:
      match ans:
        case Tar.AGo{}:
          xin(inner, src, z, a0)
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
def DS1(m: Nat, -D: Dr.Ds, +z: List<&2, U32>, -a0: Array<U32>, -q: Rr.Gq, -rest: List<&2, U32>, -B: U32, -A: List<&2, Dr.Wv>, de: {G1.dst(m, D, z) == Dr.DQ{q, rest, B, A} : Dr.Ds}) -> {G1.dst(1n+m, D, z) == Dr.dstep(q, z, rest, B, A) : Dr.Ds}:
  Equal.trans(Dr.Ds, G1.dst(1n+m, D, z), G1.dnext(G1.dst(m, D, z), z), Dr.dstep(q, z, rest, B, A), G1.DC(m, D, z), Equal.cong(Dr.Ds, Dr.Ds, y => G1.dnext(y, z), G1.dst(m, D, z), Dr.DQ{q, rest, B, A}, de))

# a window that is not the last, its next drop asked
def GWF(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +w0: U32, +rest: List<&2, U32>, +B: U32, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, Con{w0, rest}, B, A) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, False{}, s, Con{w0, rest}, B, A) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  {==}

# the last window: the drive ends, every member checked
def GWT(+t: Arr.D.BT, +n: U32, -s: Rr.Gs, +rest: List<&2, U32>, +B: U32, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, rest, B, A) == Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}} : Dr.Ds}:
  %Equal.sym(Dr.Gb, Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0)) : {Dr.dw_win(_, n, True{}, s, rest, B, A) == Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}} : Dr.Ds}
  {==}

# a fill: the same bytes into the same array
def FILE(+t: Arr.D.BT, +off: U32, +start: U32, +k: U32, -s: Rr.Gs, +rest: List<&2, U32>, +B: U32, +A: List<&2, Dr.Wv>, +z: List<&2, U32>, -a0: Array<U32>) -> {Dr.dstep(Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A) == Dr.DQ{Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, s), rest, B, A} : Dr.Ds}:
  %Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), AP.WBP(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start)) : {Dr.dstep(Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A) == Dr.DQ{Rr.gs_fed(_, start, k, s), rest, B, A} : Dr.Ds}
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
def CUTD(+name: String, +t: Arr.D.BT, +off: U32, +size: U32, +nc: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.cut(Tar.QPut{name, Arr.AR.toArr(t), (off + 512 : U32), size}, off, size, nc, Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  fs => XPUT(name, t, U32.to_nat(Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), nc), (nc - (off + 512 : U32) : U32), 0))), (off + 512 : U32), Tar.SOArr{Tar.WData{name, (size - Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), nc), (nc - (off + 512 : U32) : U32), 0)) : U32), ((off + 512 : U32) + Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), nc), (nc - (off + 512 : U32) : U32), 0)) : U32), Tar.next_off(off, size)}, Tar.CGz{s, n, eof, path}, f, x, v}, fs, z, a0, hw)

def WPD(bad: Bool, +c: String, v: Bool, +t: Arr.D.BT, +raw: String, +size: U32, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_put(bad, v, 0n, Arr.AR.toArr(t), c, raw, size, off, n), Tar.CGz{s, n, eof, path}, f), z, a0):
  match bad:
    case True{}:
      fs => ({==}, hw)
    case False{}:
      match v:
        case True{}:
          fs => ({==}, hw)
        case False{}:
          CUTD(c, t, off, size, n, n, s, eof, path, f, True{}, False{}, z, a0, hw)

def WED(x: Bool, reg: Bool, v: Bool, +t: Arr.D.BT, +name: String, +size: U32, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_emit(x, reg, v, 0n, Arr.AR.toArr(t), name, size, off, n), Tar.CGz{s, n, eof, path}, f), z, a0):
  match x:
    case False{}:
      fs => ({==}, hw)
    case True{}:
      match reg:
        case False{}:
          fs => ({==}, hw)
        case True{}:
          WPD(Tar.unsafe(Tar.clean(name, Ustar.head_is(name, 47))), Tar.clean(name, Ustar.head_is(name, 47)), v, t, name, size, off, n, s, eof, path, f, z, a0, hw)

def WSD(bad: Bool, x: Bool, reg: Bool, v: Bool, +t: Arr.D.BT, +name: String, +size: U32, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_sum(bad, x, reg, v, 0n, Arr.AR.toArr(t), name, size, off, n), Tar.CGz{s, n, eof, path}, f), z, a0):
  match bad:
    case True{}:
      fs => ({==}, Unit{})
    case False{}:
      WED(x, reg, v, t, name, size, off, n, s, eof, path, f, z, a0, hw)

# a member's header decided
def WRD(+t: Arr.D.BT, +name: String, +size: U32, +kind: U32, +off: U32, +n: U32, -s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> gi(Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{Arr.AR.toArr(t), name, size, kind, off, False{}}, n, x, v), Tar.CGz{s, n, eof, path}, f), z, a0):
  WSD(U32.is_eq(kind, Ustar.bad_kind()), x, U32.is_eq(kind, 48) || U32.is_eq(kind, 0), v, t, name, size, off, n, s, eof, path, f, z, a0, hw)

# The refill: one drive step, the drop the drive makes for w0
# ----------------------------------------------------------

def RFE(+z: List<&2, U32>, -a0: Array<U32>, +L: List<&2, U32>, +w0: U32, +rest: List<&2, U32>, +m: Nat, +B: U32, +A: List<&2, Dr.Wv>, +t: Arr.D.BT, +n: U32, -s: Rr.Gs, +s0: U32, de: {G1.dst(m, d0(z, a0, G1.ap(L, Con{w0, rest})), z) == Dr.DQ{Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, Con{w0, rest}, B, A} : Dr.Ds}, +ed: {Rr.drop_for(n, s0) == Rr.drop_for(n, w0) : U32}) -> {G1.dst(1n+m, d0(z, a0, G1.ap(G1.ap(L, [w0]), rest)), z) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, s0)), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}:
  %Equal.sym(U32, Rr.drop_for(n, s0), Rr.drop_for(n, w0), ed) : {G1.dst(1n+m, d0(z, a0, G1.ap(G1.ap(L, [w0]), rest)), z) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, _), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  %Equal.sym(List<&2, U32>, G1.ap(G1.ap(L, [w0]), rest), G1.ap(L, Con{w0, rest}), G1.APA(L, w0, rest)) : {G1.dst(1n+m, d0(z, a0, _), z) == Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}} : Dr.Ds}
  Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, Con{w0, rest})), z), Dr.dstep(Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, z, Con{w0, rest}, B, A), Dr.DQ{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(n, w0)), rest, (B + Rr.drop_for(n, w0) : U32), Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}},
    DS1(m, d0(z, a0, G1.ap(L, Con{w0, rest})), z, a0, Rr.GWin{Arr.AR.toArr(t), n, False{}, s}, Con{w0, rest}, B, A, de),
    GWF(t, n, s, w0, rest, B, A, z, a0))

# the refilled window: the drive one step on, its requests L then w0
def RFD(w: Tar.Want, +s0: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t)), rq: G1.RQ(n, s0)) -> AD(Tar.refill(f, w, s0, Arr.AR.toArr(t), Tar.CGz{s, n, False{}, path}, x, v), z, a0):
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
                                  (Tar.refill(f, w, s0, Arr.AR.toArr(t), Tar.CGz{s, n, False{}, path}, x, v), ({==}, (hp, (G1.ap(L, [w0]), (G1.AGA(L, [w0], hL, G1.AG1(w0, h0)), (1n+m, ((B + Rr.drop_for(n, w0) : U32), (Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, +rest => RFE(z, a0, L, w0, rest, m, B, A, t, n, s, s0, de(Con{w0, rest}), ed)))))))))

# The window
# ----------

def HED(end: Bool, fits: Bool, +t: Arr.D.BT, +name: String, +size: U32, +kind: U32, +off: U32, +n: U32, s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_end(end, fits, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match end:
    case True{}:
      (Tar.hd_end(True{}, fits, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, x, v), ({==}, hw))
    case False{}:
      match fits:
        case False{}:
          (Tar.hd_end(False{}, False{}, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, x, v), ({==}, fs => ({==}, Unit{})))
        case True{}:
          (Tar.hd_end(False{}, True{}, Arr.AR.toArr(t), name, size, kind, off, n, Tar.CGz{s, n, eof, path}, f, x, v), ({==}, WRD(t, name, size, kind, off, n, s, eof, path, f, x, v, z, a0, hw)))

def HLD(d: HP.HD, +t: Arr.D.BT, +n: U32, s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_live(HP.hmk(Arr.AR.toArr(t), d), n, Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match d:
    case HP.HD{+name, +size, +kind, +off, end}:
      HED(end, U32.is_le(size, 2147483648), t, name, size, kind, off, n, s, eof, path, f, x, v, z, a0, hw)

def HLX(+t: Arr.D.BT, +tt: U32, +n: U32, r: HP.HK(t, Ustar.header_at_x(Arr.AR.toArr(t), tt, n)), s: Rr.Gs, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(t), tt, n), n, Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match r:
    case (d, e):
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), tt, n), HP.hmk(Arr.AR.toArr(t), d), e) : AD(Tar.hd_live(_, n, Tar.CGz{s, n, eof, path}, f, x, v), z, a0)
      HLD(d, t, n, s, eof, path, f, x, v, z, a0, hw)

# a head read where the window holds 32 KiB past it: walked if it fits,
# refilled at tt (at least 32 KiB) if far, else larger than the window
def HIND(fits: Bool, far: Bool, +t: Arr.D.BT, +name: String, +size: U32, +kind: U32, +off: U32, end: Bool, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t)), +hf: {U32.is_le(32768, tt) == far : Bool}) -> AD(Tar.hd_in(fits, far, Arr.AR.toArr(t), name, size, kind, off, end, tt, n, Tar.CGz{s, n, False{}, path}, f, x, v), z, a0):
  match fits:
    case True{}:
      HLD(HP.HD{name, size, kind, off, end}, t, n, s, False{}, path, f, x, v, z, a0, hw)
    case False{}:
      match far:
        case True{}:
          RFD(Tar.WHead{tt}, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQF(n, tt, hf))
        case False{}:
          (Tar.hd_in(False{}, False{}, Arr.AR.toArr(t), name, size, kind, off, end, tt, n, Tar.CGz{s, n, False{}, path}, f, x, v), ({==}, fs => ({==}, Unit{})))

def HFD(d: HP.HD, +t: Arr.D.BT, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t))) -> AD(Tar.hd_fit(HP.hmk(Arr.AR.toArr(t), d), tt, n, Tar.CGz{s, n, False{}, path}, f, x, v), z, a0):
  match d:
    case HP.HD{+name, +size, +kind, +off, +end}:
      HIND(end || (U32.is_lt(off, 4294966784) && U32.is_le((off + 512 : U32), n)), U32.is_le(32768, tt), t, name, size, kind, off, end, tt, n, s, path, f, x, v, z, a0, hw, {==})

def HFX(+t: Arr.D.BT, +tt: U32, +n: U32, r: HP.HK(t, Ustar.header_at_x(Arr.AR.toArr(t), tt, n)), s: Rr.Gs, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, False{}, path, Arr.AR.toArr(t))) -> AD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(t), tt, n), tt, n, Tar.CGz{s, n, False{}, path}, f, x, v), z, a0):
  match r:
    case (d, e):
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), tt, n), HP.hmk(Arr.AR.toArr(t), d), e) : AD(Tar.hd_fit(_, tt, n, Tar.CGz{s, n, False{}, path}, f, x, v), z, a0)
      HFD(d, t, tt, n, s, path, f, x, v, z, a0, hw)

def HGD(eof: Bool, room: Bool, +t: Arr.D.BT, +tt: U32, +n: U32, s: Rr.Gs, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hr: {(U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32))) == room : Bool}) -> AD(Tar.hd_go(eof, room, Arr.AR.toArr(t), tt, n, Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match eof:
    case True{}:
      HLX(t, tt, n, HP.HX(t, tt, n), s, True{}, path, f, x, v, z, a0, hw)
    case False{}:
      match room:
        case True{}:
          HFX(t, tt, n, HP.HX(t, tt, n), s, path, f, x, v, z, a0, hw)
        case False{}:
          RFD(Tar.WHead{tt}, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CHG(tt, n, 32768, U32.is_lt(32768, n), {==}, hr)))

def DTD(done: Bool, none: Bool, +eof: Bool, +name: String, +left: U32, +tt: U32, +next: U32, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)), +hd: {U32.is_eq(left, 0) == done : Bool}, +hn: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), 0) == none : Bool}) -> AD(Tar.dt_go(done, none, eof, name, left, Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), tt, next, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match done:
    case True{}:
      (Tar.dt_go(True{}, none, eof, name, left, Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), tt, next, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, x, v), ({==}, hw))
    case False{}:
      match none:
        case False{}:
          (Tar.dt_go(False{}, False{}, eof, name, left, Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), tt, next, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, x, v), ({==}, fs => XAPP(name, t, U32.to_nat(Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0))), tt, Tar.SOArr{Tar.WData{name, (left - Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)) : U32), (tt + Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)) : U32), next}, Tar.CGz{s, n, eof, path}, f, x, v}, fs, z, a0, hw)))
        case True{}:
          match eof:
            case True{}:
              (Tar.dt_go(False{}, True{}, True{}, name, left, Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), tt, next, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, f, x, v), ({==}, fs => ({==}, Unit{})))
            case False{}:
              RFD(Tar.WData{name, left, tt, next}, tt, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, tt, G1.CDT(left, n, tt, 32768, hd, hn)))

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
                          (L, (hL, (1n+m, (Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, [])), z), Dr.dstep(Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, z, [], B, A), Dr.DEnd{Con{Dr.Wv{B, List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))}, A}, Rr.RDone{}}, DS1(m, d0(z, a0, G1.ap(L, [])), z, a0, Rr.GWin{Arr.AR.toArr(t), n, True{}, s}, [], B, A, de([])), GWT(t, n, s, [], B, A, z, a0))))))

def EGD(eof: Bool, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.end_go(eof, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, f, x, v), z, a0):
  match eof:
    case True{}:
      (Tar.end_go(True{}, Arr.AR.toArr(t), Tar.CGz{s, n, True{}, path}, f, x, v), ({==}, fs => ({==}, FIND(t, n, s, path, z, a0, hw))))
    case False{}:
      RFD(Tar.WEnd{}, n, t, s, n, path, f, x, v, z, a0, hw, G1.RQC(n, n, G1.CEND(n, 32768, U32.is_lt(32768, n), {==})))

def WWD(w: Tar.Want, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wg(z, a0, s, n, eof, path, Arr.AR.toArr(t))) -> AD(Tar.win_want(w, Arr.AR.toArr(t), Tar.CGz{s, n, eof, path}, n, eof, f, x, v), z, a0):
  match w:
    case Tar.WHead{+tt}:
      HGD(eof, U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32)), t, tt, n, s, path, f, x, v, z, a0, hw, {==})
    case Tar.WData{+name, +left, +tt, +next}:
      DTD(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(tt, n), (n - tt : U32), 0)), 0), eof, name, left, tt, next, t, s, n, path, f, x, v, z, a0, hw, {==}, {==})
    case Tar.WEnd{}:
      EGD(eof, t, s, n, path, f, x, v, z, a0, hw)

# the window's array, as toArr(t)
def WGT(+z: List<&2, U32>, -a0: Array<U32>, -s: Rr.Gs, +n: U32, +eof: Bool, +path: String, -a: Array<U32>, +t: Arr.D.BT, +e: {Arr.AR.toArr(t) == a : Array<U32>}, h: wg(z, a0, s, n, eof, path, a)) -> wg(z, a0, s, n, eof, path, Arr.AR.toArr(t)):
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e) : wg(z, a0, s, n, eof, path, _)
  h

def WIG(w: Tar.Want, -a: Array<U32>, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, hw: wg(z, a0, s, n, eof, path, a)) -> AD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), w, a, f, x, v), z, a0):
  match r:
    case (+t, +e):
      %e : AD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), w, _, f, x, v), z, a0)
      WWD(w, t, s, n, eof, path, f, x, v, z, a0, WGT(z, a0, s, n, eof, path, a, t, e, hw))

def WIND(src: Tar.Src, w: Tar.Want, a: Array<U32>, +f: Nat, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, hw: wi(src, a, z, a0)) -> AD(Tar.win_go(Tar.src_win(src), w, a, f, x, v), z, a0):
  match src:
    case Tar.CGz{s, +n, +eof, +path}:
      WIG(w, a, s, n, eof, path, f, x, v, z, a0, WB.MIR(a), hw)
    case Tar.CFile{n, base, size, path}:
      Empty.absurd(AD(Tar.win_go(Tar.src_win(Tar.CFile{n, base, size, path}), w, a, f, x, v), z, a0), hw)
    case Tar.CMem{n}:
      Empty.absurd(AD(Tar.win_go(Tar.src_win(Tar.CMem{n}), w, a, f, x, v), z, a0), hw)

# The source's requests
# ---------------------

def FILLD(+files: List<&2, Tar.Wf>, +f: Nat, -w: Tar.Want, +t: Arr.D.BT, +off: U32, +start: U32, +k: U32, -s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})>) -> xi(Tar.xt_turn_w(Tar.Go{Tar.QFill{path, off, Arr.AR.toArr(t), start, k}, Tar.SOFeed{w, s, start, k, path, f, x, v}}, files, wz(z)), z, a0):
  match h:
    case (+hp, dl):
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
                          %Equal.sym(String, path, "in", hp) : xi(Tar.xt_turn_w(Tar.Go{Tar.QFill{_, off, Arr.AR.toArr(t), start, k}, Tar.SOFeed{w, s, start, k, _, f, x, v}}, files, wz(z)), z, a0)
                          ({==}, ({==}, (L, (hL, (1n+m, (B, (A, +rest => Equal.trans(Dr.Ds, G1.dst(1n+m, d0(z, a0, G1.ap(L, rest)), z), Dr.dstep(Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, z, rest, B, A), Dr.DQ{Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, s), rest, B, A}, DS1(m, d0(z, a0, G1.ap(L, rest)), z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, rest, B, A, de(rest)), FILE(t, off, start, k, s, rest, B, A, z, a0)))))))))

def YLD(+files: List<&2, Tar.Wf>, +f: Nat, -w: Tar.Want, -s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GYield{s})>) -> xi(Tar.xt_turn_w(Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, path, f, x, v}}, files, wz(z)), z, a0):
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
def HFT(+z: List<&2, U32>, -a0: Array<U32>, -a: Array<U32>, +t: Arr.D.BT, +e: {Arr.AR.toArr(t) == a : Array<U32>}, +off: U32, +start: U32, +k: U32, -s: Rr.Gs, +path: String, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{a, off, start, k, s})>) -> Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{Arr.AR.toArr(t), off, start, k, s})>:
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e) : Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{_, off, start, k, s})>
  h

def RFIL(+f: Nat, w: Tar.Want, -a: Array<U32>, +off: U32, +start: U32, +k: U32, s: Rr.Gs, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, Rr.GFill{a, off, start, k, s})>) -> AD(Tar.rd_step(f, w, Rr.GFill{a, off, start, k, s}, path, x, v), z, a0):
  match r:
    case (+t, +e):
      %e : AD(Tar.rd_step(f, w, Rr.GFill{_, off, start, k, s}, path, x, v), z, a0)
      (Tar.rd_step(f, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, path, x, v), ({==}, fs => FILLD(fs, f, w, t, off, start, k, s, path, x, v, z, a0, HFT(z, a0, a, t, e, off, start, k, s, path, h))))

def RDD(+f: Nat, w: Tar.Want, q: Rr.Gq, +path: String, +x: Bool, +v: Bool, +z: List<&2, U32>, -a0: Array<U32>, h: Sigma<&1, &1, {path == "in" : String}, h => DL(z, a0, q)>) -> AD(Tar.rd_step(f, w, q, path, x, v), z, a0):
  match q:
    case Rr.GWin{a, n, eof, s}:
      (Tar.rd_step(f, w, Rr.GWin{a, n, eof, s}, path, x, v), ({==}, h))
    case Rr.GFill{a, +off, +start, +k, s}:
      RFIL(f, w, a, off, start, k, s, path, x, v, z, a0, WB.MIR(a), h)
    case Rr.GYield{s}:
      (Tar.rd_step(f, w, Rr.GYield{s}, path, x, v), ({==}, fs => YLD(fs, f, w, s, path, x, v, z, a0, h)))
    case Rr.GBad{st}:
      (Tar.rd_step(f, w, Rr.GBad{st}, path, x, v), ({==}, fs => ({==}, Unit{})))

# a request as its value, equation and fact
def GD(e: Tar.Go, +z: List<&2, U32>, -a0: Array<U32>) -> Type:
  Sigma<&1, &1, Tar.Go, y => Sigma<&1, &1, {e == y : Tar.Go}, h => gi(y, z, a0)>>

# the walk until its next request keeps the invariant
def PLD(+F: Nat, -act0: Tar.Act, +z: List<&2, U32>, -a0: Array<U32>, r: AD(act0, z, a0), +x: Bool, +v: Bool) -> GD(Tar.pl_go(F, act0, x, v), z, a0):
  match F:
    case 0n:
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GD(Tar.pl_go(0n, _, x, v), z, a0)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GD(Tar.pl_go(0n, _, x, v), z, a0)
                  (Tar.die("tar: step limit"), ({==}, fs => ({==}, Unit{})))
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GD(Tar.pl_go(0n, _, x, v), z, a0)
                  (Tar.die("tar: step limit"), ({==}, fs => ({==}, Unit{})))
    case 1n+(+p):
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GD(Tar.pl_go(1n+p, _, x, v), z, a0)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GD(Tar.pl_go(1n+p, _, x, v), z, a0)
                  PLD(p, Tar.win_go(Tar.src_win(src), w, a, p, x, v), z, a0, WIND(src, w, a, p, x, v, z, a0, hy), x, v)
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GD(Tar.pl_go(1n+p, _, x, v), z, a0)
                  PLD(p, Tar.rd_step(p, w, b, path, x, v), z, a0, RDD(p, w, b, path, x, v, z, a0, hy), x, v)
