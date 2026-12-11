# tar x reading its archive A as a file P of any world w (look(w, P) ==
# A, found(w, P) == True), as tar_cli runs it, takes the same steps as
# tar x reading A as "in" of [in: A] (run_extract_v): a bisimulation up to
# the path. bs1: the renaming and the templates' facts; bs2: the walk;
# bs3: the run.
#
# A template is a state (or request, act, ...) of the extract machine whose
# paths are placeholders; ren(T, P, e) sets every path to P, e telling
# whether P is the standard input. Every step of both runs is the renaming
# of one template step: the lemmas return the template (CA, CG, CX) with
# its two instances, (P, e) and ("in", False). The one place the path
# matters beyond its name: a gzip source on "/dev/stdin" fills its input
# through QFillIn / SOFeedIn / fed_in, the others through QFill / SOFeed;
# the template is the stdin form, renamed to the file form when e is
# False (its AData answer becomes AArr). The stdin form tells the source
# the count of bytes read, which is the count asked: the source never asks
# past its size (gs_fill clamps to size - off), and its size is A's
# (fsize(A) <= |A|). Templates of other states (create, list, the
# standard input's CIn window) never occur: they rename to SDie.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./mgw.bend as Mg

# Renaming
# --------

def rsrc(src: Tar.Src, +P: String) -> Tar.Src:
  match src:
    case Tar.CFile{n, b, s, p}:
      Tar.CFile{n, b, s, P}
    case Tar.CIn{n, b, eof, p}:
      Tar.CIn{n, b, eof, P}
    case Tar.CGz{s, n, eof, p}:
      Tar.CGz{s, n, eof, P}

def fdi(e: Bool, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +P: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool) -> Tar.St:
  match e:
    case True{}:
      Tar.SOFeedIn{w, s, off, start, k, P, f, o, x, v}
    case False{}:
      Tar.SOFeed{w, s, start, k, P, f, o, x, v}

def rs(st: Tar.St, +P: String, +e: Bool) -> Tar.St:
  match st:
    case Tar.SXSize{gz, x, v, p}:
      Tar.SXSize{gz, x, v, P}
    case Tar.SXFirst{gz, x, v, p, size, k}:
      Tar.SXFirst{gz, x, v, P, size, k}
    case Tar.SOIn{inner, src, f, o}:
      Tar.SOIn{inner, rsrc(src, P), f, o}
    case Tar.SOArr{w, src, f, o, x, v}:
      Tar.SOArr{w, rsrc(src, P), f, o, x, v}
    case Tar.SOFeed{w, s, start, k, p, f, o, x, v}:
      Tar.SOFeed{w, s, start, k, P, f, o, x, v}
    case Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}:
      fdi(e, w, s, off, start, k, P, f, o, x, v)
    case Tar.SOYield{w, s, p, f, o, x, v}:
      Tar.SOYield{w, s, P, f, o, x, v}
    case Tar.SOWin{w, a, src, o, x, v}:
      Tar.SOWin{w, a, rsrc(src, P), o, x, v}
    case Tar.SORd{w, q, p, o, x, v}:
      Tar.SORd{w, q, P, o, x, v}
    case Tar.SEnd{}:
      Tar.SEnd{}
    case _:
      Tar.SDie{}

def fii(e: Bool, +P: String, +off: U64.U64, a: Array<U32>, +start: U32, +k: U32) -> Tar.Req:
  match e:
    case True{}:
      Tar.QFillIn{P, off, a, start, k}
    case False{}:
      Tar.QFill{P, off, a, start, k}

def rq(q: Tar.Req, +P: String, +e: Bool) -> Tar.Req:
  match q:
    case Tar.QSize{n}:
      Tar.QSize{P}
    case Tar.QFill{n, off, a, start, k}:
      Tar.QFill{P, off, a, start, k}
    case Tar.QFillIn{n, off, a, start, k}:
      fii(e, P, off, a, start, k)
    case r:
      r

def rg(g: Tar.Go, +P: String, +e: Bool) -> Tar.Go:
  match g:
    case Tar.Go{q, st}:
      Tar.Go{rq(q, P, e), rs(st, P, e)}

def ract(act: Tar.Act, +P: String, +e: Bool) -> Tar.Act:
  match act:
    case Tar.AcGo{g}:
      Tar.AcGo{rg(g, P, e)}
    case Tar.AcWin{w, a, src}:
      Tar.AcWin{w, a, rsrc(src, P)}
    case Tar.AcRd{w, q, p}:
      Tar.AcRd{w, q, P}

def adr(e: Bool, r: Array<U32> & U32) -> Tar.Ans:
  match e:
    case True{}:
      Tar.AData{r}
    case False{}:
      match r:
        case (a, g):
          Tar.AArr{a}

def rans(ans: Tar.Ans, +e: Bool) -> Tar.Ans:
  match ans:
    case Tar.AData{r}:
      adr(e, r)
    case x:
      x

def rxr(r: Tar.Xr, +e: Bool) -> Tar.Xr:
  match r:
    case Tar.Xr{ans, files, stop}:
      Tar.Xr{rans(ans, e), files, stop}

def inst(t: Tar.Xt, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>) -> Tar.Xt:
  match t:
    case Tar.Xt{st, r, w}:
      Tar.Xt{rs(st, P, e), rxr(r, e), wP}

# the world of run_extract_v
def wz(+A: List<&2, U32>) -> List<&2, Tar.Wf>:
  [Tar.Wf{"in", A}]

# Templates' facts (the gzip source's size is A's, fsize(A))
# ----------------

def gsok(s: Rr.Gs, +A: List<&2, U32>) -> Type:
  match s:
    case Rr.Gs{r, g}:
      {Rr.gi_size(g) == Tar.fsize(A) : U64.U64}

def gqok(q: Rr.Gq, +A: List<&2, U32>) -> Type:
  match q:
    case Rr.GWin{a, n, eof, s}:
      gsok(s, A)
    case Rr.GFill{a, off, start, k, s}:
      Sigma<&1, &1, gsok(s, A), h => Sigma<&1, &1, U32, room => {k == U64.clamp(U64.sub_sat(Tar.fsize(A), off), room) : U32}>>
    case Rr.GYield{s}:
      gsok(s, A)
    case Rr.GBad{st}:
      Unit

def srcok(src: Tar.Src, +A: List<&2, U32>) -> Type:
  match src:
    case Tar.CFile{n, b, s, p}:
      Unit
    case Tar.CIn{n, b, eof, p}:
      Empty
    case Tar.CGz{s, n, eof, p}:
      gsok(s, A)

def sok(st: Tar.St, +A: List<&2, U32>) -> Type:
  match st:
    case Tar.SXFirst{gz, x, v, p, size, k}:
      {size == Tar.fsize(A) : U64.U64}
    case Tar.SOIn{inner, src, f, o}:
      srcok(src, A)
    case Tar.SOArr{w, src, f, o, x, v}:
      srcok(src, A)
    case Tar.SOFeed{w, s, start, k, p, f, o, x, v}:
      gsok(s, A)
    case Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}:
      Empty
    case Tar.SOYield{w, s, p, f, o, x, v}:
      gsok(s, A)
    case Tar.SOWin{w, a, src, o, x, v}:
      srcok(src, A)
    case Tar.SORd{w, q, p, o, x, v}:
      gqok(q, A)
    case _:
      Unit

# a stdin fill's state, told g bytes: g is the count it asked
def fin(st: Tar.St, +g: U32, +A: List<&2, U32>) -> Type:
  match st:
    case Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}:
      Sigma<&1, &1, {g == k : U32}, h => gsok(s, A)>
    case _:
      Empty

def sa(st: Tar.St, ans: Tar.Ans, +A: List<&2, U32>) -> Type:
  match ans:
    case Tar.AData{r}:
      match r:
        case (a, g):
          fin(st, g, A)
    case Tar.ASize{n}:
      Sigma<&1, &1, {n == Tar.fsize(A) : U64.U64}, h => sok(st, A)>
    case _:
      sok(st, A)

def xok(t: Tar.Xt, +A: List<&2, U32>) -> Type:
  match t:
    case Tar.Xt{st, r, w}:
      match r:
        case Tar.Xr{ans, files, stop}:
          match stop:
            case True{}:
              Unit
            case False{}:
              sa(st, ans, A)

# the bytes a fill of k from off is answered with
def fb(+A: List<&2, U32>, +off: U64.U64, +k: U32) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, A, U64.to_nat(off)), U32.to_nat(k))

def gook(g: Tar.Go, +A: List<&2, U32>) -> Type:
  match g:
    case Tar.Go{q, st}:
      match q:
        case Tar.QFillIn{n, off, a, start, k}:
          fin(st, Tar.llen(fb(A, off, k), 0), A)
        case _:
          sok(st, A)

def actok(act: Tar.Act, +A: List<&2, U32>) -> Type:
  match act:
    case Tar.AcGo{g}:
      gook(g, A)
    case Tar.AcWin{w, a, src}:
      srcok(src, A)
    case Tar.AcRd{w, q, p}:
      gqok(q, A)

# a template and its two instances
def CA(-x1: Tar.Act, -x2: Tar.Act, +P: String, +e: Bool, +A: List<&2, U32>) -> Type:
  Sigma<&1, &1, Tar.Act, Z => Sigma<&1, &1, {x1 == ract(Z, P, e) : Tar.Act}, h1 => Sigma<&1, &1, {x2 == ract(Z, "in", False{}) : Tar.Act}, h2 => actok(Z, A)>>>

def CG(-x1: Tar.Go, -x2: Tar.Go, +P: String, +e: Bool, +A: List<&2, U32>) -> Type:
  Sigma<&1, &1, Tar.Go, Z => Sigma<&1, &1, {x1 == rg(Z, P, e) : Tar.Go}, h1 => Sigma<&1, &1, {x2 == rg(Z, "in", False{}) : Tar.Go}, h2 => gook(Z, A)>>>

def CX(-x1: Tar.Xt, -x2: Tar.Xt, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>) -> Type:
  Sigma<&1, &1, Tar.Xt, Z => Sigma<&1, &1, {x1 == inst(Z, P, e, wP) : Tar.Xt}, h1 => Sigma<&1, &1, {x2 == inst(Z, "in", False{}, wz(A)) : Tar.Xt}, h2 => xok(Z, A)>>>

# The gzip source keeps its size; its fills stay in it
# ---------------------------------------------------
# (each as its value, equation and fact: the source is used once)

def GQP(-x: Rr.Gq, +A: List<&2, U32>) -> Type:
  Sigma<&1, &1, Rr.Gq, q => Sigma<&1, &1, {x == q : Rr.Gq}, h => gqok(q, A)>>

def GFL(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi, +A: List<&2, U32>, +hg: {Rr.gi_size(g) == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_fill(t, g), A):
  match t:
    case (a, t2):
      match t2:
        case (+n, t3):
          match t3:
            case (p, r):
              (Rr.GFill{a, U64.add_u32(Rr.gi_inb(g), n), n, U64.clamp(U64.sub_sat(Rr.gi_size(g), U64.add_u32(Rr.gi_inb(g), n)), (Rr.gi_cin(g) - 16 - n : U32)), Rr.Gs{r, g}}, ({==}, (hg, ((Rr.gi_cin(g) - 16 - n : U32), Equal.cong(U64.U64, U32, S => U64.clamp(U64.sub_sat(S, U64.add_u32(Rr.gi_inb(g), n)), (Rr.gi_cin(g) - 16 - n : U32)), Rr.gi_size(g), Tar.fsize(A), hg)))))

def GFD(c: Rr.Rd & U32, +g: Rr.Gi, +A: List<&2, U32>, +hg: {Rr.gi_size(g) == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_feed(c, g), A):
  match c:
    case (r, +s):
      match g:
        case Rr.Gi{+inb, +size, +cin}:
          GFL(Rr.take_in(r), Rr.gi_moved(Rr.Gi{inb, size, cin}, s), A, hg)

def GWN(t: Array<U32> & U32 & Rr.Rd, eof: Bool, +g: Rr.Gi, +A: List<&2, U32>, +hg: {Rr.gi_size(g) == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_win(t, eof, g), A):
  match t:
    case (a, t2):
      match t2:
        case (pos, r):
          (Rr.GWin{a, pos, eof, Rr.Gs{r, g}}, ({==}, hg))

def GA(r: Rr.Rd, +g: Rr.Gi, +A: List<&2, U32>, +hg: {Rr.gi_size(g) == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_after(r, g), A):
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RFull{}:
          GWN(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}), False{}, g, A, hg)
        case Rr.RDone{}:
          GWN(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}), True{}, g, A, hg)
        case Rr.RGo{}:
          (Rr.GYield{Rr.Gs{Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, g}}, ({==}, hg))
        case Rr.RIn{}:
          GFD(Rr.compact_in(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}), g, A, hg)
        case Rr.RBadCrc{}:
          (Rr.GBad{Rr.RBadCrc{}}, ({==}, Unit{}))
        case Rr.RBadSize{}:
          (Rr.GBad{Rr.RBadSize{}}, ({==}, Unit{}))
        case Rr.RBadData{}:
          (Rr.GBad{Rr.RBadData{}}, ({==}, Unit{}))

def GSTl(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32, +lim: U32, +A: List<&2, U32>, +hs: {size == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_start_l(a, k, size, cin, lim), A):
  GA(Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), size), 18n), lim), Rr.Gi{U64.zero(), size, cin}, A, hs)

def GST(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32, +A: List<&2, U32>, +hs: {size == Tar.fsize(A) : U64.U64}) -> GQP(Rr.gs_start(a, k, size, cin), A):
  GSTl(a, k, size, cin, Rr.out_lim(), A, hs)

def GNXl(a: Array<U32>, s: Rr.Gs, +d: U32, +lim: U32, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_next_l(a, s, d, lim), A):
  match s:
    case Rr.Gs{r, +g}:
      GA(Rr.more(Rr.slide(Rr.put(a, r), d), lim), g, A, h)

def GNX(a: Array<U32>, s: Rr.Gs, +d: U32, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_next(a, s, d), A):
  GNXl(a, s, d, Rr.out_lim(), A, h)

def GFEl(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs, +lim: U32, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_fed_l(a, start, k, s, lim), A):
  match s:
    case Rr.Gs{r, +g}:
      GA(Rr.more(Rr.fed(a, (start + k : U32), U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(g), start), k), Rr.gi_size(g)), r), lim), g, A, h)

def GFE(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_fed(a, start, k, s), A):
  GFEl(a, start, k, s, Rr.out_lim(), A, h)

def GGOl(s: Rr.Gs, +lim: U32, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_go_l(s, lim), A):
  match s:
    case Rr.Gs{r, +g}:
      GA(Rr.more(r, lim), g, A, h)

def GGO(s: Rr.Gs, +A: List<&2, U32>, h: gsok(s, A)) -> GQP(Rr.gs_go(s), A):
  GGOl(s, Rr.out_lim(), A, h)

# Numbers: a fill the source asks is answered whole
# -------

# 1 + c, saturating, is at most 1 + c
def INCb(+c: U64.U64, b: Bool, +eb: {U64.carry(c, U64.from_u32(1)) == b : Bool}) -> {Nat.is_lt(U64.to_nat(Bool.pick(U64.U64, b, c, U64.add(c, U64.from_u32(1)))), 2n+U64.to_nat(c)) == True{} : Bool}:
  match b:
    case True{}:
      Nt.le.addl(1n, U64.to_nat(c))
    case False{}:
      %Equal.sym(Nat, U64.to_nat(U64.add(c, U64.from_u32(1))), Nat.add(U64.to_nat(c), 1n), UP.ADDNC(c, U64.from_u32(1), eb)) : {Nat.is_lt(_, 2n+U64.to_nat(c)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(U64.to_nat(c), 1n), Nat.add(1n, U64.to_nat(c)), Nt.add.comm(U64.to_nat(c), 1n)) : {Nat.is_lt(_, 2n+U64.to_nat(c)) == True{} : Bool}
      Nt.lt.self(U64.to_nat(c))

def INC(+c: U64.U64) -> {Nat.is_lt(U64.to_nat(Tar.inc_sat(c)), 2n+U64.to_nat(c)) == True{} : Bool}:
  INCb(c, U64.carry(c, U64.from_u32(1)), {==})

# a saturating count is at most the length
def L64(xs: List<&2, U32>, +acc: U64.U64) -> {Nat.is_lt(U64.to_nat(Tar.len64(xs, acc)), 1n+Nat.add(U64.to_nat(acc), Pk.lenn(xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      Nt.le.addr(U64.to_nat(acc), 0n)
    case Con{h, +t}:
      +I = Tar.inc_sat(acc)
      +n = U64.to_nat(acc)
      +m = Pk.lenn(t)
      +h2 = Nt.add.le.l(U64.to_nat(I), 1n+n, m, INC(acc))
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), Arr.C4.Nat.add_succ(n, m)) : {Nat.is_lt(U64.to_nat(Tar.len64(t, I)), 1n+_) == True{} : Bool}
      Nt.le.trans(U64.to_nat(Tar.len64(t, I)), Nat.add(U64.to_nat(I), m), 1n+Nat.add(n, m), L64(t, I), h2)

def FSLE(+A: List<&2, U32>) -> {Nat.is_lt(U64.to_nat(Tar.fsize(A)), 1n+Pk.lenn(A)) == True{} : Bool}:
  L64(A, U64.zero())

def MINL(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+ap, 0n:
      {==}
    case 1n+ap, 1n+bp:
      MINL(ap, bp)

def SUBM(a: Nat, b: Nat, o: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, o), 1n+Nat.sub(b, o)) == True{} : Bool}:
  match a, b, o:
    case 0n, b, o:
      {==}
    case 1n+ap, 0n, o:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+ap, o), 1n+Nat.sub(0n, o)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(ap, 0n), True{}, Equal.sym(Bool, Nat.is_lt(ap, 0n), False{}, Nt.lt0(ap)), h))
    case 1n+ap, 1n+bp, 0n:
      h
    case 1n+ap, 1n+bp, 1n+op:
      SUBM(ap, bp, op, h)

def TK(X: List<&2, U32>, k: Nat, h: {Nat.is_lt(k, 1n+Pk.lenn(X)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, X, k)) == k : Nat}:
  match X, k:
    case Nil{}, 0n:
      {==}
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Nt.lt0(q)), h))
    case Con{x, tl}, 0n:
      {==}
    case Con{x, tl}, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(List.take(&2, U32, tl, q)), q, TK(tl, q, h))

def TDK(X: List<&2, U32>, o: Nat, k: Nat, h: {Nat.is_lt(k, 1n+Nat.sub(Pk.lenn(X), o)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, List.drop(&2, U32, X, o), k)) == k : Nat}:
  match X, o:
    case Nil{}, o:
      TK([], k, h)
    case Con{x, tl}, 0n:
      TK(Con{x, tl}, k, h)
    case Con{x, tl}, 1n+p:
      TDK(tl, p, k, h)

# llen counts from a without wrapping (U: 2^32, abstract in the proof)
def LLV(xs: List<&2, U32>, +a: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(a), Pk.lenn(xs)), U) == True{} : Bool}) -> {U32.to_nat(Tar.llen(xs, a)) == Nat.add(U32.to_nat(a), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), Arr.C4.Nat.add_zero(U32.to_nat(a)))
    case Con{h, +t}:
      +n = U32.to_nat(a)
      +m = Pk.lenn(t)
      +es = Arr.C4.Nat.add_succ(n, m)
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(n, m), U), Nat.is_lt(Nat.add(n, 1n+m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)), hb)
      +h0 = Nt.lt.sub2(n, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es, Nt.le.addr(n, m))
      +hU = Equal.trans(Bool, Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+n, z), Arr.C4.Nat.up(32n, 1n), U, eU), Nt.lt.st(n, Nat.add(n, 1n+m), U, h0, hb))
      +e1 = Nt.succ.gen(a, n, {==}, hU)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((a + 1 : U32)), m), U), Nat.is_lt(1n+Nat.add(n, m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), U), U32.to_nat((a + 1 : U32)), 1n+n, e1), hb2)
      Equal.trans(Nat, U32.to_nat(Tar.llen(t, (a + 1 : U32))), Nat.add(U32.to_nat((a + 1 : U32)), m), Nat.add(n, 1n+m), LLV(t, (a + 1 : U32), U, eU, hb3),
        Equal.trans(Nat, Nat.add(U32.to_nat((a + 1 : U32)), m), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.cong(Nat, Nat, z => Nat.add(z, m), U32.to_nat((a + 1 : U32)), 1n+n, e1), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)))

# a fill of k from off, k clamped to fsize(A) - off: k bytes come back
def LLK(+A: List<&2, U32>, +off: U64.U64, +k: U32, +room: U32, +hk: {k == U64.clamp(U64.sub_sat(Tar.fsize(A), off), room) : U32}) -> {Tar.llen(fb(A, off, k), 0) == k : U32}:
  +S = Tar.fsize(A)
  +o = U64.to_nat(off)
  +K = U32.to_nat(k)
  +eK = Equal.trans(Nat, K, U32.to_nat(U64.clamp(U64.sub_sat(S, off), room)), Nat.min(U64.to_nat(U64.sub_sat(S, off)), U32.to_nat(room)), Equal.cong(U32, Nat, y => U32.to_nat(y), k, U64.clamp(U64.sub_sat(S, off), room), hk), Mg.CLAMP(U64.sub_sat(S, off), room))
  +h1 = Nt.le.rw(K, Nat.min(U64.to_nat(U64.sub_sat(S, off)), U32.to_nat(room)), U64.to_nat(U64.sub_sat(S, off)), eK, MINL(U64.to_nat(U64.sub_sat(S, off)), U32.to_nat(room)))
  +h2 = Nt.le.rwb(K, U64.to_nat(U64.sub_sat(S, off)), Nat.sub(U64.to_nat(S), o), UP.SUBSAT(S, off), h1)
  +h3 = Nt.le.trans(K, Nat.sub(U64.to_nat(S), o), Nat.sub(Pk.lenn(A), o), h2, SUBM(U64.to_nat(S), Pk.lenn(A), o, FSLE(A)))
  +eL = TDK(A, o, K, h3)
  +hb = Nt.lt.rw(Nat.add(U32.to_nat(0), Pk.lenn(fb(A, off, k))), K, Arr.C4.Nat.up(32n, 1n), eL, Nt.u.val(k))
  Nt.uinj(Tar.llen(fb(A, off, k), 0), k, Equal.trans(Nat, U32.to_nat(Tar.llen(fb(A, off, k), 0)), Nat.add(U32.to_nat(0), Pk.lenn(fb(A, off, k))), K, LLV(fb(A, off, k), 0, Arr.C4.Nat.up(32n, 1n), {==}, hb), eL))

# a fill the source asks (gqok's GFill) is answered with the count it asked
def FILLK(+A: List<&2, U32>, +off: U64.U64, +k: U32, -s: Rr.Gs, h: Sigma<&1, &1, gsok(s, A), hs => Sigma<&1, &1, U32, room => {k == U64.clamp(U64.sub_sat(Tar.fsize(A), off), room) : U32}>>) -> Sigma<&1, &1, {Tar.llen(fb(A, off, k), 0) == k : U32}, e => gsok(s, A)>:
  match h:
    case (hs, r):
      match r:
        case (+room, hk):
          (LLK(A, off, k, room, hk), hs)
