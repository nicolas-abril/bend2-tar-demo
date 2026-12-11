# The run (step, a request answered, xt_run) is the renaming of a template
# run, and so is tar x's run from its start: the files the run of P on a
# world with A as P writes are those of the run of "in" on [in: A]. See bs1.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ./gl.bend as GL
import ./bs1.bend as B1
import ./bs2.bend as B2

def NLR(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      NLR(p)

def ULR(+k: U32) -> {U32.is_lt(k, k) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(k, k), Nat.is_lt(U32.to_nat(k), U32.to_nat(k)), False{}, Arr.AR.u32.lt(k, k), NLR(U32.to_nat(k)))

# the walk on from a gzip source's request
def PLQ(+A: List<&2, U32>, +f: Nat, +o: U64.U64, w: Tar.Want, -q0: Rr.Gq, pk: B1.GQP(q0, A), +x: Bool, +v: Bool, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool})
    -> B1.CG(Tar.pl_go(f, o, Tar.AcRd{w, q0, P}, x, v), Tar.pl_go(f, o, Tar.AcRd{w, q0, "in"}, x, v), P, e, A):
  match pk:
    case (q, r):
      match r:
        case (+eq, ok):
          B2.PLN(f, o, Tar.AcRd{w, q0, P}, Tar.AcRd{w, q0, "in"}, Tar.AcRd{w, q, ""}, x, v, P, e, A,
            Equal.cong(Rr.Gq, Tar.Act, y => Tar.AcRd{w, y, P}, q0, q, eq), Equal.cong(Rr.Gq, Tar.Act, y => Tar.AcRd{w, y, "in"}, q0, q, eq),
            B2.PLG(f, o, Tar.AcRd{w, q, ""}, x, v, P, e, he, A, ok))

# the size told: the first window asked
def XSZ(gz: Bool, +x: Bool, +v: Bool, +n: U64.U64, +P: String, +e: Bool, +A: List<&2, U32>, h: Sigma<&1, &1, {n == Tar.fsize(A) : U64.U64}, k => Unit>)
    -> B1.CG(Tar.x_size(gz, x, v, P, n), Tar.x_size(gz, x, v, "in", n), P, e, A):
  match h:
    case (+hn, u):
      (Tar.x_size(gz, x, v, "", n), ({==}, ({==}, hn)))

# the first window: the gzip source started, or the plain walk
def XG(zz: Bool, a: Array<U32>, +x: Bool, +v: Bool, +size: U64.U64, +k: U32, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, +hs: {size == Tar.fsize(A) : U64.U64})
    -> B1.CG(Tar.x_gz(zz, a, x, v, P, size, k), Tar.x_gz(zz, a, x, v, "in", size, k), P, e, A):
  match zz:
    case True{}:
      PLQ(A, Tar.xinner(size), size, Tar.WHead{0}, Rr.gs_start(a, k, size, 1048576), B1.GST(a, k, size, 1048576, A, hs), x, v, P, e, he)
    case False{}:
      B2.PLG(Tar.xinner(size), size, Tar.AcWin{Tar.WHead{0}, a, Tar.CFile{k, U64.zero(), size, ""}}, x, v, P, e, he, A, Unit{})

def XF(r: Array<U32> & Bool, gz: Bool, +x: Bool, +v: Bool, +size: U64.U64, +k: U32, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, +hs: {size == Tar.fsize(A) : U64.U64})
    -> B1.CG(Tar.x_first(r, gz, x, v, P, size, k), Tar.x_first(r, gz, x, v, "in", size, k), P, e, A):
  match r:
    case (a, magic):
      XG((gz || magic), a, x, v, size, k, P, e, he, A, hs)

# a stdin fill answered (as the count asked) and the file fill: the same
def FDI(e: Bool, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, a: Array<U32>, +g: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, h: Sigma<&1, &1, {g == k : U32}, hh => B1.gsok(s, A)>)
    -> B1.CG(Tar.step(B1.fdi(e, w, s, off, start, k, P, f, o, x, v), B1.adr(e, (a, g))), Tar.pl_go(f, o, Tar.AcRd{w, Rr.gs_fed(a, start, k, s), "in"}, x, v), P, e, A):
  match e:
    case True{}:
      match h:
        case (+hk, hs):
          %Equal.sym(U32, g, k, hk) : B1.CG(Tar.pl_go(f, o, Tar.AcRd{w, Rr.gs_fed(a, start, _, Tar.gs_sized(U32.is_lt(_, k), s, U64.add_u32(off, _))), P}, x, v), Tar.pl_go(f, o, Tar.AcRd{w, Rr.gs_fed(a, start, k, s), "in"}, x, v), P, True{}, A)
          %Equal.sym(Bool, U32.is_lt(k, k), False{}, ULR(k)) : B1.CG(Tar.pl_go(f, o, Tar.AcRd{w, Rr.gs_fed(a, start, k, Tar.gs_sized(_, s, U64.add_u32(off, k))), P}, x, v), Tar.pl_go(f, o, Tar.AcRd{w, Rr.gs_fed(a, start, k, s), "in"}, x, v), P, True{}, A)
          PLQ(A, f, o, w, Rr.gs_fed(a, start, k, s), B1.GFE(a, start, k, s, A, hs), x, v, P, True{}, he)
    case False{}:
      match h:
        case (hk, hs):
          PLQ(A, f, o, w, Rr.gs_fed(a, start, k, s), B1.GFE(a, start, k, s, A, hs), x, v, P, False{}, he)

# A step
# ------
def STEP(st: Tar.St, ans: Tar.Ans, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, h: B1.sa(st, ans, A))
    -> B1.CG(Tar.step(B1.rs(st, P, e), B1.rans(ans, e)), Tar.step(B1.rs(st, "in", False{}), B1.rans(ans, False{})), P, e, A):
  match st:
    case Tar.SArgs{}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SEnv{}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SThreads{y0, y1, y2, y3, y4}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SMan{y0, y1, y2, y3}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SManSay{y0, y1, y2}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SCreated{y0, y1}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SHead{y0, y1}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SFillW{y0, y1, y2, y3, y4, y5, y6, y7, y8}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SPlainW{y0, y1, y2}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SParts{y0, y1, y2}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SXIn{y0, y1, y2}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SWalk{y0, y1, y2, y3, y4, y5, y6}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SXSay{y0, y1, y2, y3, y4, y5, y6, y7}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SXPut{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SLSize{y0}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SLFirst{y0, y1, y2}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SLNext{y0, y1, y2, y3}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SLHdr{y0, y1, y2, y3, y4}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SXSize{gz, +x, +v, p}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ASize{+n}:
          XSZ(gz, x, v, n, P, e, A, h)
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SXSize{gz, x, v, p}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SXSize{gz, x, v, p}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SXFirst{gz, +x, +v, p, +size, +k}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SXFirst{gz, x, v, p, size, k}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SXFirst{gz, x, v, p, size, k}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          XF(Gzip.is_gzip(a), gz, x, v, size, k, P, e, he, A, h)
    case Tar.SOIn{inner, src, +f, +o}:
      match ans:
        case Tar.AGo{}:
          B2.SOG(inner, src, f, o, P, e, he, A, h)
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOIn{inner, src, f, o}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SOIn{inner, src, f, o}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SOArr{w, src, +f, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOArr{w, src, f, o, x, v}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SOArr{w, src, f, o, x, v}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          B2.PLG(f, o, Tar.AcWin{w, a, src}, x, v, P, e, he, A, h)
    case Tar.SOIn2{y0, y1, y2, y3, y4, y5, y6, y7, y8}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SOFeed{w, s, +start, +k, p, +f, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeed{w, s, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SOFeed{w, s, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          PLQ(A, f, o, w, Rr.gs_fed(a, start, k, s), B1.GFE(a, start, k, s, A, h), x, v, P, e, he)
    case Tar.SOFeedIn{w, s, +off, +start, +k, p, +f, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.AGo{}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AGo{}, False{})), P, e, A), h)
        case Tar.AArgs{y}:
          Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.AArgs{y}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AArgs{y}, False{})), P, e, A), h)
        case Tar.AEnv{y}:
          Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.AEnv{y}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AEnv{y}, False{})), P, e, A), h)
        case Tar.ANum{+n}:
          Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.ANum{n}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.ANum{n}, False{})), P, e, A), h)
        case Tar.ASize{+n}:
          match h:
            case (h1, h2):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.ASize{n}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.ASize{n}, False{})), P, e, A), h2)
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              FDI(e, w, s, off, start, k, ra, rg, f, o, x, v, P, he, A, h)
        case Tar.AArr{a}:
          Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, P, e), B1.rans(Tar.AArr{a}, e)), Tar.step(B1.rs(Tar.SOFeedIn{w, s, off, start, k, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AArr{a}, False{})), P, e, A), h)
    case Tar.SOYield{w, s, p, +f, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          PLQ(A, f, o, w, Rr.gs_go(s), B1.GGO(s, A, h), x, v, P, e, he)
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOYield{w, s, p, f, o, x, v}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SOYield{w, s, p, f, o, x, v}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SOWin{w, a, src, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          B2.PLG(Tar.xinner(o), o, Tar.AcWin{w, a, src}, x, v, P, e, he, A, h)
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SOWin{w, a, src, o, x, v}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SOWin{w, a, src, o, x, v}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SORd{w, q, p, +o, +x, +v}:
      match ans:
        case Tar.AGo{}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AArgs{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AEnv{y}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.ANum{+n}:
          B2.PLG(Tar.xinner(o), o, Tar.AcRd{w, q, ""}, x, v, P, e, he, A, h)
        case Tar.ASize{+n}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
        case Tar.AData{r}:
          match r:
            case (ra, +rg):
              Empty.absurd(B1.CG(Tar.step(B1.rs(Tar.SORd{w, q, p, o, x, v}, P, e), B1.rans(Tar.AData{(ra, rg)}, e)), Tar.step(B1.rs(Tar.SORd{w, q, p, o, x, v}, "in", False{}), B1.rans(Tar.AData{(ra, rg)}, False{})), P, e, A), h)
        case Tar.AArr{a}:
          (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))
    case Tar.SEnd{}:
      (Tar.finish(), ({==}, ({==}, Unit{})))
    case Tar.SDie{}:
      (Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, ({==}, Unit{})))

# A request answered from the world (wP has A as P; wz(A) has it as "in")
# ----------------------------------------------------------------------

def TSZ(st: Tar.St, +files: List<&2, Tar.Wf>, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.sok(st, A))
    -> B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.xr_size(Tar.found(wP, P), Tar.fsize(Tar.look(wP, P)), files), wP}, Tar.Xt{B1.rs(st, "in", False{}), Tar.xr_size(Tar.found(B1.wz(A), "in"), Tar.fsize(Tar.look(B1.wz(A), "in")), files), B1.wz(A)}, P, e, wP, A):
  %Equal.sym(Bool, Tar.found(wP, P), True{}, hf) : B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.xr_size(_, Tar.fsize(Tar.look(wP, P)), files), wP}, Tar.Xt{B1.rs(st, "in", False{}), Tar.xr_size(Tar.found(B1.wz(A), "in"), Tar.fsize(Tar.look(B1.wz(A), "in")), files), B1.wz(A)}, P, e, wP, A)
  %Equal.sym(List<&2, U32>, Tar.look(wP, P), A, hl) : B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.xr_size(True{}, Tar.fsize(_), files), wP}, Tar.Xt{B1.rs(st, "in", False{}), Tar.xr_size(Tar.found(B1.wz(A), "in"), Tar.fsize(Tar.look(B1.wz(A), "in")), files), B1.wz(A)}, P, e, wP, A)
  (Tar.Xt{st, Tar.Xr{Tar.ASize{Tar.fsize(A)}, files, False{}}, []}, ({==}, ({==}, ({==}, h))))

def TFL(st: Tar.St, +off: U64.U64, a: Array<U32>, +start: U32, +k: U32, +files: List<&2, Tar.Wf>, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.sok(st, A))
    -> B1.CX(Tar.xt_turn_w(Tar.Go{Tar.QFill{P, off, a, start, k}, B1.rs(st, P, e)}, files, wP), Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, a, start, k}, B1.rs(st, "in", False{})}, files, B1.wz(A)), P, e, wP, A):
  %Equal.sym(List<&2, U32>, Tar.look(wP, P), A, hl) : B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.Xr{Tar.AArr{Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, _, U64.to_nat(off)), U32.to_nat(k)), a, start)}, files, False{}}, wP}, Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, a, start, k}, B1.rs(st, "in", False{})}, files, B1.wz(A)), P, e, wP, A)
  (Tar.Xt{st, Tar.Xr{Tar.AArr{Tar.wb_go(B1.fb(A, off, k), a, start)}, files, False{}}, []}, ({==}, ({==}, h)))

def TFI(e: Bool, st: Tar.St, +off: U64.U64, a: Array<U32>, +start: U32, +k: U32, +files: List<&2, Tar.Wf>, +P: String, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.fin(st, Tar.llen(B1.fb(A, off, k), 0), A))
    -> B1.CX(Tar.xt_turn_w(Tar.Go{B1.fii(e, P, off, a, start, k), B1.rs(st, P, e)}, files, wP), Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, a, start, k}, B1.rs(st, "in", False{})}, files, B1.wz(A)), P, e, wP, A):
  match e:
    case True{}:
      %Equal.sym(List<&2, U32>, Tar.look(wP, P), A, hl) : B1.CX(Tar.Xt{B1.rs(st, P, True{}), Tar.xr_in(List.take(&2, U32, List.drop(&2, U32, _, U64.to_nat(off)), U32.to_nat(k)), a, start, files), wP}, Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, a, start, k}, B1.rs(st, "in", False{})}, files, B1.wz(A)), P, True{}, wP, A)
      (Tar.Xt{st, Tar.Xr{Tar.AData{(Tar.wb_go(B1.fb(A, off, k), a, start), Tar.llen(B1.fb(A, off, k), 0))}, files, False{}}, []}, ({==}, ({==}, h)))
    case False{}:
      %Equal.sym(List<&2, U32>, Tar.look(wP, P), A, hl) : B1.CX(Tar.Xt{B1.rs(st, P, False{}), Tar.Xr{Tar.AArr{Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, _, U64.to_nat(off)), U32.to_nat(k)), a, start)}, files, False{}}, wP}, Tar.xt_turn_w(Tar.Go{Tar.QFill{"in", off, a, start, k}, B1.rs(st, "in", False{})}, files, B1.wz(A)), P, False{}, wP, A)
      (Tar.Xt{st, Tar.Xr{Tar.AData{(Tar.wb_go(B1.fb(A, off, k), a, start), Tar.llen(B1.fb(A, off, k), 0))}, files, False{}}, []}, ({==}, ({==}, h)))

def XPUT(+name: String, r: Tar.Rb, +files: List<&2, Tar.Wf>, st: Tar.St, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, h: B1.sok(st, A))
    -> B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.xr_put(name, r, files), wP}, Tar.Xt{B1.rs(st, "in", False{}), Tar.xr_put(name, r, files), B1.wz(A)}, P, e, wP, A):
  match r:
    case Tar.Rb{a, o}:
      (Tar.Xt{st, Tar.xr_put(name, Tar.Rb{a, o}, files), []}, ({==}, ({==}, h)))

def XAPP(+name: String, r: Tar.Rb, +files: List<&2, Tar.Wf>, st: Tar.St, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, h: B1.sok(st, A))
    -> B1.CX(Tar.Xt{B1.rs(st, P, e), Tar.xr_append(name, r, files), wP}, Tar.Xt{B1.rs(st, "in", False{}), Tar.xr_append(name, r, files), B1.wz(A)}, P, e, wP, A):
  match r:
    case Tar.Rb{a, o}:
      (Tar.Xt{st, Tar.xr_append(name, Tar.Rb{a, o}, files), []}, ({==}, ({==}, h)))

def TURN(G: Tar.Go, +files: List<&2, Tar.Wf>, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.gook(G, A))
    -> B1.CX(Tar.xt_turn_w(B1.rg(G, P, e), files, wP), Tar.xt_turn_w(B1.rg(G, "in", False{}), files, B1.wz(A)), P, e, wP, A):
  match G:
    case Tar.Go{q, st}:
      match q:
        case Tar.QArgs{}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, True{}}, []}, ({==}, ({==}, Unit{})))
        case Tar.QEnv{y}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, True{}}, []}, ({==}, ({==}, Unit{})))
        case Tar.QThreads{}:
          (Tar.Xt{st, Tar.Xr{Tar.ANum{1}, files, False{}}, []}, ({==}, ({==}, h)))
        case Tar.QSize{y}:
          TSZ(st, files, P, e, wP, A, hf, hl, h)
        case Tar.QFill{y, +off, a, +start, +k}:
          TFL(st, off, a, start, k, files, P, e, wP, A, hl, h)
        case Tar.QFillIn{y, +off, a, +start, +k}:
          TFI(e, st, off, a, start, k, files, P, wP, A, hl, h)
        case Tar.QPut{+name, a, +start, +n}:
          XPUT(name, Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start), files, st, P, e, wP, A, h)
        case Tar.QAppend{+name, a, +start, +n}:
          XAPP(name, Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start), files, st, P, e, wP, A, h)
        case Tar.QSay{y}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, False{}}, []}, ({==}, ({==}, h)))
        case Tar.QPrint{y}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, False{}}, []}, ({==}, ({==}, h)))
        case Tar.QDie{y}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, True{}}, []}, ({==}, ({==}, Unit{})))
        case Tar.QDone{}:
          (Tar.Xt{st, Tar.Xr{Tar.AGo{}, files, True{}}, []}, ({==}, ({==}, Unit{})))

# A run
# -----

# a package moved along equations of its two instances' arguments
def XTP(-T: Type, -F1: @t: T -> Tar.Xt, -F2: @t: T -> Tar.Xt, -a1: T, -b1: T, -a2: T, -b2: T, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +e1: {a1 == b1 : T}, +e2: {a2 == b2 : T}, ih: B1.CX(F1(b1), F2(b2), P, e, wP, A))
    -> B1.CX(F1(a1), F2(a2), P, e, wP, A):
  match ih:
    case (Z, r):
      match r:
        case (g1, r2):
          match r2:
            case (g2, ok):
              (Z, (Equal.trans(Tar.Xt, F1(a1), F1(b1), B1.inst(Z, P, e, wP), Equal.cong(T, Tar.Xt, F1, a1, b1, e1), g1),
                (Equal.trans(Tar.Xt, F2(a2), F2(b2), B1.inst(Z, "in", False{}, B1.wz(A)), Equal.cong(T, Tar.Xt, F2, a2, b2, e2), g2), ok)))

def ONK(-X1: Tar.Go, -X2: Tar.Go, +files: List<&2, Tar.Wf>, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, pk: B1.CG(X1, X2, P, e, A))
    -> B1.CX(Tar.xt_turn_w(X1, files, wP), Tar.xt_turn_w(X2, files, B1.wz(A)), P, e, wP, A):
  match pk:
    case (G, r):
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, ok):
              XTP(Tar.Go, y => Tar.xt_turn_w(y, files, wP), y => Tar.xt_turn_w(y, files, B1.wz(A)), X1, B1.rg(G, P, e), X2, B1.rg(G, "in", False{}), P, e, wP, A, e1, e2, TURN(G, files, P, e, wP, A, hf, hl, ok))

# a step, then its request answered
def ONE(st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.sa(st, ans, A))
    -> B1.CX(Tar.xt_turn_w(Tar.step(B1.rs(st, P, e), B1.rans(ans, e)), files, wP), Tar.xt_turn_w(Tar.step(B1.rs(st, "in", False{}), B1.rans(ans, False{})), files, B1.wz(A)), P, e, wP, A):
  ONK(Tar.step(B1.rs(st, P, e), B1.rans(ans, e)), Tar.step(B1.rs(st, "in", False{}), B1.rans(ans, False{})), files, P, e, wP, A, hf, hl, STEP(st, ans, P, e, he, A, h))

# the second half of a run (k: the run from a template)
def TWO(+p: Nat, -Y1: Tar.Xt, -Y2: Tar.Xt, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, pk: B1.CX(Y1, Y2, P, e, wP, A),
    k: @z: Tar.Xt -> @hz: B1.xok(z, A) -> B1.CX(Tar.xt_run(p, B1.inst(z, P, e, wP)), Tar.xt_run(p, B1.inst(z, "in", False{}, B1.wz(A))), P, e, wP, A))
    -> B1.CX(Tar.xt_run(p, Y1), Tar.xt_run(p, Y2), P, e, wP, A):
  match pk:
    case (Z, r):
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, ok):
              XTP(Tar.Xt, y => Tar.xt_run(p, y), y => Tar.xt_run(p, y), Y1, B1.inst(Z, P, e, wP), Y2, B1.inst(Z, "in", False{}, B1.wz(A)), P, e, wP, A, e1, e2, k(Z, ok))

def RUN(d: Nat, Z: Tar.Xt, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>}, h: B1.xok(Z, A))
    -> B1.CX(Tar.xt_run(d, B1.inst(Z, P, e, wP)), Tar.xt_run(d, B1.inst(Z, "in", False{}, B1.wz(A))), P, e, wP, A):
  match d:
    case 0n:
      match Z:
        case Tar.Xt{st, r, w}:
          match r:
            case Tar.Xr{ans, files, stop}:
              match stop:
                case True{}:
                  (Tar.Xt{st, Tar.Xr{ans, files, True{}}, []}, ({==}, ({==}, Unit{})))
                case False{}:
                  ONE(st, ans, files, P, e, he, wP, A, hf, hl, h)
    case 1n+(+p):
      match Z:
        case Tar.Xt{st, r, w}:
          match r:
            case Tar.Xr{ans, files, stop}:
              match stop:
                case True{}:
                  (Tar.Xt{st, Tar.Xr{ans, files, True{}}, []}, ({==}, ({==}, Unit{})))
                case False{}:
                  TWO(p, Tar.xt_run(p, B1.inst(Tar.Xt{st, Tar.Xr{ans, files, False{}}, []}, P, e, wP)), Tar.xt_run(p, B1.inst(Tar.Xt{st, Tar.Xr{ans, files, False{}}, []}, "in", False{}, B1.wz(A))), P, e, wP, A,
                    RUN(p, Tar.Xt{st, Tar.Xr{ans, files, False{}}, []}, P, e, he, wP, A, hf, hl, h), z => hz => RUN(p, z, P, e, he, wP, A, hf, hl, hz))

# Tar x's run of P on wP and of "in" on [in: A]
# ----------------------------------------------

def OUTI(Z: Tar.Xt, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>) -> {Tar.xt_out(B1.inst(Z, P, e, wP)) == Tar.xt_out(B1.inst(Z, "in", False{}, B1.wz(A))) : List<&2, Tar.Wf>}:
  match Z:
    case Tar.Xt{st, r, w}:
      match r:
        case Tar.Xr{ans, files, stop}:
          {==}

def OUTK(+D: Nat, -T1: Tar.Xt, -T2: Tar.Xt, -Z1: Tar.Xt, +P: String, +e: Bool, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +e1: {T1 == B1.inst(Z1, P, e, wP) : Tar.Xt}, +e2: {T2 == B1.inst(Z1, "in", False{}, B1.wz(A)) : Tar.Xt},
    pk: B1.CX(Tar.xt_run(D, B1.inst(Z1, P, e, wP)), Tar.xt_run(D, B1.inst(Z1, "in", False{}, B1.wz(A))), P, e, wP, A))
    -> {Tar.xt_out(Tar.xt_run(D, T1)) == Tar.xt_out(Tar.xt_run(D, T2)) : List<&2, Tar.Wf>}:
  match pk:
    case (Z2, r):
      match r:
        case (+a1, r2):
          match r2:
            case (+a2, ok):
              Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(Tar.xt_run(D, T1)), Tar.xt_out(Tar.xt_run(D, B1.inst(Z1, P, e, wP))), Tar.xt_out(Tar.xt_run(D, T2)),
                Equal.cong(Tar.Xt, List<&2, Tar.Wf>, y => Tar.xt_out(Tar.xt_run(D, y)), T1, B1.inst(Z1, P, e, wP), e1),
                Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(Tar.xt_run(D, B1.inst(Z1, P, e, wP))), Tar.xt_out(B1.inst(Z2, P, e, wP)), Tar.xt_out(Tar.xt_run(D, T2)),
                  Equal.cong(Tar.Xt, List<&2, Tar.Wf>, y => Tar.xt_out(y), Tar.xt_run(D, B1.inst(Z1, P, e, wP)), B1.inst(Z2, P, e, wP), a1),
                  Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(B1.inst(Z2, P, e, wP)), Tar.xt_out(B1.inst(Z2, "in", False{}, B1.wz(A))), Tar.xt_out(Tar.xt_run(D, T2)),
                    OUTI(Z2, P, e, wP, A),
                    Equal.sym(List<&2, Tar.Wf>, Tar.xt_out(Tar.xt_run(D, T2)), Tar.xt_out(B1.inst(Z2, "in", False{}, B1.wz(A))),
                      Equal.trans(List<&2, Tar.Wf>, Tar.xt_out(Tar.xt_run(D, T2)), Tar.xt_out(Tar.xt_run(D, B1.inst(Z1, "in", False{}, B1.wz(A)))), Tar.xt_out(B1.inst(Z2, "in", False{}, B1.wz(A))),
                        Equal.cong(Tar.Xt, List<&2, Tar.Wf>, y => Tar.xt_out(Tar.xt_run(D, y)), T2, B1.inst(Z1, "in", False{}, B1.wz(A)), e2),
                        Equal.cong(Tar.Xt, List<&2, Tar.Wf>, y => Tar.xt_out(y), Tar.xt_run(D, B1.inst(Z1, "in", False{}, B1.wz(A))), B1.inst(Z2, "in", False{}, B1.wz(A)), a2))))))

def OUT(+D: Nat, -T1: Tar.Xt, -T2: Tar.Xt, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>},
    pk: B1.CX(T1, T2, P, e, wP, A))
    -> {Tar.xt_out(Tar.xt_run(D, T1)) == Tar.xt_out(Tar.xt_run(D, T2)) : List<&2, Tar.Wf>}:
  match pk:
    case (Z1, r):
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, ok):
              OUTK(D, T1, T2, Z1, P, e, wP, A, e1, e2, RUN(D, Z1, P, e, he, wP, A, hf, hl, ok))

# A world's file P holding A: found, and read back as A
def FD(+f: String, +A: List<&2, U32>, +W: List<&2, Tar.Wf>) -> {Tar.found(Con{Tar.Wf{f, A}, W}, f) == True{} : Bool}:
  %Equal.sym(Bool, String.eq(f, f), True{}, GL.seq(f)) : {(_ || Tar.found(W, f)) == True{} : Bool}
  {==}

def LK(+f: String, +A: List<&2, U32>, +W: List<&2, Tar.Wf>) -> {Tar.look(Con{Tar.Wf{f, A}, W}, f) == A : List<&2, U32>}:
  %Equal.sym(Bool, String.eq(f, f), True{}, GL.seq(f)) : {Tar.lsel(_, A, Tar.look(W, f)) == A : List<&2, U32>}
  {==}

def XP(+z: Bool, +xv: Bool, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +wP: List<&2, Tar.Wf>, +A: List<&2, U32>, +hf: {Tar.found(wP, P) == True{} : Bool}, +hl: {Tar.look(wP, P) == A : List<&2, U32>})
    -> {Tar.xt_out(Tar.xt_run(Tar.xdepth(), Tar.xt_turn_w(Tar.x_start(z, True{}, xv, P), [], wP))) == Tar.run_extract_v(A, z, xv) : List<&2, Tar.Wf>}:
  OUT(Tar.xdepth(), Tar.xt_turn_w(Tar.x_start(z, True{}, xv, P), [], wP), Tar.xt_turn_w(Tar.x_start(z, True{}, xv, "in"), [], [Tar.Wf{"in", A}]), P, e, he, wP, A, hf, hl,
    TURN(Tar.Go{Tar.QSize{""}, Tar.SXSize{z, True{}, xv, ""}}, [], P, e, wP, A, hf, hl, Unit{}))

# tar x of the file f of a world whose f is A: the run of A as "in"
def XTOP(+z: Bool, +xv: Bool, +f: String, +A: List<&2, U32>, +W: List<&2, Tar.Wf>)
    -> {Tar.xt_out(Tar.xt_run(Tar.xdepth(), Tar.xt_turn_w(Tar.x_start(z, True{}, xv, f), [], Con{Tar.Wf{f, A}, W}))) == Tar.run_extract_v(A, z, xv) : List<&2, Tar.Wf>}:
  XP(z, xv, f, String.eq(f, "/dev/stdin"), {==}, Con{Tar.Wf{f, A}, W}, A, FD(f, A, W), LK(f, A, W))
