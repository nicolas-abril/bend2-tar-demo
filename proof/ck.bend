# tar c's check (Tar.ck_go, as cm's ckok over the manifest) is
# Wo.create_ok (BR); what passing it gives the round trip (DG, NM, NL,
# SMG, AF).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./cm.bend as CM
import ./gl.bend as GL
import ./wk1.bend as W1
import ./sf.bend as Sf
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/nat.bend as Nt

# The check
# ---------

def nmsT(L: List<&2, M.TmD>) -> List<&2, String>:
  match L:
    case Nil{}:
      []
    case Con{M.TmD{n, s}, t}:
      n <> nmsT(t)

def totL(L: List<&2, M.TmD>) -> U64.U64:
  match L:
    case Nil{}:
      U64.zero()
    case Con{M.TmD{n, s}, t}:
      Tar.tot_add(totL(t), n, s)

def okL(L: List<&2, M.TmD>) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{M.TmD{+n, +s}, +t}:
      Bool.and(Bool.and(Tar.tm_ok(n), Tar.unseen(n, nmsT(t))), okL(t))

# the check walks the manifest from its last member
def REVL(L: List<&2, M.TmD>, R: List<&2, M.TmD>) -> {CM.ckok(List.reverse.go(&2, M.TmD, L, R), [], [], U64.zero(), True{}) == CM.ckok(R, L, nmsT(L), totL(L), okL(L)) : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{M.TmD{+n, +s}, +t}:
      REVL(t, Con{M.TmD{n, s}, R})

def NT(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {nmsT(GL.tmsL(W, xs)) == xs : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, String>, List<&2, String>, z => Con{h, z}, nmsT(GL.tmsL(W, t)), t, NT(W, t))

def TT(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {totL(GL.tmsL(W, xs)) == Wo.total(W, xs) : U64.U64}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(U64.U64, U64.U64, z => Tar.tot_add(z, h, CM.sz(W, h)), totL(GL.tmsL(W, t)), Wo.total(W, t), TT(W, t))

def OG(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {okL(GL.tmsL(W, xs)) == Wo.good(xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +e1 = Equal.cong(List<&2, String>, Bool, z => Bool.and(Bool.and(Tar.tm_ok(h), Tar.unseen(h, z)), okL(GL.tmsL(W, t))), nmsT(GL.tmsL(W, t)), t, NT(W, t))
      +e2 = Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Tar.tm_ok(h), Tar.unseen(h, t)), z), okL(GL.tmsL(W, t)), Wo.good(t), OG(W, t))
      Equal.trans(Bool, Bool.and(Bool.and(Tar.tm_ok(h), Tar.unseen(h, nmsT(GL.tmsL(W, t)))), okL(GL.tmsL(W, t))), Bool.and(Bool.and(Tar.tm_ok(h), Tar.unseen(h, t)), okL(GL.tmsL(W, t))), Bool.and(Bool.and(Tar.tm_ok(h), Tar.unseen(h, t)), Wo.good(t)), e1, e2)

def CF(+W: List<&2, Tar.Wf>, xs: List<&2, String>, X: Bool) -> {CM.ckf(GL.tmsL(W, xs), X) == X : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# tar c's verdict on a world's names is create_ok
def BR(+W: List<&2, Tar.Wf>) -> {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == Wo.create_ok(W) : Bool}:
  -ML = List<&2, M.TmD>
  +N = Wo.names(W)
  +L = GL.tmsL(W, N)
  +e1 = Equal.cong(ML, Bool, z => CM.ckok(z, [], [], U64.zero(), True{}), CM.mrev(W, N, []), List.reverse.go(&2, M.TmD, L, []), GL.MR(W, N, []))
  +e2 = REVL(L, [])
  +e3 = Equal.cong(Bool, Bool, z => CM.ckf(L, Bool.and(z, Tar.room(totL(L)))), okL(L), Wo.good(N), OG(W, N))
  +e4 = Equal.cong(U64.U64, Bool, z => CM.ckf(L, Bool.and(Wo.good(N), Tar.room(z))), totL(L), Wo.total(W, N), TT(W, N))
  +e5 = CF(W, N, Bool.and(Wo.good(N), Tar.room(Wo.total(W, N))))
  Equal.trans(Bool, CM.ckok(CM.mrev(W, N, []), [], [], U64.zero(), True{}), CM.ckok(List.reverse.go(&2, M.TmD, L, []), [], [], U64.zero(), True{}), Wo.create_ok(W), e1,
    Equal.trans(Bool, CM.ckok(List.reverse.go(&2, M.TmD, L, []), [], [], U64.zero(), True{}), CM.ckf(L, Bool.and(okL(L), Tar.room(totL(L)))), Wo.create_ok(W), e2,
      Equal.trans(Bool, CM.ckf(L, Bool.and(okL(L), Tar.room(totL(L)))), CM.ckf(L, Bool.and(Wo.good(N), Tar.room(totL(L)))), Wo.create_ok(W), e3,
        Equal.trans(Bool, CM.ckf(L, Bool.and(Wo.good(N), Tar.room(totL(L)))), CM.ckf(L, Bool.and(Wo.good(N), Tar.room(Wo.total(W, N)))), Wo.create_ok(W), e4, e5))))

# What passing it gives
# ---------------------

def UF(+n: String, xs: List<&2, String>) -> {Tar.unseen(n, xs) == Wo.fresh(n, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Bool, Bool, z => Bool.and(Bool.not(String.eq(n, x)), z), Tar.unseen(n, t), Wo.fresh(n, t), UF(n, t))

# no name twice
def DG(+W: List<&2, Tar.Wf>, V: List<&2, Tar.Wf>, +h: {Wo.good(Wo.names(V)) == True{} : Bool}) -> {Wo.distinct(V) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +a = Bool.and(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)))
      +ha = Arr.BP.and.l(a, Wo.good(Wo.names(t)), h)
      +hu = Arr.BP.and.r(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)), ha)
      +hf = Equal.trans(Bool, Wo.fresh(n, Wo.names(t)), Tar.unseen(n, Wo.names(t)), True{}, Equal.sym(Bool, Tar.unseen(n, Wo.names(t)), Wo.fresh(n, Wo.names(t)), UF(n, Wo.names(t))), hu)
      Sf.amk(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), hf, DG(W, t, Arr.BP.and.r(a, Wo.good(Wo.names(t)), h)))

# every name safe
def NM(+W: List<&2, Tar.Wf>, V: List<&2, Tar.Wf>, +h: {Wo.good(Wo.names(V)) == True{} : Bool}) -> {W1.nm_ok(Wo.members(V)) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +a = Bool.and(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)))
      +ha = Arr.BP.and.l(a, Wo.good(Wo.names(t)), h)
      +ht = Arr.BP.and.l(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)), ha)
      +hn = Arr.BP.and.l(Tar.name_ok(n), Tar.fits(4096n, n), ht)
      Sf.amk(Tar.name_ok(n), W1.nm_ok(Wo.members(t)), hn, NM(W, t, Arr.BP.and.r(a, Wo.good(Wo.names(t)), h)))

# a name that fits n bytes has at most n
def FL(n: Nat, s: String, +h: {Tar.fits(n, s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), 1n+n) == True{} : Bool}:
  match n, s:
    case k, SNil{}:
      {==}
    case 0n, SCon{c, t}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(String.length(SCon{c, t}), 1n) == True{} : Bool}, h)
    case 1n+p, SCon{c, t}:
      FL(p, t, h)

# every name at most 4096 bytes
def NL(+W: List<&2, Tar.Wf>, V: List<&2, Tar.Wf>, +h: {Wo.good(Wo.names(V)) == True{} : Bool}) -> {Wo.nl_ok(Wo.members(V)) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +a = Bool.and(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)))
      +ha = Arr.BP.and.l(a, Wo.good(Wo.names(t)), h)
      +ht = Arr.BP.and.l(Tar.tm_ok(n), Tar.unseen(n, Wo.names(t)), ha)
      +hf = Arr.BP.and.r(Tar.name_ok(n), Tar.fits(4096n, n), ht)
      Sf.amk(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), FL(4096n, n, hf), NL(W, t, Arr.BP.and.r(a, Wo.good(Wo.names(t)), h)))

# sizes
# -----

def LE2LT(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a, b:
    case 0n, b:
      Arr.V.Lt.no0(b)
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p, 1n+q:
      LE2LT(p, q, h)

# x <= y: not y < x
def LEC(+x: U64.U64, +y: U64.U64, +h: {U64.le(x, y) == True{} : Bool}) -> {U64.lt(y, x) == False{} : Bool}:
  +X = U64.to_nat(x)
  +Y = U64.to_nat(y)
  Equal.trans(Bool, U64.lt(y, x), Nat.is_lt(Y, X), False{}, UP.LT(y, x), LE2LT(X, Y, Equal.trans(Bool, Nat.is_le(X, Y), U64.le(x, y), True{}, Equal.sym(Bool, U64.le(x, y), Nat.is_le(X, Y), UP.LE(x, y)), h)))

# a size at most 2^62: one more does not carry
def NC(+s: U64.U64, +h: {U64.lt(Tar.arch_cap(), s) == False{} : Bool}) -> {U64.carry(s, U64.from_u32(1)) == False{} : Bool}:
  +o = U64.from_u32(1)
  +S = U64.to_nat(s)
  +C = U64.to_nat(Tar.arch_cap())
  +X = U64.to_nat(Tar.u64_max())
  +O = U64.to_nat(o)
  +h1 = Equal.trans(Bool, Nat.is_lt(C, S), U64.lt(Tar.arch_cap(), s), False{}, Equal.sym(Bool, U64.lt(Tar.arch_cap(), s), Nat.is_lt(C, S), UP.LT(Tar.arch_cap(), s)), h)
  +h2 = Equal.trans(Bool, Nat.is_lt(C, X), U64.lt(Tar.arch_cap(), Tar.u64_max()), True{}, Equal.sym(Bool, U64.lt(Tar.arch_cap(), Tar.u64_max()), Nat.is_lt(C, X), UP.LT(Tar.arch_cap(), Tar.u64_max())), {==})
  +h3 = Arr.BP.le.lt.trans(S, C, X, h1, h2)
  +eO = Equal.trans(Nat, Nat.add(S, O), Nat.add(S, 1n), 1n+S, Equal.cong(Nat, Nat, z => Nat.add(S, z), O, 1n, {==}), Arr.C4.Nat.add_comm(S, 1n))
  +h5 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(S, O)), Nat.is_lt(X, 1n+S), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Nat.add(S, O), 1n+S, eO), Nt.lt.nsucc(S, X, h3))
  +h4 = Arr.BP.le.lt.trans(Nat.add(S, O), X, U64.up(64n, 1n), h5, UP.VAL(Tar.u64_max()))
  Equal.trans(Bool, U64.carry(s, o), Bool.not(Nat.is_lt(Nat.add(S, O), U64.up(64n, 1n))), Bool.not(True{}), UP.CARRY(s, o), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Nat.add(S, O), U64.up(64n, 1n)), True{}, h4))

# a total at most 2^62 did not saturate: neither its part nor the size did
def TAc(c: Bool, +T: U64.U64, +n: String, +s: U64.U64, +ec: {Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), s)) == c : Bool}, +h: {U64.lt(Tar.arch_cap(), Bool.pick(U64.U64, c, U64.add_u32(Tar.arch_cap(), 1), U64.add(T, Tar.member_cost(n, s)))) == False{} : Bool}) -> {Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), s)) == False{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), s)) == False{} : Bool}, h)
    case False{}:
      ec

def ORl(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ORr(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

# every size tar c is told, when the total is at most 2^62, is exact
def SMG(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {U64.lt(Tar.arch_cap(), Wo.total(W, xs)) == False{} : Bool}) -> {GL.small(W, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +T = Wo.total(W, t)
      +s = CM.sz(W, x)
      +a = U64.lt(Tar.arch_cap(), T)
      +b = U64.lt(Tar.arch_cap(), s)
      +ho = TAc(Bool.or(a, b), T, x, s, {==}, h)
      +hc = Equal.cong(Bool, Bool, z => Bool.not(z), U64.carry(s, U64.from_u32(1)), False{}, NC(s, ORr(a, b, ho)))
      Sf.amk(Bool.not(U64.carry(s, U64.from_u32(1))), GL.small(W, t), hc, SMG(W, t, ORl(a, b, ho)))

def OR1(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def AF1(+n: String, +b: List<&2, U32>, +V: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {CM.allf(V, xs) == True{} : Bool}) -> {CM.allf(Con{Tar.Wf{n, b}, V}, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(Tar.found(V, x), CM.allf(V, t), h)
      +f = Equal.trans(Bool, Bool.or(String.eq(n, x), Tar.found(V, x)), Bool.or(String.eq(n, x), True{}), True{}, Equal.cong(Bool, Bool, z => Bool.or(String.eq(n, x), z), Tar.found(V, x), True{}, hx), OR1(String.eq(n, x)))
      Sf.amk(Tar.found(Con{Tar.Wf{n, b}, V}, x), CM.allf(Con{Tar.Wf{n, b}, V}, t), f, AF1(n, b, V, t, Arr.BP.and.r(Tar.found(V, x), CM.allf(V, t), h)))

# every name has a file
def AF(V: List<&2, Tar.Wf>) -> {CM.allf(V, Wo.names(V)) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +f = Equal.cong(Bool, Bool, z => Bool.or(z, Tar.found(t, n)), String.eq(n, n), True{}, GL.seq(n))
      Sf.amk(Tar.found(Con{Tar.Wf{n, b}, t}, n), CM.allf(Con{Tar.Wf{n, b}, t}, Wo.names(t)), f, AF1(n, b, t, Wo.names(t), AF(t)))
