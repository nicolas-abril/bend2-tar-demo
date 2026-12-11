# tar create's stream is the model's archive: the manifest of a world's
# names (mrev, reversed by first_batch) is tms, and with distinct names
# each look finds the file itself, so ms over it is T.xarchive (GL).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./cm.bend as CM
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# the manifest of xs, in order
def tms(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> List<&2, M.TmD>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      +nm = h
      M.TmD{nm, T.size_of(Tar.look(W, nm))} <> tms(W, t)

# the manifest of xs as tar c is told it (sizes by Tar.fsize)
def tmsL(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> List<&2, M.TmD>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      +nm = h
      M.TmD{nm, CM.sz(W, nm)} <> tmsL(W, t)

def MR(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +acc: List<&2, M.TmD>) -> {CM.mrev(W, xs, acc) == List.reverse.go(&2, M.TmD, tmsL(W, xs), acc) : List<&2, M.TmD>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      MR(W, t, Con{M.TmD{h, CM.sz(W, h)}, acc})

def RR(a: List<&2, M.TmD>, +b: List<&2, M.TmD>) -> {List.reverse.go(&2, M.TmD, List.reverse.go(&2, M.TmD, a, b), []) == List.reverse.go(&2, M.TmD, b, a) : List<&2, M.TmD>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, Con{h, b})

# the members first_batch starts from
def MEM(+W: List<&2, Tar.Wf>, +xs: List<&2, String>) -> {List.reverse(&2, M.TmD, CM.mrev(W, xs, [])) == tmsL(W, xs) : List<&2, M.TmD>}:
  Equal.trans(List<&2, M.TmD>, List.reverse(&2, M.TmD, CM.mrev(W, xs, [])), List.reverse.go(&2, M.TmD, List.reverse.go(&2, M.TmD, tmsL(W, xs), []), []), tmsL(W, xs),
    Equal.cong(List<&2, M.TmD>, List<&2, M.TmD>, z => List.reverse.go(&2, M.TmD, z, []), CM.mrev(W, xs, []), List.reverse.go(&2, M.TmD, tmsL(W, xs), []), MR(W, xs, [])),
    RR(tmsL(W, xs), []))

# Sizes
# -----

# every size tar c is told is below 2^64 - 1: one more does not carry
def small(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      +nm = h
      Bool.and(Bool.not(U64.carry(CM.sz(W, nm), U64.from_u32(1))), small(W, t))

def nt0(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# a count whose next step carries stays put
def LSAT(xs: List<&2, U32>, +acc: U64.U64, +hb: {U64.carry(acc, U64.from_u32(1)) == True{} : Bool}) -> {Tar.len64(xs, acc) == acc : U64.U64}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), True{}, hb) : {Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1)))) == acc : U64.U64}
      LSAT(t, acc, hb)

def LENb(xs: List<&2, U32>, b: Bool, +acc: U64.U64, +eb: {U64.carry(acc, U64.from_u32(1)) == b : Bool}, +h: {U64.carry(Tar.len64(xs, acc), U64.from_u32(1)) == False{} : Bool}) -> {U64.to_nat(Tar.len64(xs, acc)) == Nat.add(U64.to_nat(acc), Pk.lenn(xs)) : Nat}:
  match xs, b:
    case Nil{}, b:
      Equal.sym(Nat, Nat.add(U64.to_nat(acc), 0n), U64.to_nat(acc), Arr.C4.Nat.add_zero(U64.to_nat(acc)))
    case Con{hd, +t}, True{}:
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), True{}, eb) : {U64.to_nat(Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1))))) == Nat.add(U64.to_nat(acc), 1n+Pk.lenn(t)) : Nat}
      +e1 = Equal.cong(U64.U64, Bool, z => U64.carry(z, U64.from_u32(1)), Tar.len64(t, acc), acc, LSAT(t, acc, eb))
      +h1 = Equal.trans(Bool, U64.carry(Tar.len64(t, Bool.pick(U64.U64, True{}, acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), U64.carry(Tar.len64(t, Bool.pick(U64.U64, U64.carry(acc, U64.from_u32(1)), acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), False{},
        Equal.cong(Bool, Bool, c => U64.carry(Tar.len64(t, Bool.pick(U64.U64, c, acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), True{}, U64.carry(acc, U64.from_u32(1)), Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), True{}, eb)), h)
      Arr.C1.Bool.clash.tf({U64.to_nat(Tar.len64(t, acc)) == Nat.add(U64.to_nat(acc), 1n+Pk.lenn(t)) : Nat}, Equal.trans(Bool, True{}, U64.carry(acc, U64.from_u32(1)), False{}, Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), True{}, eb), Equal.trans(Bool, U64.carry(acc, U64.from_u32(1)), U64.carry(Tar.len64(t, acc), U64.from_u32(1)), False{}, Equal.sym(Bool, U64.carry(Tar.len64(t, acc), U64.from_u32(1)), U64.carry(acc, U64.from_u32(1)), e1), h1)))
    case Con{hd, +t}, False{}:
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), False{}, eb) : {U64.to_nat(Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1))))) == Nat.add(U64.to_nat(acc), 1n+Pk.lenn(t)) : Nat}
      +a1 = U64.add(acc, U64.from_u32(1))
      +A = U64.to_nat(acc)
      +L = Pk.lenn(t)
      +h1 = Equal.trans(Bool, U64.carry(Tar.len64(t, Bool.pick(U64.U64, False{}, acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), U64.carry(Tar.len64(t, Bool.pick(U64.U64, U64.carry(acc, U64.from_u32(1)), acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), False{},
        Equal.cong(Bool, Bool, c => U64.carry(Tar.len64(t, Bool.pick(U64.U64, c, acc, U64.add(acc, U64.from_u32(1)))), U64.from_u32(1)), False{}, U64.carry(acc, U64.from_u32(1)), Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), False{}, eb)), h)
      +ih = LENb(t, U64.carry(a1, U64.from_u32(1)), a1, {==}, h1)
      +ea = Equal.cong(Nat, Nat, z => Nat.add(z, L), U64.to_nat(a1), Nat.add(A, 1n), UP.ADDNC(acc, U64.from_u32(1), eb))
      Equal.trans(Nat, U64.to_nat(Tar.len64(t, a1)), Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), ih,
        Equal.trans(Nat, Nat.add(U64.to_nat(a1), L), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), ea, Arr.C4.Nat.add_assoc(A, 1n, L)))

# a count that ends below 2^64 - 1 is exact
def LEN(xs: List<&2, U32>, +acc: U64.U64, +h: {U64.carry(Tar.len64(xs, acc), U64.from_u32(1)) == False{} : Bool}) -> {U64.to_nat(Tar.len64(xs, acc)) == Nat.add(U64.to_nat(acc), Pk.lenn(xs)) : Nat}:
  LENb(xs, U64.carry(acc, U64.from_u32(1)), acc, {==}, h)

def LL(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), LL(t))

# such a size is the file's (T.size_of)
def FSZ(+xs: List<&2, U32>, +h: {U64.carry(Tar.fsize(xs), U64.from_u32(1)) == False{} : Bool}) -> {Tar.fsize(xs) == T.size_of(xs) : U64.U64}:
  +e1 = Equal.trans(Nat, U64.to_nat(Tar.fsize(xs)), Pk.lenn(xs), List.length(&2, U32, xs), LEN(xs, U64.zero(), h), LL(xs))
  Equal.trans(U64.U64, Tar.fsize(xs), U64.from_nat(U64.to_nat(Tar.fsize(xs))), T.size_of(xs), Equal.sym(U64.U64, U64.from_nat(U64.to_nat(Tar.fsize(xs))), Tar.fsize(xs), UP.FROMTO(Tar.fsize(xs))),
    Equal.cong(Nat, U64.U64, z => U64.from_nat(z), U64.to_nat(Tar.fsize(xs)), List.length(&2, U32, xs), e1))

# with every size below 2^64 - 1, the manifest tar c is told is the files'
def TL(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {small(W, xs) == True{} : Bool}) -> {tmsL(W, xs) == tms(W, xs) : List<&2, M.TmD>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +c = Bool.not(U64.carry(CM.sz(W, x), U64.from_u32(1)))
      +e = FSZ(Tar.look(W, x), nt0(U64.carry(CM.sz(W, x), U64.from_u32(1)), Arr.BP.and.l(c, small(W, t), h)))
      Equal.trans(List<&2, M.TmD>, Con{M.TmD{x, CM.sz(W, x)}, tmsL(W, t)}, Con{M.TmD{x, T.size_of(Tar.look(W, x))}, tmsL(W, t)}, Con{M.TmD{x, T.size_of(Tar.look(W, x))}, tms(W, t)},
        Equal.cong(U64.U64, List<&2, M.TmD>, z => Con{M.TmD{x, z}, tmsL(W, t)}, CM.sz(W, x), T.size_of(Tar.look(W, x)), e),
        Equal.cong(List<&2, M.TmD>, List<&2, M.TmD>, z => Con{M.TmD{x, T.size_of(Tar.look(W, x))}, z}, tmsL(W, t), tms(W, t), TL(W, t, Arr.BP.and.r(c, small(W, t), h))))

# Names
# -----

def ncmp(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ncmp(p)

def ucmp(+x: U32) -> {U32.cmp(x, x) == EQ{} : Cmp}:
  Equal.trans(Cmp, U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x)), ncmp(U32.to_nat(x)))

def ueqr(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(x, x), EQ{}, ucmp(x))

def seq(s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Bool, String.eq.go(t, t, U32.is_eq(x, x)), String.eq.go(t, t, True{}), True{},
        Equal.cong(Bool, Bool, c => String.eq.go(t, t, c), U32.is_eq(x, x), True{}, ueqr(x)), seq(t))

def nott(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def andl(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

# a look past a file of another name
def lk.sk(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, +x: String, +h: {String.eq(n, x) == False{} : Bool}) -> {Tar.look(Con{Tar.Wf{n, b}, t}, x) == Tar.look(t, x) : List<&2, U32>}:
  Equal.cong(Bool, List<&2, U32>, c => Tar.lsel(c, b, Tar.look(t, x)), String.eq(n, x), False{}, h)

def lk.me(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>) -> {Tar.look(Con{Tar.Wf{n, b}, t}, n) == b : List<&2, U32>}:
  Equal.cong(Bool, List<&2, U32>, c => Tar.lsel(c, b, Tar.look(t, n)), String.eq(n, n), True{}, seq(n))

# The stream
# ----------

# one member's bytes, then rest, as ms writes them
def mb(+n: String, +x: List<&2, U32>, +rest: List<&2, U32>) -> List<&2, U32>:
  BL.app(M.hbytes(n, T.size_of(x)), BL.app(x, BL.app(BL.zeros(U32.to_nat(Ustar.padding(T.size_of(x)))), rest)))

# past a file whose name xs do not have, ms is the same
def SH(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, xs)) == M.ms(t, tms(t, xs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +P = Bool.not(String.eq(n, x))
      +el = lk.sk(n, b, t, x, nott(String.eq(n, x), andl(P, Wo.fresh(n, r), h)))
      +ih = SH(n, b, t, r, andr(P, Wo.fresh(n, r), h))
      Equal.trans(List<&2, U32>, mb(x, Tar.look(Con{Tar.Wf{n, b}, t}, x), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), mb(x, Tar.look(t, x), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), mb(x, Tar.look(t, x), M.ms(t, tms(t, r))),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => mb(x, z, M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), el),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => mb(x, Tar.look(t, x), z), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r)), M.ms(t, tms(t, r)), ih))

def ll.len(xs: List<&2, U32>, +a: U32) -> {Tar.llen(xs, a) == BL.len_go(xs, a) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      ll.len(t, (a + 1 : U32))

# a member as ms writes it is T's member_bytes
def MB(+n: String, +b: List<&2, U32>, +rest: List<&2, U32>) -> {mb(n, b, rest) == BL.app(T.xmember_bytes(n, b), rest) : List<&2, U32>}:
  -L = List<&2, U32>
  +hb = BL.str_bytes(Ustar.entry_head(n, T.size_of(b)))
  +z = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(b))))
  +e2 = Equal.cong(L, L, w => BL.app(hb, w), BL.app(b, BL.app(z, rest)), BL.app(BL.app(b, z), rest), Equal.sym(L, BL.app(BL.app(b, z), rest), BL.app(b, BL.app(z, rest)), Lk.app.assoc(b, z, rest)))
  +e3 = Equal.sym(L, BL.app(BL.app(hb, BL.app(b, z)), rest), BL.app(hb, BL.app(BL.app(b, z), rest)), Lk.app.assoc(hb, BL.app(b, z), rest))
  Equal.trans(L, BL.app(hb, BL.app(b, BL.app(z, rest))), BL.app(hb, BL.app(BL.app(b, z), rest)), BL.app(BL.app(hb, BL.app(b, z)), rest), e2, e3)

# the stream of a world's manifest is its archive
def GL(+W: List<&2, Tar.Wf>, +h: {Wo.distinct(W) == True{} : Bool}) -> {M.ms(W, tms(W, Wo.names(W))) == T.xarchive(Wo.members(W)) : List<&2, U32>}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      -L = List<&2, U32>
      +F = Wo.fresh(n, Wo.names(t))
      +ih = GL(t, andr(F, Wo.distinct(t), h))
      +es = SH(n, b, t, Wo.names(t), andl(F, Wo.distinct(t), h))
      +R1 = M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, Wo.names(t)))
      +R2 = M.ms(t, tms(t, Wo.names(t)))
      Equal.trans(L, mb(n, Tar.look(Con{Tar.Wf{n, b}, t}, n), R1), mb(n, b, R1), BL.app(T.xmember_bytes(n, b), T.xarchive(Wo.members(t))),
        Equal.cong(L, L, z => mb(n, z, R1), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, lk.me(n, b, t)),
        Equal.trans(L, mb(n, b, R1), mb(n, b, T.xarchive(Wo.members(t))), BL.app(T.xmember_bytes(n, b), T.xarchive(Wo.members(t))),
          Equal.cong(L, L, z => mb(n, b, z), R1, T.xarchive(Wo.members(t)), Equal.trans(L, R1, R2, T.xarchive(Wo.members(t)), es, ih)),
          MB(n, b, T.xarchive(Wo.members(t)))))
