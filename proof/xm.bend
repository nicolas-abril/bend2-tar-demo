# tar x, plain: the world as the walk's metadata (md, MU, WM), and the
# world's archive does not start with gzip's magic (HMXW: a magic name
# goes after a pax block, whose header is named PaxHeader).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./wk1.bend as W1
import ./pl.bend as PL
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./md.bend as MD
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP
import ./wkx.bend as WX

def md(ws: List<&2, Tar.Wf>) -> List<&2, MD.Md>:
  match ws:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      Con{MD.Md{n, b}, md(t)}

def MU(ws: List<&2, Tar.Wf>) -> {MD.mup(md(ws)) == Wo.members(ws) : List<&1, T.Member>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{n, b}, l}, MD.mup(md(t)), Wo.members(t), MU(t))

def WM(ws: List<&2, Tar.Wf>) -> {W1.wfs(Wo.members(ws)) == ws : List<&2, Tar.Wf>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{Tar.Wf{n, b}, l}, W1.wfs(Wo.members(t)), t, WM(t))

def notT(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def mg(+t: List<&2, U32>) -> Bool:
  Bool.and(U32.is_eq(Lk.at(t, 0n), 31), U32.is_eq(Lk.at(t, 1n), 139))

def ORR(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

# a string of at least two bytes (all below 256) before X: mg reads its
# first two
def MGS(s: String, +X: List<&2, U32>, +h: {BL.chars_ok(s) == True{} : Bool}, +hl: {Nat.is_lt(String.length(s), 2n) == False{} : Bool}) -> {mg(BL.app(BL.str_bytes(s), X)) == Ustar.starts_magic(s) : Bool}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.tf({mg(BL.app(BL.str_bytes(SNil{}), X)) == Ustar.starts_magic(SNil{}) : Bool}, hl)
    case SCon{c, SNil{}}:
      Arr.C1.Bool.clash.tf({mg(BL.app(BL.str_bytes(SCon{c, SNil{}}), X)) == Ustar.starts_magic(SCon{c, SNil{}}) : Bool}, hl)
    case SCon{Chr{+a}, SCon{Chr{+c}, +t}}:
      +hr = Arr.BP.and.r(U32.is_lt(a, 256), Bool.and(U32.is_lt(c, 256), BL.chars_ok(t)), h)
      +ha = Arr.BP.and.l(U32.is_lt(a, 256), Bool.and(U32.is_lt(c, 256), BL.chars_ok(t)), h)
      +hc = Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), hr)
      +X1 = Bool.and(U32.is_eq(U32.and(a, 255), 31), U32.is_eq(U32.and(c, 255), 139))
      +X2 = Bool.and(U32.is_eq(a, 31), U32.is_eq(U32.and(c, 255), 139))
      +X3 = Bool.and(U32.is_eq(a, 31), U32.is_eq(c, 139))
      +e1 = Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(z, 31), U32.is_eq(U32.and(c, 255), 139)), U32.and(a, 255), a, Nt.M255(a, ha))
      +e2 = Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(a, 31), U32.is_eq(z, 139)), U32.and(c, 255), c, Nt.M255(c, hc))
      Equal.trans(Bool, X1, X2, X3, e1, e2)

# a length of at least 512 is at least 2
def nlt2(E: Nat, +h: {Nat.is_lt(E, 512n) == False{} : Bool}) -> {Nat.is_lt(E, 2n) == False{} : Bool}:
  Lk.ge.trans(E, 512n, 2n, h, {==})

# a member's bytes do not start with the magic: its head (gralha-ustar's
# laws head_len, head_bytes, head_magic) is at least 512 bytes, all
# bytes, and does not start with it
def HMX(+n: String, +d: List<&2, U32>, +R: List<&2, U32>, +hc: {T.nchars_ok(n) == True{} : Bool}, +hb: {Nat.is_lt(String.length(n), 4097n) == True{} : Bool}) -> {mg(BL.app(T.xmember_bytes(n, d), R)) == False{} : Bool}:
  +sz = BL.len(d)
  +EH = Ustar.entry_head(n, sz)
  +Z = BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(sz))))
  +E = U32.to_nat(Ustar.entry_len(n))
  +e0 = Equal.cong(List<&2, U32>, Bool, l => mg(l), BL.app(T.xmember_bytes(n, d), R), BL.app(BL.str_bytes(EH), BL.app(Z, R)), Lk.app.assoc(BL.str_bytes(EH), Z, R))
  +hl = Equal.trans(Bool, Nat.is_lt(String.length(EH), 2n), Nat.is_lt(E, 2n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 2n), String.length(EH), E, UL.head_len(n, sz, hc, hb)), nlt2(E, WX.XEL(Ustar.needs_pax(n), n, hb)))
  Equal.trans(Bool, mg(BL.app(T.xmember_bytes(n, d), R)), mg(BL.app(BL.str_bytes(EH), BL.app(Z, R))), False{}, e0,
    Equal.trans(Bool, mg(BL.app(BL.str_bytes(EH), BL.app(Z, R))), Ustar.starts_magic(EH), False{}, MGS(EH, BL.app(Z, R), UL.head_bytes(n, sz, hc, hb), hl), UL.head_magic(n, sz, hc, hb)))

# the archive tar c writes does not start with gzip's magic
def HMXW(ws: List<&2, Tar.Wf>, +ok: {T.xmembers_ok(Wo.members(ws)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(ws)) == True{} : Bool}) -> {mg(T.xarchive(Wo.members(ws))) == False{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hc = PL.andl(T.nchars_ok(n), BL.bytes_ok(b), PL.andl(Bool.and(T.nchars_ok(n), BL.bytes_ok(b)), T.xmembers_ok(Wo.members(t)), ok))
      +hb = PL.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      HMX(n, b, T.xarchive(Wo.members(t)), hc, hb)
