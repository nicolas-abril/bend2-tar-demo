# The plain start's facts, moved from the old walk (wk2, xm): the world's
# archive does not start with gzip's magic (HMXW: a magic name goes after
# a pax block, whose header is named PaxHeader), so neither does a packed
# array of it (ISG), and the world is its members' files (WM).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/bytes.bend as By
import ../../bend2-libs/proof-kit/bits.bend as Bits
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../core.bend as Tar
import ../world.bend as Wo
import ./sk1.bend as S1
import ./wk1.bend as W1
import ./pl.bend as PL
import ./wkx.bend as WX

# Bits
# ----

law Z24:
  for a: U32
  {U32.shln(U32.shln(a, 24n), 8n) == 0 : U32}

def Z24(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

law L0:
  for a: U32
  {U32.and(255, U32.and(65535, a)) == U32.and(255, a) : U32}

def L0(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

law L1:
  for a: U32
  {U32.and(255, U32.shrn(U32.and(65535, a), 8n)) == U32.and(255, U32.shrn(a, 8n)) : U32}

def L1(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or0(+w: U32) -> {U32.or(w, 0) == w : U32}:
  match w:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, x, Word.zero(32n)), x, Bits.or_zero(32n, x))

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# 0 and 1 are below any Bd(d)
def bd0(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

def bd1(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

# The magic
# ---------

# the low half of the first word is 35615 only if its bytes are 31, 139
def key.b(b: Bool, +G0: U32, +G1: U32, +c0: U32, +c1: U32, +h0: {U32.and(G0, 255) == c0 : U32}, +h1: {U32.and(U32.shrn(G0, 8n), 255) == c1 : U32}, +hm: {Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)) == False{} : Bool}, +hb: {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == b : Bool}) -> {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == False{} : Bool}:
  match b:
    case False{}:
      hb
    case True{}:
      +H = U32.shln(U32.shln(G1, 24n), 8n)
      +e1 = Nt.ueq(U32.and(U32.or(G0, H), 65535), 35615, hb)
      +eV = Equal.trans(U32, U32.or(G0, H), U32.or(G0, 0), G0, Equal.cong(U32, U32, z => U32.or(G0, z), H, 0, Z24(G1)), or0(G0))
      +e2 = Equal.trans(U32, U32.and(G0, 65535), U32.and(U32.or(G0, H), 65535), 35615, Equal.sym(U32, U32.and(U32.or(G0, H), 65535), U32.and(G0, 65535), Equal.cong(U32, U32, z => U32.and(z, 65535), U32.or(G0, H), G0, eV)), e1)
      +e3 = Equal.trans(U32, U32.and(65535, G0), U32.and(G0, 65535), 35615, By.and_comm(65535, G0), e2)
      +q0a = Equal.trans(U32, c0, U32.and(G0, 255), U32.and(255, G0), Equal.sym(U32, U32.and(G0, 255), c0, h0), By.and_comm(G0, 255))
      +q0b = Equal.trans(U32, c0, U32.and(255, G0), U32.and(255, U32.and(65535, G0)), q0a, Equal.sym(U32, U32.and(255, U32.and(65535, G0)), U32.and(255, G0), L0(G0)))
      +q0 = Equal.trans(U32, c0, U32.and(255, U32.and(65535, G0)), U32.and(255, 35615), q0b, Equal.cong(U32, U32, z => U32.and(255, z), U32.and(65535, G0), 35615, e3))
      +S = U32.shrn(G0, 8n)
      +q1a = Equal.trans(U32, c1, U32.and(S, 255), U32.and(255, S), Equal.sym(U32, U32.and(S, 255), c1, h1), By.and_comm(S, 255))
      +q1b = Equal.trans(U32, c1, U32.and(255, S), U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), q1a, Equal.sym(U32, U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), U32.and(255, S), L1(G0)))
      +q1 = Equal.trans(U32, c1, U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), U32.and(255, U32.shrn(35615, 8n)), q1b, Equal.cong(U32, U32, z => U32.and(255, U32.shrn(z, 8n)), U32.and(65535, G0), 35615, e3))
      +m1 = Equal.trans(Bool, Bool.and(U32.is_eq(31, 31), U32.is_eq(c1, 139)), Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)), False{}, Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(z, 31), U32.is_eq(c1, 139)), 31, c0, Equal.sym(U32, c0, 31, q0)), hm)
      +m2 = Equal.trans(Bool, U32.is_eq(139, 139), U32.is_eq(c1, 139), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 139), 139, c1, Equal.sym(U32, c1, 139, q1)), m1)
      Arr.C1.Bool.clash.tf({U32.is_eq(U32.and(U32.or(G0, H), 65535), 35615) == False{} : Bool}, m2)

def KEY(+G0: U32, +G1: U32, +c0: U32, +c1: U32, +h0: {U32.and(G0, 255) == c0 : U32}, +h1: {U32.and(U32.shrn(G0, 8n), 255) == c1 : U32}, +hm: {Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)) == False{} : Bool}) -> {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == False{} : Bool}:
  +b = U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)
  key.b(b, G0, G1, c0, c1, h0, h1, hm, {==})

# byte P of the packed list, read through BV
def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +X: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {S1.BV(Pk.packr(d, Lk.rev_onto(X, [])), j) == Lk.at(X, P) : U32}:
  +rs = Lk.rev_onto(X, [])
  +t = Pk.packr(d, rs)
  +e = Equal.trans(Array<U32> & U32, (Arr.AR.toArr(t), S1.BV(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, P)), Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), S1.BV(t, j)), S1.BA(t, j)), Lk.RDB(d, hd, rs, hl, j, P, hj, hp))
  Equal.trans(U32, S1.BV(t, j), Pk.Sp(rs, P), Lk.at(X, P), Equal.cong(Array<U32> & U32, U32, snd, (Arr.AR.toArr(t), S1.BV(t, j)), (Arr.AR.toArr(t), Pk.Sp(rs, P)), e), Lk.SPX([], X, P))

# no gzip magic at the head of the packed archive
def ISG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +X: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(d)) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(Lk.at(X, 0n), 31), U32.is_eq(Lk.at(X, 1n), 139)) == False{} : Bool}) -> {Gz.is_gzip(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(X, [])))) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(X, []))), False{}) : Array<U32> & Bool}:
  +rs = Lk.rev_onto(X, [])
  +t = Pk.packr(d, rs)
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +p0 = Arr.AR.p2.pos(d)
  +h0 = BYT(d, hd, X, hl, 0, 0n, {==}, bd0(Arr.AR.P2(d), p0))
  +h1 = BYT(d, hd, X, hl, 1, 1n, {==}, bd1(Arr.AR.P2(d), p0))
  +k = KEY(G0, G1, Lk.at(X, 0n), Lk.at(X, 1n), h0, h1, hm)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), S1.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), S1.GG(t, 1))
  +e3 = Equal.cong(Bool, Array<U32> & Bool, b => (Arr.AR.toArr(t), b), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615), False{}, k)
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), False{}), e1,
    Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)), (Arr.AR.toArr(t), False{}), e2, e3))

# The archive's magic
# -------------------

def WM(ws: List<&2, Tar.Wf>) -> {W1.wfs(Wo.members(ws)) == ws : List<&2, Tar.Wf>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{Tar.Wf{n, b}, l}, W1.wfs(Wo.members(t)), t, WM(t))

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
  +sz = T.size_of(d)
  +EH = Ustar.entry_head(n, sz)
  +Z = BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(sz))))
  +E = U32.to_nat(Ustar.entry_len(n, sz))
  +e0 = Equal.cong(List<&2, U32>, Bool, l => mg(l), BL.app(T.xmember_bytes(n, d), R), BL.app(BL.str_bytes(EH), BL.app(Z, R)), Lk.app.assoc(BL.str_bytes(EH), Z, R))
  +hl = Equal.trans(Bool, Nat.is_lt(String.length(EH), 2n), Nat.is_lt(E, 2n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 2n), String.length(EH), E, UL.head_len(n, sz, hc, hb)), nlt2(E, WX.XEL(Ustar.needs_x(n, sz), n, sz, hb)))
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

# 2^32 is one more than the all-ones word
# --------------------------------------

def ONES(k: Nat) -> {1n+Word.to_nat(k, By.ones(k)) == Arr.C4.Nat.up(k, 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Word.to_nat(p, By.ones(p)), Arr.C4.Nat.up(p, 1n), ONES(p))

# 1 + 4294967295 is 2^32, with neither side computed
def ONEx(+x: U32, +h: {x == U32{By.ones(32n)} : U32}) -> {1n+U32.to_nat(x) == Arr.C4.Nat.up(32n, 1n) : Nat}:
  +w = By.ones(32n)
  Equal.trans(Nat, 1n+U32.to_nat(x), 1n+U32.to_nat(U32{w}), Arr.C4.Nat.up(32n, 1n), Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), x, U32{w}, h),
    Equal.trans(Nat, 1n+U32.to_nat(U32{w}), 1n+Word.to_nat(32n, w), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), ONES(32n)))
