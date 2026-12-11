# tar c's plain batches from the world (pd.bend), part 4: the first
# batch's stream from world_ok. Its members' facts (gok: a head of
# entry_len bytes, 512 to 10239, all bytes), its bytes, its length below
# 2^63 (the archive, T.xarchive, is at most 2^62 = to_nat(arch_cap)
# bytes) and the number of names at most 2^62.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./fi.bend as I
import ./gl.bend as GL
import ./cm.bend as CM
import ./pc.bend as PC
import ./pd2.bend as A
import ./wkx.bend as WX
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UQ
import ./lg.bend as LG

# Bytes
# -----

def bz(n: Nat) -> {BL.bytes_ok(BL.zeros(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      bz(p)

def bapp(a: List<&2, U32>, +b: List<&2, U32>, +ha: {BL.bytes_ok(a) == True{} : Bool}, +hb: {BL.bytes_ok(b) == True{} : Bool}) -> {BL.bytes_ok(BL.app(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      I.andI(U32.is_lt(x, 256), BL.bytes_ok(BL.app(t, b)), I.andl(U32.is_lt(x, 256), BL.bytes_ok(t), ha), bapp(t, b, I.andr(U32.is_lt(x, 256), BL.bytes_ok(t), ha), hb))

def bsb(s: String, +h: {BL.chars_ok(s) == True{} : Bool}) -> {BL.bytes_ok(BL.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      I.andI(U32.is_lt(c, 256), BL.bytes_ok(BL.str_bytes(t)), I.andl(U32.is_lt(c, 256), BL.chars_ok(t), h), bsb(t, I.andr(U32.is_lt(c, 256), BL.chars_ok(t), h)))

# a member's head facts (fi's hlok): entry_len bytes, 512 to 10239
def HLOK(+nm: String, +sz: U64.U64, +hc: {T.nchars_ok(nm) == True{} : Bool}, +hb: {Nat.is_lt(String.length(nm), 4097n) == True{} : Bool}) -> {I.hlok(nm, sz) == True{} : Bool}:
  +e1 = I.EQT(Pk.lenn(M.hbytes(nm, sz)), I.el(nm, sz), WX.EHL(nm, sz, hc, hb))
  +e2 = Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(I.el(nm, sz), 512n), False{}, WX.XEL(Ustar.needs_x(nm, sz), nm, sz, hb))
  +e3 = WX.XEU(Ustar.needs_x(nm, sz), nm, sz, hb)
  I.andI(Nat.is_eq(Pk.lenn(M.hbytes(nm, sz)), I.el(nm, sz)), Bool.and(Bool.not(Nat.is_lt(I.el(nm, sz), 512n)), Nat.is_lt(I.el(nm, sz), 10240n)), e1, I.andI(Bool.not(Nat.is_lt(I.el(nm, sz), 512n)), Nat.is_lt(I.el(nm, sz), 10240n), e2, e3))

# the archive's bytes
def BOKW(W: List<&2, Tar.Wf>, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {BL.bytes_ok(T.xarchive(Wo.members(W))) == True{} : Bool}:
  match W:
    case Nil{}:
      bz(1024n)
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = I.andl(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hbd = I.andr(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.xmembers_ok(Wo.members(t)), hm)
      +hbn = I.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +hnt = I.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +z = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(b))))
      +hb = BL.str_bytes(Ustar.entry_head(n, T.size_of(b)))
      +hmb = bapp(hb, BL.app(b, z), bsb(Ustar.entry_head(n, T.size_of(b)), UL.head_bytes(n, T.size_of(b), hc, hbn)), bapp(b, z, hbd, bz(U32.to_nat(Ustar.padding(T.size_of(b))))))
      bapp(T.xmember_bytes(n, b), T.xarchive(Wo.members(t)), hmb, BOKW(t, hmt, hnt))

# Lengths
# -------

def LAPPL(+x: List<&2, U32>, +y: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(x), 1n+Pk.lenn(BL.app(x, y))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.app(x, y)), Nat.add(Pk.lenn(x), Pk.lenn(y)), Pk.lenn(x), Lk.lenn.app(x, y), Nt.le.addr(Pk.lenn(x), Pk.lenn(y)))

def LAPPR(+x: List<&2, U32>, +y: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(y), 1n+Pk.lenn(BL.app(x, y))) == True{} : Bool}:
  Nt.le.rwr(Pk.lenn(BL.app(x, y)), Nat.add(Pk.lenn(x), Pk.lenn(y)), Pk.lenn(y), Lk.lenn.app(x, y), Nt.le.addl(Pk.lenn(x), Pk.lenn(y)))

# a member is at least 512 bytes (its head is)
def MBL(+n: String, +b: List<&2, U32>, +hc: {T.nchars_ok(n) == True{} : Bool}, +hbn: {Nat.is_lt(String.length(n), 4097n) == True{} : Bool}) -> {Nat.is_lt(512n, 1n+Pk.lenn(T.xmember_bytes(n, b))) == True{} : Bool}:
  +E = U32.to_nat(Ustar.entry_len(n, T.size_of(b)))
  +hb = BL.str_bytes(Ustar.entry_head(n, T.size_of(b)))
  +Z = BL.app(b, BL.zeros(U32.to_nat(Ustar.padding(T.size_of(b)))))
  +LZ = Pk.lenn(Z)
  +eL = Equal.trans(Nat, Pk.lenn(T.xmember_bytes(n, b)), Nat.add(Pk.lenn(hb), LZ), Nat.add(E, LZ), Lk.lenn.app(hb, Z), Equal.cong(Nat, Nat, z => Nat.add(z, LZ), Pk.lenn(hb), E, WX.EHL(n, T.size_of(b), hc, hbn)))
  +h512 = Nt.nlt.le(512n, E, WX.XEL(Ustar.needs_x(n, T.size_of(b)), n, T.size_of(b), hbn))
  Nt.le.rwb(512n, Nat.add(E, LZ), Pk.lenn(T.xmember_bytes(n, b)), Equal.sym(Nat, Pk.lenn(T.xmember_bytes(n, b)), Nat.add(E, LZ), eL), Nt.le.trans(512n, E, Nat.add(E, LZ), h512, Nt.le.addr(E, LZ)))

# past a member, 511 more bytes at least
def MBA(+n: String, +b: List<&2, U32>, +At: List<&2, U32>, +hc: {T.nchars_ok(n) == True{} : Bool}, +hbn: {Nat.is_lt(String.length(n), 4097n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(511n, Pk.lenn(At)), Pk.lenn(BL.app(T.xmember_bytes(n, b), At))) == True{} : Bool}:
  +MB = T.xmember_bytes(n, b)
  +A = Pk.lenn(At)
  +g = Nt.add.le(512n, A, Pk.lenn(MB), A, MBL(n, b, hc, hbn), Nt.le.refl(A))
  I.ltR(Nat.add(511n, A), Nat.add(Pk.lenn(MB), A), Pk.lenn(BL.app(MB, At)), True{}, Equal.sym(Nat, Pk.lenn(BL.app(MB, At)), Nat.add(Pk.lenn(MB), A), Lk.lenn.app(MB, At)), g)

# fewer names than archive bytes (a member is at least 512 bytes)
def NLW(W: List<&2, Tar.Wf>, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlen(Wo.names(W)), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = I.andl(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.xmembers_ok(Wo.members(t)), hm)
      +hbn = I.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +hnt = I.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +N = CM.nlen(Wo.names(t))
      +At = T.xarchive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.xmember_bytes(n, b)
      +h1 = Nt.lelt(A, Nat.add(511n, A), Pk.lenn(BL.app(MB, At)), Nt.le.addl(511n, A), MBA(n, b, At, hc, hbn))
      A.ltS(N, Pk.lenn(BL.app(MB, At)), Nt.lelt(N, A, Pk.lenn(BL.app(MB, At)), NLW(t, hmt, hnt), h1))

# the manifest's turns, quiet: fewer than archive bytes
def NLV.F(W: List<&2, Tar.Wf>, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(False{}, Wo.names(W)), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = I.andl(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.xmembers_ok(Wo.members(t)), hm)
      +hbn = I.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +hnt = I.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +N = CM.nlv(False{}, Wo.names(t))
      +At = T.xarchive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.xmember_bytes(n, b)
      +h1 = Nt.lelt(A, Nat.add(511n, A), Pk.lenn(BL.app(MB, At)), Nt.le.addl(511n, A), MBA(n, b, At, hc, hbn))
      A.ltS(N, Pk.lenn(BL.app(MB, At)), Nt.lelt(N, A, Pk.lenn(BL.app(MB, At)), NLV.F(t, hmt, hnt), h1))

# the manifest's turns, verbose (two a name): fewer than archive bytes
def NLV.T(W: List<&2, Tar.Wf>, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(True{}, Wo.names(W)), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = I.andl(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.xmembers_ok(Wo.members(t)), hm)
      +hbn = I.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +hnt = I.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +N = CM.nlv(True{}, Wo.names(t))
      +At = T.xarchive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.xmember_bytes(n, b)
      +L = Pk.lenn(BL.app(MB, At))
      +g0 = Nt.le.trans(2n+A, Nat.add(511n, A), L, Nt.le.addl(509n, A), Nt.lt.le1(Nat.add(511n, A), L, MBA(n, b, At, hc, hbn)))
      Nt.le.trans(2n+N, 2n+A, L, A.ltS(1n+N, 2n+A, A.ltS(N, 1n+A, NLV.T(t, hmt, hnt))), g0)

def NLV(+vb: Bool, W: List<&2, Tar.Wf>, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(vb, Wo.names(W)), 1n+Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match vb:
    case True{}:
      NLV.T(W, hm, hn)
    case False{}:
      NLV.F(W, hm, hn)

# The members' facts
# ------------------

def mh(+n: String, +L: List<&2, U32>, +Q: Bool) -> Bool:
  Bool.and(Nat.is_eq(U64.to_nat(T.size_of(L)), Pk.lenn(L)), Bool.and(I.hlok(n, T.size_of(L)), Bool.and(BL.chars_ok(Ustar.entry_head(n, T.size_of(L))), Q)))

# past a file whose name xs do not have, mok is the same (gl's SH)
def MSK(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, xs)) == I.mok(t, GL.tms(t, xs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +P = Bool.not(String.eq(n, x))
      +el = GL.lk.sk(n, b, t, x, GL.nott(String.eq(n, x), GL.andl(P, Wo.fresh(n, r), h)))
      +ih = MSK(n, b, t, r, GL.andr(P, Wo.fresh(n, r), h))
      Equal.trans(Bool, mh(x, Tar.look(Con{Tar.Wf{n, b}, t}, x), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), mh(x, Tar.look(t, x), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), mh(x, Tar.look(t, x), I.mok(t, GL.tms(t, r))),
        Equal.cong(List<&2, U32>, Bool, z => mh(x, z, I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), el),
        Equal.cong(Bool, Bool, z => mh(x, Tar.look(t, x), z), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r)), I.mok(t, GL.tms(t, r)), ih))

def LN0(p: Nat, h: {Nat.is_lt(p, 0n) == True{} : Bool}) -> {Nat.is_lt(0n, 1n+p) == False{} : Bool}:
  match p:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 1n+q:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 2n+q) == False{} : Bool}, h)

# a <= c from a < 1 + c
def LN(a: Nat, c: Nat, h: {Nat.is_lt(a, 1n+c) == True{} : Bool}) -> {Nat.is_lt(c, a) == False{} : Bool}:
  match a, c:
    case 0n, c:
      Arr.V.Lt.no0(c)
    case 1n+p, 0n:
      LN0(p, h)
    case 1n+p, 1n+q:
      LN(p, q, h)

# a file's size is its length (the archive is at most C < 2^64 bytes)
def SZE(+b: List<&2, U32>, +LA: Nat, +hbl: {Nat.is_lt(Pk.lenn(b), 1n+LA) == True{} : Bool}, +hL: {Nat.is_lt(U64.to_nat(Tar.arch_cap()), LA) == False{} : Bool}) -> {U64.to_nat(T.size_of(b)) == Pk.lenn(b) : Nat}:
  +C = U64.to_nat(Tar.arch_cap())
  +B = U64.up(64n, 1n)
  +hbB = Nt.lelt(Pk.lenn(b), C, B, Nt.le.trans(Pk.lenn(b), LA, C, hbl, Nt.nlt.le(LA, C, hL)), LG.CB())
  +eL = GL.LL(b)
  +N = List.length(&2, U32, b)
  +hlB = Nt.lt.rw(N, Pk.lenn(b), B, Equal.sym(Nat, Pk.lenn(b), N, eL), hbB)
  Equal.trans(Nat, U64.to_nat(T.size_of(b)), U64.to_nat(U64.from_nat(N)), Pk.lenn(b), Equal.cong(U64.U64, Nat, z => U64.to_nat(z), T.size_of(b), U64.from_nat(N), {==}),
    Equal.trans(Nat, U64.to_nat(U64.from_nat(N)), N, Pk.lenn(b), UQ.FROMNAT(N, hlB), Equal.sym(Nat, Pk.lenn(b), N, eL)))

# the manifest's facts, for an archive of at most C bytes
def MOKW(W: List<&2, Tar.Wf>, +hd: {Wo.distinct(W) == True{} : Bool}, +hm: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +hn: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +hL: {Nat.is_lt(U64.to_nat(Tar.arch_cap()), Pk.lenn(T.xarchive(Wo.members(W)))) == False{} : Bool})
    -> {I.mok(W, GL.tms(W, Wo.names(W))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.nchars_ok(n), BL.bytes_ok(b))
      +hc = I.andl(T.nchars_ok(n), BL.bytes_ok(b), I.andl(S, T.xmembers_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.xmembers_ok(Wo.members(t)), hm)
      +hbn = I.andl(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +hnt = I.andr(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), hn)
      +Fr = Wo.fresh(n, Wo.names(t))
      +hdt = GL.andr(Fr, Wo.distinct(t), hd)
      +hfr = GL.andl(Fr, Wo.distinct(t), hd)
      +C = U64.to_nat(Tar.arch_cap())
      +sz = T.size_of(b)
      +At = T.xarchive(Wo.members(t))
      +MB = T.xmember_bytes(n, b)
      +z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +hb = BL.str_bytes(Ustar.entry_head(n, sz))
      +LA = Pk.lenn(BL.app(MB, At))
      +hL1 = Equal.trans(Bool, Nat.is_lt(C, LA), Nat.is_lt(C, Pk.lenn(T.xarchive(Wo.members(Con{Tar.Wf{n, b}, t})))), False{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(C, Pk.lenn(l)), BL.app(MB, At), T.xarchive(Wo.members(Con{Tar.Wf{n, b}, t})), {==}), hL)
      +hLt = LN(Pk.lenn(At), C, Nt.le.trans(Pk.lenn(At), LA, C, LAPPR(MB, At), Nt.nlt.le(LA, C, hL1)))
      +hbl = Nt.le.trans(Pk.lenn(b), Pk.lenn(BL.app(b, z)), LA, LAPPL(b, z), Nt.le.trans(Pk.lenn(BL.app(b, z)), Pk.lenn(MB), LA, LAPPR(hb, BL.app(b, z)), LAPPL(MB, At)))
      +esz = SZE(b, LA, hbl, hL1)
      +M1 = I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, Wo.names(t)))
      +hM1 = Equal.trans(Bool, M1, I.mok(t, GL.tms(t, Wo.names(t))), True{}, MSK(n, b, t, Wo.names(t), hfr), MOKW(t, hdt, hmt, hnt, hLt))
      +hcc = I.andI(Nat.is_eq(U64.to_nat(sz), Pk.lenn(b)), Bool.and(I.hlok(n, sz), Bool.and(BL.chars_ok(Ustar.entry_head(n, sz)), M1)), I.EQT(U64.to_nat(sz), Pk.lenn(b), esz),
        I.andI(I.hlok(n, sz), Bool.and(BL.chars_ok(Ustar.entry_head(n, sz)), M1), HLOK(n, sz, hc, hbn),
          I.andI(BL.chars_ok(Ustar.entry_head(n, sz)), M1, UL.head_bytes(n, sz, hc, hbn), hM1)))
      Equal.trans(Bool, mh(n, Tar.look(Con{Tar.Wf{n, b}, t}, n), M1), mh(n, b, M1), True{}, Equal.cong(List<&2, U32>, Bool, z => mh(n, z, M1), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, GL.lk.me(n, b, t)), hcc)

# The world
# ---------

def hW(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Wo.distinct(W) == True{} : Bool}:
  I.andl(Wo.distinct(W), Bool.and(T.xmembers_ok(Wo.members(W)), Bool.and(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W))), ok)

def mo(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {T.xmembers_ok(Wo.members(W)) == True{} : Bool}:
  +X = Bool.and(T.xmembers_ok(Wo.members(W)), Bool.and(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W)))
  I.andl(T.xmembers_ok(Wo.members(W)), Bool.and(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W)), I.andr(Wo.distinct(W), X, ok))

def nl(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Wo.nl_ok(Wo.members(W)) == True{} : Bool}:
  +Y = Bool.and(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W))
  +X = Bool.and(T.xmembers_ok(Wo.members(W)), Y)
  I.andl(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W), I.andr(T.xmembers_ok(Wo.members(W)), Y, I.andr(Wo.distinct(W), X, ok)))

# tar c's check passes
def cok(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Wo.create_ok(W) == True{} : Bool}:
  +Y = Bool.and(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W))
  +X = Bool.and(T.xmembers_ok(Wo.members(W)), Y)
  I.andr(Wo.nl_ok(Wo.members(W)), Wo.create_ok(W), I.andr(T.xmembers_ok(Wo.members(W)), Y, I.andr(Wo.distinct(W), X, ok)))

# the archive is at most C = to_nat(arch_cap) bytes
def AB(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(Tar.arch_cap()), Pk.lenn(T.xarchive(Wo.members(W)))) == False{} : Bool}:
  LG.LARGE(W, cok(W, ok), mo(W, ok))

# ... at most 2^62
def LA(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(T.xarchive(Wo.members(W))), 1n+Arr.AR.P2(1n+61n)) == True{} : Bool}:
  +A = Pk.lenn(T.xarchive(Wo.members(W)))
  Nt.le.rwb(A, U64.to_nat(Tar.arch_cap()), Arr.AR.P2(1n+61n), LG.CAP(), Nt.nlt.le(A, U64.to_nat(Tar.arch_cap()), AB(W, ok)))

# ... below 2^63
def LB(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(T.xarchive(Wo.members(W))), Arr.AR.P2(63n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(T.xarchive(Wo.members(W))), Arr.AR.P2(1n+61n), Arr.AR.P2(63n), LA(W, ok), Arr.AR.p2.lt(1n+61n, 63n, {==}))

# the first batch's stream: its facts, its bytes, its length
def gok0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {I.gok(W, PC.g0(W)) == True{} : Bool}:
  MOKW(W, hW(W, ok), mo(W, ok), nl(W, ok), AB(W, ok))

def bs0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {BL.bytes_ok(M.gs(W, PC.g0(W))) == True{} : Bool}:
  +S = M.gs(W, PC.g0(W))
  +X = T.xarchive(Wo.members(W))
  Equal.trans(Bool, BL.bytes_ok(S), BL.bytes_ok(X), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.bytes_ok(l), S, X, GL.GL(W, hW(W, ok))), BOKW(W, mo(W, ok), nl(W, ok)))

def G0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.gs(W, PC.g0(W))), Arr.AR.P2(63n)) == True{} : Bool}:
  +S = M.gs(W, PC.g0(W))
  +X = T.xarchive(Wo.members(W))
  I.ltL(Pk.lenn(X), Pk.lenn(S), Arr.AR.P2(63n), True{}, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), X, S, Equal.sym(List<&2, U32>, S, X, GL.GL(W, hW(W, ok)))), LB(W, ok))

# at most 2^62 names
def NL(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(CM.nlen(Wo.names(W)), 1n+Arr.AR.P2(1n+61n)) == True{} : Bool}:
  Nt.le.trans(CM.nlen(Wo.names(W)), Pk.lenn(T.xarchive(Wo.members(W))), Arr.AR.P2(1n+61n), NLW(W, mo(W, ok), nl(W, ok)), LA(W, ok))

# at most 2^62 turns for the names, verbose or not
def NLv(+vb: Bool, +W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(vb, Wo.names(W)), 1n+Arr.AR.P2(1n+61n)) == True{} : Bool}:
  Nt.le.trans(CM.nlv(vb, Wo.names(W)), Pk.lenn(T.xarchive(Wo.members(W))), Arr.AR.P2(1n+61n), NLV(vb, W, mo(W, ok), nl(W, ok)), LA(W, ok))
