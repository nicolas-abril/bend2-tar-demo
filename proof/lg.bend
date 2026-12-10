# Passing tar c's check bounds the archive: the members' total (TW, as
# totW over the files) is the archive's length (T.xarchive, a member's
# head entry_len bytes) less its two zero blocks (AR), so room(total)
# gives an archive of at most 2^62 bytes (LARGE: C = to_nat(arch_cap),
# kept folded). Every bound below 2^64 is drawn from
# 2^62 + (2^62 + 16384) < 2^64 (SL, a carry computed on U64s), never
# from a closed Nat.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../core.bend as Tar
import ../world.bend as Wo
import ./gl.bend as GL
import ./ck.bend as CK
import ./wkx.bend as WX
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/nat.bend as Nx

# Bounds
# ------

# not(b) == False: b
def NF(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)

# c not below x, as Nats
def NA(+c: U64.U64, +x: U64.U64, +h: {U64.lt(c, x) == False{} : Bool}) -> {Nat.is_lt(U64.to_nat(c), U64.to_nat(x)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U64.to_nat(c), U64.to_nat(x)), U64.lt(c, x), False{}, Equal.sym(Bool, U64.lt(c, x), Nat.is_lt(U64.to_nat(c), U64.to_nat(x)), UP.LT(c, x)), h)

# the slack past the cap
def K() -> U64.U64:
  U64.from_u32(16384)

# 2^62 + (2^62 + 16384) < 2^64, from a carry computed on U64s
def SL() -> {Nat.is_lt(Nat.add(U64.to_nat(Tar.arch_cap()), Nat.add(U64.to_nat(Tar.arch_cap()), U64.to_nat(K()))), U64.up(64n, 1n)) == True{} : Bool}:
  +c = Tar.arch_cap()
  +C = U64.to_nat(c)
  +D = U64.add(c, K())
  +eD = UP.ADDNC(c, K(), {==})
  +h2 = Equal.trans(Bool, Bool.not(Nat.is_lt(Nat.add(C, U64.to_nat(D)), U64.up(64n, 1n))), U64.carry(c, D), False{}, Equal.sym(Bool, U64.carry(c, D), Bool.not(Nat.is_lt(Nat.add(C, U64.to_nat(D)), U64.up(64n, 1n))), UP.CARRY(c, D)), {==})
  +h3 = NF(Nat.is_lt(Nat.add(C, U64.to_nat(D)), U64.up(64n, 1n)), h2)
  Nt.lt.rw(Nat.add(C, Nat.add(C, U64.to_nat(K()))), Nat.add(C, U64.to_nat(D)), U64.up(64n, 1n), Equal.cong(Nat, Nat, z => Nat.add(C, z), Nat.add(C, U64.to_nat(K())), U64.to_nat(D), Equal.sym(Nat, U64.to_nat(D), Nat.add(C, U64.to_nat(K())), eD)), h3)

# x <= C, e < KN: x + e < B
def F2(+X: Nat, +E: Nat, +C: Nat, +KN: Nat, +B: Nat, +hx: {Nat.is_lt(C, X) == False{} : Bool}, +he: {Nat.is_lt(E, KN) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(C, Nat.add(C, KN)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, E), B) == True{} : Bool}:
  +g1 = Nt.add.le(X, E, C, KN, Nt.nlt.le(X, C, hx), Nt.lt.le1(E, KN, he))
  +g2 = Nt.le.trans(Nat.add(X, E), Nat.add(C, KN), Nat.add(C, Nat.add(C, KN)), g1, Nt.le.addl(C, Nat.add(C, KN)))
  Nt.lelt(Nat.add(X, E), Nat.add(C, Nat.add(C, KN)), B, g2, hB)

# x, s <= C, e + p < KN: x + ((s + e) + p) < B
def F3(+X: Nat, +S: Nat, +E: Nat, +P: Nat, +C: Nat, +KN: Nat, +B: Nat, +hx: {Nat.is_lt(C, X) == False{} : Bool}, +hs: {Nat.is_lt(C, S) == False{} : Bool}, +he: {Nat.is_lt(Nat.add(E, P), KN) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(C, Nat.add(C, KN)), B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(X, Nat.add(Nat.add(S, E), P)), B) == True{} : Bool}:
  +g1 = Nt.add.le(S, Nat.add(E, P), C, KN, Nt.nlt.le(S, C, hs), Nt.lt.le1(Nat.add(E, P), KN, he))
  +g1c = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(S, E), P), 1n+Nat.add(C, KN)), Nat.is_lt(Nat.add(S, Nat.add(E, P)), 1n+Nat.add(C, KN)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.add(C, KN)), Nat.add(Nat.add(S, E), P), Nat.add(S, Nat.add(E, P)), Arr.C4.Nat.add_assoc(S, E, P)), g1)
  +g2 = Nt.add.le(X, Nat.add(Nat.add(S, E), P), C, Nat.add(C, KN), Nt.nlt.le(X, C, hx), g1c)
  Nt.ltB(Nat.add(X, Nat.add(Nat.add(S, E), P)), Nat.add(C, Nat.add(C, KN)), B, g2, hB)

# a head and its padding: below 16384
def HP(+E: Nat, +P: Nat, +hE: {Nat.is_lt(E, 10240n) == True{} : Bool}, +hP: {Nat.is_lt(P, 512n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(E, P), U64.to_nat(K())) == True{} : Bool}:
  Nt.lt.le(Nat.add(10240n, 511n), Nat.add(E, P), U64.to_nat(K()), Nt.lt.add2(E, 10240n, P, 511n, hE, hP), {==})

# The total
# ---------

def totW(V: List<&2, Tar.Wf>) -> U64.U64:
  match V:
    case Nil{}:
      U64.zero()
    case Con{Tar.Wf{n, b}, t}:
      +nm = n
      Tar.tot_add(totW(t), nm, Tar.fsize(b))

def TS(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {Wo.total(Con{Tar.Wf{n, b}, t}, xs) == Wo.total(t, xs) : U64.U64}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hne = GL.nott(String.eq(n, x), Arr.BP.and.l(Bool.not(String.eq(n, x)), Wo.fresh(n, r), h))
      +ih = TS(n, b, t, r, Arr.BP.and.r(Bool.not(String.eq(n, x)), Wo.fresh(n, r), h))
      Equal.trans(U64.U64, Tar.tot_add(Wo.total(Con{Tar.Wf{n, b}, t}, r), x, Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Tar.tot_add(Wo.total(t, r), x, Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Tar.tot_add(Wo.total(t, r), x, Wo.size_of(t, x)),
        Equal.cong(U64.U64, U64.U64, z => Tar.tot_add(z, x, Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Wo.total(Con{Tar.Wf{n, b}, t}, r), Wo.total(t, r), ih),
        Equal.cong(List<&2, U32>, U64.U64, z => Tar.tot_add(Wo.total(t, r), x, Tar.fsize(z)), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), GL.lk.sk(n, b, t, x, hne)))

# with distinct names, the check's total is the files'
def TW(V: List<&2, Tar.Wf>, +h: {Wo.distinct(V) == True{} : Bool}) -> {Wo.total(V, Wo.names(V)) == totW(V) : U64.U64}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hf = Arr.BP.and.l(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), h)
      +hd = Arr.BP.and.r(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), h)
      +e1 = Equal.trans(U64.U64, Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), Wo.total(t, Wo.names(t)), totW(t), TS(n, b, t, Wo.names(t), hf), TW(t, hd))
      Equal.trans(U64.U64, Tar.tot_add(Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), n, Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Tar.tot_add(totW(t), n, Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Tar.tot_add(totW(t), n, Tar.fsize(b)),
        Equal.cong(U64.U64, U64.U64, z => Tar.tot_add(z, n, Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), totW(t), e1),
        Equal.cong(List<&2, U32>, U64.U64, z => Tar.tot_add(totW(t), n, Tar.fsize(z)), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, GL.lk.me(n, b, t)))

# (X + ((E + L) + Z)) + 1024 = (E + (L + Z)) + (X + 1024)
def ALG(+X: Nat, +E: Nat, +A: Nat, +B: Nat) -> {Nat.add(Nat.add(X, Nat.add(Nat.add(E, A), B)), 1024n) == Nat.add(Nat.add(E, Nat.add(A, B)), Nat.add(X, 1024n)) : Nat}:
  +Y = Nat.add(Nat.add(E, A), B)
  +Y2 = Nat.add(E, Nat.add(A, B))
  Equal.trans(Nat, Nat.add(Nat.add(X, Y), 1024n), Nat.add(Nat.add(X, Y2), 1024n), Nat.add(Y2, Nat.add(X, 1024n)),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(X, z), 1024n), Y, Y2, Arr.C4.Nat.add_assoc(E, A, B)),
    Equal.trans(Nat, Nat.add(Nat.add(X, Y2), 1024n), Nat.add(Nat.add(Y2, X), 1024n), Nat.add(Y2, Nat.add(X, 1024n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, 1024n), Nat.add(X, Y2), Nat.add(Y2, X), Arr.C4.Nat.add_comm(X, Y2)),
      Arr.C4.Nat.add_assoc(Y2, X, 1024n)))

# one member: the total's step is the member's bytes
def ARS(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, +hc: {T.nchars_ok(n) == True{} : Bool}, +hbn: {Nat.is_lt(String.length(n), 4097n) == True{} : Bool},
    +hS: {U64.lt(Tar.arch_cap(), Tar.tot_add(totW(t), n, Tar.fsize(b))) == False{} : Bool},
    +ih: {Nat.add(U64.to_nat(totW(t)), 1024n) == Pk.lenn(T.xarchive(Wo.members(t))) : Nat})
    -> {Nat.add(U64.to_nat(Tar.tot_add(totW(t), n, Tar.fsize(b))), 1024n) == Pk.lenn(T.xarchive(Wo.members(Con{Tar.Wf{n, b}, t}))) : Nat}:
  +c = Tar.arch_cap()
  +C = U64.to_nat(c)
  +KN = U64.to_nat(K())
  +B = U64.up(64n, 1n)
  +x = totW(t)
  +s = Tar.fsize(b)
  +X = U64.to_nat(x)
  +S = U64.to_nat(s)
  +L = Pk.lenn(b)
  +e = Ustar.entry_len(n, s)
  +E = U32.to_nat(e)
  +pd = Ustar.padding(s)
  +Pd = U32.to_nat(pd)
  +ho = CK.TAc(Bool.or(U64.lt(c, x), U64.lt(c, s)), x, n, s, {==}, hS)
  +hx = CK.ORl(U64.lt(c, x), U64.lt(c, s), ho)
  +hs = CK.ORr(U64.lt(c, x), U64.lt(c, s), ho)
  +XN = NA(c, x, hx)
  +SN = NA(c, s, hs)
  # the size is the file's length
  +nc = CK.NC(s, hs)
  +es = GL.FSZ(b, nc)
  +SL0 = Equal.trans(Nat, S, Nat.add(U64.to_nat(U64.zero()), L), L, GL.LEN(b, U64.zero(), nc), {==})
  # the member's cost
  +hE = WX.XEU(Ustar.needs_x(n, s), n, s, hbn)
  +hPd = UL.padding(s)
  +f3 = F3(X, S, E, Pd, C, KN, B, XN, SN, HP(E, Pd, hE, hPd), SL())
  +f2 = Nt.lelt(Nat.add(Nat.add(S, E), Pd), Nat.add(X, Nat.add(Nat.add(S, E), Pd)), B, Nt.le.addl(X, Nat.add(Nat.add(S, E), Pd)), f3)
  +f1 = Arr.V.Lt.mono(Nat.add(S, E), Pd, B, f2)
  +m1 = UP.ADDU32FIT(s, e, f1)
  +m2 = UP.ADDU32FIT(U64.add_u32(s, e), pd, Nt.lt.rw(Nat.add(U64.to_nat(U64.add_u32(s, e)), Pd), Nat.add(Nat.add(S, E), Pd), B, Equal.cong(Nat, Nat, z => Nat.add(z, Pd), U64.to_nat(U64.add_u32(s, e)), Nat.add(S, E), m1), f2))
  +mc = Tar.member_cost(n, s)
  +M = U64.to_nat(mc)
  +eM = Equal.trans(Nat, M, Nat.add(U64.to_nat(U64.add_u32(s, e)), Pd), Nat.add(Nat.add(S, E), Pd), m2, Equal.cong(Nat, Nat, z => Nat.add(z, Pd), U64.to_nat(U64.add_u32(s, e)), Nat.add(S, E), m1))
  +m3 = UP.ADDFIT(x, mc, Nt.lt.rw(Nat.add(X, M), Nat.add(X, Nat.add(Nat.add(S, E), Pd)), B, Equal.cong(Nat, Nat, z => Nat.add(X, z), M, Nat.add(Nat.add(S, E), Pd), eM), f3))
  +eor = Equal.trans(Bool, Bool.or(U64.lt(c, x), U64.lt(c, s)), Bool.or(False{}, U64.lt(c, s)), False{}, Equal.cong(Bool, Bool, z => Bool.or(z, U64.lt(c, s)), U64.lt(c, x), False{}, hx), hs)
  +ex = Equal.cong(Bool, U64.U64, k => Bool.pick(U64.U64, k, U64.add_u32(c, 1), U64.add(x, mc)), Bool.or(U64.lt(c, x), U64.lt(c, s)), False{}, eor)
  +er = Equal.trans(Nat, U64.to_nat(Tar.tot_add(x, n, s)), U64.to_nat(U64.add(x, mc)), Nat.add(X, M), Equal.cong(U64.U64, Nat, z => U64.to_nat(z), Tar.tot_add(x, n, s), U64.add(x, mc), ex), m3)
  # the member's bytes
  +sz = T.size_of(b)
  +zs = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +Z = Pk.lenn(zs)
  +eP = Equal.trans(Nat, Pd, U32.to_nat(Ustar.padding(sz)), Z, Equal.cong(U64.U64, Nat, z => U32.to_nat(Ustar.padding(z)), s, sz, es), Equal.sym(Nat, Z, U32.to_nat(Ustar.padding(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.padding(sz)))))
  +eE = Equal.cong(U64.U64, Nat, z => U32.to_nat(Ustar.entry_len(n, z)), s, sz, es)
  +MB = T.xmember_bytes(n, b)
  +AT = T.xarchive(Wo.members(t))
  +hb = BL.str_bytes(Ustar.entry_head(n, sz))
  +bz = BL.app(b, zs)
  +eMB = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Pk.lenn(hb), Pk.lenn(bz)), Nat.add(E, Nat.add(L, Z)), Lk.lenn.app(hb, bz),
    Equal.trans(Nat, Nat.add(Pk.lenn(hb), Pk.lenn(bz)), Nat.add(E, Pk.lenn(bz)), Nat.add(E, Nat.add(L, Z)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(bz)), Pk.lenn(hb), E, Equal.trans(Nat, Pk.lenn(hb), U32.to_nat(Ustar.entry_len(n, sz)), E, WX.EHL(n, sz, hc, hbn), Equal.sym(Nat, E, U32.to_nat(Ustar.entry_len(n, sz)), eE))),
      Equal.cong(Nat, Nat, z => Nat.add(E, z), Pk.lenn(bz), Nat.add(L, Z), Lk.lenn.app(b, zs))))
  +eM2 = Equal.trans(Nat, M, Nat.add(Nat.add(S, E), Pd), Nat.add(Nat.add(E, L), Z), eM,
    Equal.trans(Nat, Nat.add(Nat.add(S, E), Pd), Nat.add(Nat.add(L, E), Z), Nat.add(Nat.add(E, L), Z),
      Equal.trans(Nat, Nat.add(Nat.add(S, E), Pd), Nat.add(Nat.add(L, E), Pd), Nat.add(Nat.add(L, E), Z), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, E), Pd), S, L, SL0), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Pd, Z, eP)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Z), Nat.add(L, E), Nat.add(E, L), Arr.C4.Nat.add_comm(L, E))))
  +q1 = Equal.cong(Nat, Nat, z => Nat.add(z, 1024n), U64.to_nat(Tar.tot_add(x, n, s)), Nat.add(X, Nat.add(Nat.add(E, L), Z)),
    Equal.trans(Nat, U64.to_nat(Tar.tot_add(x, n, s)), Nat.add(X, M), Nat.add(X, Nat.add(Nat.add(E, L), Z)), er, Equal.cong(Nat, Nat, z => Nat.add(X, z), M, Nat.add(Nat.add(E, L), Z), eM2)))
  +q2 = ALG(X, E, L, Z)
  +q3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(X, 1024n)), Nat.add(E, Nat.add(L, Z)), Pk.lenn(MB), Equal.sym(Nat, Pk.lenn(MB), Nat.add(E, Nat.add(L, Z)), eMB))
  +q4 = Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(MB), z), Nat.add(X, 1024n), Pk.lenn(AT), ih)
  +q5 = Equal.sym(Nat, Pk.lenn(BL.app(MB, AT)), Nat.add(Pk.lenn(MB), Pk.lenn(AT)), Lk.lenn.app(MB, AT))
  Equal.trans(Nat, Nat.add(U64.to_nat(Tar.tot_add(x, n, s)), 1024n), Nat.add(Nat.add(X, Nat.add(Nat.add(E, L), Z)), 1024n), Pk.lenn(BL.app(MB, AT)), q1,
    Equal.trans(Nat, Nat.add(Nat.add(X, Nat.add(Nat.add(E, L), Z)), 1024n), Nat.add(Nat.add(E, Nat.add(L, Z)), Nat.add(X, 1024n)), Pk.lenn(BL.app(MB, AT)), q2,
      Equal.trans(Nat, Nat.add(Nat.add(E, Nat.add(L, Z)), Nat.add(X, 1024n)), Nat.add(Pk.lenn(MB), Nat.add(X, 1024n)), Pk.lenn(BL.app(MB, AT)), q3,
        Equal.trans(Nat, Nat.add(Pk.lenn(MB), Nat.add(X, 1024n)), Nat.add(Pk.lenn(MB), Pk.lenn(AT)), Pk.lenn(BL.app(MB, AT)), q4, q5))))

# the total (at most 2^62) plus the two zero blocks is the archive's length
def AR(V: List<&2, Tar.Wf>, +mo: {T.xmembers_ok(Wo.members(V)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(V)) == True{} : Bool}, +hS: {U64.lt(Tar.arch_cap(), totW(V)) == False{} : Bool})
    -> {Nat.add(U64.to_nat(totW(V)), 1024n) == Pk.lenn(T.xarchive(Wo.members(V))) : Nat}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hm = Arr.BP.and.l(Bool.and(T.nchars_ok(n), BL.bytes_ok(b)), T.xmembers_ok(Wo.members(t)), mo)
      +mt = Arr.BP.and.r(Bool.and(T.nchars_ok(n), BL.bytes_ok(b)), T.xmembers_ok(Wo.members(t)), mo)
      +hc = Arr.BP.and.l(T.nchars_ok(n), BL.bytes_ok(b), hm)
      +hbn = Arr.BP.and.l(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +nt = Arr.BP.and.r(Nat.is_lt(String.length(n), 4097n), Wo.nl_ok(Wo.members(t)), nl)
      +c = Tar.arch_cap()
      +ho = CK.TAc(Bool.or(U64.lt(c, totW(t)), U64.lt(c, Tar.fsize(b))), totW(t), n, Tar.fsize(b), {==}, hS)
      +XN = CK.ORl(U64.lt(c, totW(t)), U64.lt(c, Tar.fsize(b)), ho)
      ARS(n, b, t, hc, hbn, hS, AR(t, mt, nt, XN))

# Exported: a world that passes tar c's check has an archive of at most
# 2^62 bytes (C = to_nat(arch_cap))
def LARGE(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(Tar.arch_cap()), Pk.lenn(T.xarchive(Wo.members(W)))) == False{} : Bool}:
  +N = Wo.names(W)
  +c = Tar.arch_cap()
  +C = U64.to_nat(c)
  +hg = Arr.BP.and.l(Wo.good(N), Tar.room(Wo.total(W, N)), h)
  +hr0 = Arr.BP.and.r(Wo.good(N), Tar.room(Wo.total(W, N)), h)
  +et = TW(W, CK.DG(W, W, hg))
  +hr = Equal.trans(Bool, Tar.room(totW(W)), Tar.room(Wo.total(W, N)), True{}, Equal.cong(U64.U64, Bool, z => Tar.room(z), totW(W), Wo.total(W, N), Equal.sym(U64.U64, Wo.total(W, N), totW(W), et)), hr0)
  +r = totW(W)
  +r1 = Arr.BP.and.l(U64.le(r, c), U64.le(U64.add_u32(r, 1024), c), hr)
  +r2 = Arr.BP.and.r(U64.le(r, c), U64.le(U64.add_u32(r, 1024), c), hr)
  +hS = CK.LEC(r, c, r1)
  +ar = AR(W, mo, CK.NL(W, W, hg), hS)
  +R2 = NA(c, U64.add_u32(r, 1024), CK.LEC(U64.add_u32(r, 1024), c, r2))
  +f = F2(U64.to_nat(r), U32.to_nat(1024), C, U64.to_nat(K()), U64.up(64n, 1n), NA(c, r, hS), {==}, SL())
  +m = UP.ADDU32FIT(r, 1024, f)
  +A = Pk.lenn(T.xarchive(Wo.members(W)))
  +eA = Equal.trans(Nat, U64.to_nat(U64.add_u32(r, 1024)), Nat.add(U64.to_nat(r), 1024n), A, m, ar)
  Equal.trans(Bool, Nat.is_lt(C, A), Nat.is_lt(C, U64.to_nat(U64.add_u32(r, 1024))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(C, z), A, U64.to_nat(U64.add_u32(r, 1024)), Equal.sym(Nat, U64.to_nat(U64.add_u32(r, 1024)), A, eA)), R2)

# The cap as a power of two
# -------------------------

def TN(+hi: U32, +lo: U32) -> {U64.to_nat(U64.U64{hi, lo}) == Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo)) : Nat}:
  {==}

def AZ(+y: Nat) -> {Nat.add(y, U32.to_nat(0)) == y : Nat}:
  Arr.C4.Nat.add_zero(y)

def p2u(+d: Nat) -> {Arr.AR.P2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  {==}

# 1073741824 is 2^30, neither side computed
def E30() -> {U32.to_nat(1073741824) == Arr.AR.P2(30n) : Nat}:
  Equal.trans(Nat, U32.to_nat(1073741824), U32.to_nat(BL.pow2(30n)), Arr.AR.P2(30n), Equal.cong(U32, Nat, w => U32.to_nat(w), 1073741824, BL.pow2(30n), {==}),
    Equal.trans(Nat, U32.to_nat(BL.pow2(30n)), U32.to_nat(Arr.AR.A.pow(30n)), Arr.AR.P2(30n), Equal.cong(U32, Nat, w => U32.to_nat(w), BL.pow2(30n), Arr.AR.A.pow(30n), Lk.pw.eq(30n)), Arr.AR.pow.val(30n, {==})))

# the cap is 2^62
def CAP() -> {U64.to_nat(Tar.arch_cap()) == Arr.AR.P2(1n+61n) : Nat}:
  +h = U32.to_nat(1073741824)
  +P = Arr.AR.P2(30n)
  +Pu = Arr.C4.Nat.up(30n, 1n)
  +X0 = Nat.add(U64.up(32n, h), U32.to_nat(0))
  +e0 = Equal.cong(U64.U64, Nat, z => U64.to_nat(z), Tar.arch_cap(), U64.U64{1073741824, 0}, {==})
  +e1 = TN(1073741824, 0)
  +e2 = AZ(U64.up(32n, h))
  +e3 = Equal.cong(Nat, Nat, z => U64.up(32n, z), h, P, E30())
  +e4 = Nx.upE(32n, P)
  +e5 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(32n, z), P, Pu, p2u(30n))
  +e6 = Nt.upa(32n, 30n, 1n)
  +e7 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(32n, 30n), 1n+61n, {==})
  +e8 = Equal.sym(Nat, Arr.AR.P2(1n+61n), Arr.C4.Nat.up(1n+61n, 1n), p2u(1n+61n))
  Equal.trans(Nat, U64.to_nat(Tar.arch_cap()), U64.to_nat(U64.U64{1073741824, 0}), Arr.AR.P2(1n+61n), e0,
    Equal.trans(Nat, U64.to_nat(U64.U64{1073741824, 0}), X0, Arr.AR.P2(1n+61n), e1,
      Equal.trans(Nat, X0, U64.up(32n, h), Arr.AR.P2(1n+61n), e2,
        Equal.trans(Nat, U64.up(32n, h), U64.up(32n, P), Arr.AR.P2(1n+61n), e3,
          Equal.trans(Nat, U64.up(32n, P), Arr.C4.Nat.up(32n, P), Arr.AR.P2(1n+61n), e4,
            Equal.trans(Nat, Arr.C4.Nat.up(32n, P), Arr.C4.Nat.up(32n, Pu), Arr.AR.P2(1n+61n), e5,
              Equal.trans(Nat, Arr.C4.Nat.up(32n, Pu), Arr.C4.Nat.up(Nat.add(32n, 30n), 1n), Arr.AR.P2(1n+61n), e6,
                Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(32n, 30n), 1n), Arr.C4.Nat.up(1n+61n, 1n), Arr.AR.P2(1n+61n), e7, e8))))))))

# C < 2^64
def CB() -> {Nat.is_lt(U64.to_nat(Tar.arch_cap()), U64.up(64n, 1n)) == True{} : Bool}:
  +C = U64.to_nat(Tar.arch_cap())
  Arr.V.Lt.mono(C, Nat.add(C, U64.to_nat(K())), U64.up(64n, 1n), SL())
