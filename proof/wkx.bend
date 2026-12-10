# tar x's walk over the archive tar c writes (T.xarchive), a member at a
# time: its head is entry_len(name, size) bytes (512, or a pax block --
# the name's record, the size's, or both -- and a header). A head is at
# least 512 bytes (XEL) and below 10240 (XEU); its length as a byte list
# (EHL, XLP2, XLP); the next quarter offset (XQ); a member is at least
# 512 bytes (XF). (The old window walk's xoff/XST/XEH/XNO went with
# next_off: the extract side uses read_head's answer, off + entry_len - 512.)
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP
import ../../bend2-libs/ustar/proof/head.bend as Hd
import ../../bend2-libs/ustar/proof/tar5.bend as T5
import ../../bend2-libs/ustar/proof/hx.bend as HX
import ../../bend2-libs/u64/u64.bend as U64

# a quarter of the head's length
def qE(b: Bool, +name: String, +sz: U64.U64) -> Nat:
  match b:
    case False{}:
      128n
    case True{}:
      Nat.add(256n, Pk.q4(Nat.add(U32.to_nat(Ustar.slen(Ustar.pax_recs(name, sz), 0)), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, sz), 0))))))

# Names
# -----

def NN(b: Bool) -> {b == Bool.not(Bool.not(b)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a name tar c takes is not empty
def HNE(+name: String, +h: {Tar.name_ok(name) == True{} : Bool}) -> {String.eq(name, SNil{}) == False{} : Bool}:
  +u = Arr.BP.and.r(Bool.not(Ustar.head_is(name, 47)), Bool.not(Tar.unsafe(name)), h)
  +u2 = Equal.trans(Bool, Tar.unsafe(name), Bool.not(Bool.not(Tar.unsafe(name))), False{}, NN(Tar.unsafe(name)), Equal.cong(Bool, Bool, z => Bool.not(z), Bool.not(Tar.unsafe(name)), True{}, u))
  Nt.ORL(String.eq(name, SNil{}), Tar.dotdot(name, 0), u2)

# The head's length
# -----------------

# its length is at least 512
def XEL(b: Bool, +name: String, +sz: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name, sz)), 512n) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_recs(name, sz), 0)
      +X = Nat.add(Nat.add(1024n, U32.to_nat(nr)), U32.to_nat(Ustar.pad32(nr)))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), 512n), Nat.is_lt(X, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), X, Hd.EVs(name, sz, hb)), {==})

# four quarters
def XQE(b: Bool, +name: String, +sz: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.double(Nat.double(qE(b, name, sz))) == U32.to_nat(Ustar.entry_len_if(b, name, sz)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_recs(name, sz), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.pad32(nr))
      +q = Pk.q4(Nat.add(NR, PD))
      Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.add(NR, PD)), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)),
        Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.double(Nat.double(q))), Nat.add(1024n, Nat.add(NR, PD)), Nt.DDA(256n, q), Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.double(Nat.double(q)), Nat.add(NR, PD), T5.PADq(nr))),
        Equal.trans(Nat, Nat.add(1024n, Nat.add(NR, PD)), Nat.add(Nat.add(1024n, NR), PD), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), Equal.sym(Nat, Nat.add(Nat.add(1024n, NR), PD), Nat.add(1024n, Nat.add(NR, PD)), Arr.C4.Nat.add_assoc(1024n, NR, PD)),
          Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), Nat.add(Nat.add(1024n, NR), PD), Hd.EVs(name, sz, hb))))

# a member's head is entry_len bytes, as a byte list (gralha-ustar's law
# head_len)
def EHL(+name: String, +sz: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_head(name, sz))) == U32.to_nat(Ustar.entry_len(name, sz)) : Nat}:
  +EH = Ustar.entry_head(name, sz)
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(EH)), String.length(EH), U32.to_nat(Ustar.entry_len(name, sz)), Lk.lenn.sb(EH), UL.head_len(name, sz, hc, hb))

# a head is below 10240 bytes (a pax head at most 9934)
def XEU(b: Bool, +name: String, +sz: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name, sz)), 10240n) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_recs(name, sz), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.pad32(nr))
      +X = Nat.add(Nat.add(1024n, NR), PD)
      +g1 = Nt.add.le(1024n, NR, 1024n, 8399n, Nt.le.refl(1024n), Hd.NRB(name, sz, hb))
      +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9423n, 511n, g1, HX.PDL(nr))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), 10240n), Nat.is_lt(X, 10240n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 10240n), U32.to_nat((1024 + nr + Ustar.pad32(nr) : U32)), X, Hd.EVs(name, sz, hb)), Nt.ltB(X, 9934n, 10240n, g2, {==}))

# The member's bytes
# ------------------

# its head, then its data, its padding and what follows
def XB(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>)
    -> {BL.app(pre, BL.app(T.xmember_bytes(name, data), Rt)) == BL.app(BL.app(pre, BL.str_bytes(Ustar.entry_head(name, T.size_of(data)))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))), Rt))) : List<&2, U32>}:
  +HB = BL.str_bytes(Ustar.entry_head(name, T.size_of(data)))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))
  +e1 = Equal.trans(List<&2, U32>, BL.app(BL.app(HB, BL.app(data, PD)), Rt), BL.app(HB, BL.app(BL.app(data, PD), Rt)), BL.app(HB, BL.app(data, BL.app(PD, Rt))), Lk.app.assoc(HB, BL.app(data, PD), Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(HB, l), BL.app(BL.app(data, PD), Rt), BL.app(data, BL.app(PD, Rt)), Lk.app.assoc(data, PD, Rt)))
  Equal.trans(List<&2, U32>, BL.app(pre, BL.app(BL.app(HB, BL.app(data, PD)), Rt)), BL.app(pre, BL.app(HB, BL.app(data, BL.app(PD, Rt)))), BL.app(BL.app(pre, HB), BL.app(data, BL.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(HB, BL.app(data, PD)), Rt), BL.app(HB, BL.app(data, BL.app(PD, Rt))), e1),
    Equal.sym(List<&2, U32>, BL.app(BL.app(pre, HB), BL.app(data, BL.app(PD, Rt))), BL.app(pre, BL.app(HB, BL.app(data, BL.app(PD, Rt)))), Lk.app.assoc(pre, HB, BL.app(data, BL.app(PD, Rt)))))

# the bytes up to the data: L + entry_len
def XLP2(+pre: List<&2, U32>, +name: String, +sz: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Pk.lenn(BL.app(pre, BL.str_bytes(Ustar.entry_head(name, sz)))) == Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name, sz))) : Nat}:
  +HB = BL.str_bytes(Ustar.entry_head(name, sz))
  Equal.trans(Nat, Pk.lenn(BL.app(pre, HB)), Nat.add(Pk.lenn(pre), Pk.lenn(HB)), Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name, sz))), Lk.lenn.app(pre, HB), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(HB), U32.to_nat(Ustar.entry_len(name, sz)), EHL(name, sz, hc, hb)))

# the bytes up to the next member
def XLP(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.app(pre, T.xmember_bytes(name, data))) == Nat.add(Nat.add(Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name, T.size_of(data)))), Pk.lenn(data)), Pk.lenn(BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))))) : Nat}:
  +HB = BL.str_bytes(Ustar.entry_head(name, T.size_of(data)))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))
  +L = Pk.lenn(pre)
  +E = U32.to_nat(Ustar.entry_len(name, T.size_of(data)))
  +ld = Pk.lenn(data)
  +lp = Pk.lenn(PD)
  +e0 = Equal.sym(List<&2, U32>, BL.app(BL.app(pre, HB), BL.app(data, PD)), BL.app(pre, BL.app(HB, BL.app(data, PD))), Lk.app.assoc(pre, HB, BL.app(data, PD)))
  +e1 = Equal.trans(Nat, Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Pk.lenn(BL.app(pre, HB)), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Lk.lenn.app(BL.app(pre, HB), BL.app(data, PD)),
    Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(pre, HB)), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(data, PD))), Pk.lenn(BL.app(pre, HB)), Nat.add(L, E), XLP2(pre, name, T.size_of(data), hc, hb)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Pk.lenn(BL.app(data, PD)), Nat.add(ld, lp), Lk.lenn.app(data, PD))))
  Equal.trans(Nat, Pk.lenn(BL.app(pre, T.xmember_bytes(name, data))), Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.app(pre, T.xmember_bytes(name, data)), BL.app(BL.app(pre, HB), BL.app(data, PD)), e0),
    Equal.trans(Nat, Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), e1, Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# a + b == c + d from a == c, b == d
def UAE(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +ha: {a == c : Nat}, +hb: {b == d : Nat}) -> {Nat.add(a, b) == Nat.add(c, d) : Nat}:
  Equal.trans(Nat, Nat.add(a, b), Nat.add(c, b), Nat.add(c, d), Equal.cong(Nat, Nat, z => Nat.add(z, b), a, c, ha), Equal.cong(Nat, Nat, z => Nat.add(c, z), b, d, hb))

# the next quarter offset
def XQ(+Q: Nat, +L: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +sz: U64.U64, +ld: Nat, +hsz: {U64.to_nat(sz) == ld : Nat}, +lp: Nat, +hlp: {U32.to_nat(Ustar.padding(sz)) == lp : Nat})
    -> {Nat.double(Nat.double(Nat.add(Nat.add(Q, qE(Ustar.needs_x(name, sz), name, sz)), Pk.q4(Nat.add(U64.to_nat(sz), U32.to_nat(Ustar.padding(sz))))))) == Nat.add(Nat.add(Nat.add(L, U32.to_nat(Ustar.entry_len(name, sz))), ld), lp) : Nat}:
  +q = qE(Ustar.needs_x(name, sz), name, sz)
  +E = U32.to_nat(Ustar.entry_len(name, sz))
  +Xp = Nat.add(U64.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
  +e1 = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, E), Nt.DDA(Q, q),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, Nat.double(Nat.double(q))), Nat.add(L, E), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(q))), Nat.double(Nat.double(Q)), L, hQ), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(q)), E, XQE(Ustar.needs_x(name, sz), name, sz, hb))))
  +e2 = Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Nat.add(ld, lp), UL.padded(sz), UAE(U64.to_nat(sz), U32.to_nat(Ustar.padding(sz)), ld, lp, hsz, hlp))
  Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Nat.add(Q, q), Pk.q4(Xp)))), Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nt.DDA(Nat.add(Q, q), Pk.q4(Xp)),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp),
      Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Pk.q4(Xp)))), Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(L, E), e1), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Nat.double(Nat.double(Pk.q4(Xp))), Nat.add(ld, lp), e2)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# a member is at least 512 bytes: the fuel left bounds the rest
def XF(+name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +p: Nat, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(BL.app(T.xmember_bytes(name, data), Rt)), Nat.add(512n, Nat.mul(p, 512n))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Rt), Nat.mul(p, 512n)) == True{} : Bool}:
  +MB = T.xmember_bytes(name, data)
  +E = U32.to_nat(Ustar.entry_len(name, T.size_of(data)))
  +lr = Pk.lenn(Rt)
  +lp = Pk.lenn(BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))))
  +Y = Nat.add(Pk.lenn(data), lp)
  +eM = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Nat.add(Nat.add(0n, E), Pk.lenn(data)), lp), Nat.add(E, Y), XLP([], name, data, hc, hb), Arr.C4.Nat.add_assoc(E, Pk.lenn(data), lp))
  +h1 = Nt.le.trans(512n, E, Pk.lenn(MB), Nt.nlt.le(512n, E, XEL(Ustar.needs_x(name, T.size_of(data)), name, T.size_of(data), hb)), Equal.trans(Bool, Nat.is_lt(E, 1n+Pk.lenn(MB)), Nat.is_lt(E, 1n+Nat.add(E, Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Pk.lenn(MB), Nat.add(E, Y), eM), Nt.le.addr(E, Y)))
  +h2 = Nt.add.le.l(512n, Pk.lenn(MB), lr, h1)
  +hf2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n))), Nat.is_lt(Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(512n, Nat.mul(p, 512n))), Nat.add(Pk.lenn(MB), lr), Pk.lenn(BL.app(MB, Rt)), Equal.sym(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(Pk.lenn(MB), lr), Lk.lenn.app(MB, Rt))), hf)
  Nt.lt.addl.inv(512n, lr, Nat.mul(p, 512n), Nt.lelt(Nat.add(512n, lr), Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n)), h2, hf2))
