# tar x's walk over the archive tar c writes (T.xarchive), a member at a
# time: its head is entry_len bytes (512, or a pax block and a header);
# header_at_x reads it as the member's own header, at xoff, under its
# whole name (XEH); the data starts right after the head (XST), the
# next member right after the padding (XNO, XQ), and a member is at
# least 512 bytes (XF).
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

# the member's own header: past its pax block, if it has one
def xoff(b: Bool, +name: String, +off: U32) -> U32:
  match b:
    case False{}:
      off
    case True{}:
      (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)

# a quarter of the head's length
def qE(b: Bool, +name: String) -> Nat:
  match b:
    case False{}:
      128n
    case True{}:
      Nat.add(256n, Pk.q4(Nat.add(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0))))))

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

# a pax head's length, as Nats
def EV(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0))), U32.to_nat(Ustar.padding(Ustar.slen(Ustar.pax_record(name), 0)))) : Nat}:
  +r = Ustar.pax_record(name)
  +nr = Ustar.slen(r, 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.padding(nr))
  +h8 = UL.record_len(name, hb)
  +g1 = Nt.add.le(1024n, NR, 1024n, 8191n, Nt.le.refl(1024n), h8)
  +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, UL.padding(nr))
  +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9726n, Lk.Bd(12n), g2, {==})
  +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.padding(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

# its length is at least 512
def XEL(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name)), 512n) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +X = Nat.add(Nat.add(1024n, U32.to_nat(nr)), U32.to_nat(Ustar.padding(nr)))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), 512n), Nat.is_lt(X, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), X, EV(name, hb)), {==})

# four quarters
def XQE(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.double(Nat.double(qE(b, name))) == U32.to_nat(Ustar.entry_len_if(b, name)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +q = Pk.q4(Nat.add(NR, PD))
      Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.add(NR, PD)), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)),
        Equal.trans(Nat, Nat.double(Nat.double(Nat.add(256n, q))), Nat.add(1024n, Nat.double(Nat.double(q))), Nat.add(1024n, Nat.add(NR, PD)), Nt.DDA(256n, q), Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.double(Nat.double(q)), Nat.add(NR, PD), UL.padded(nr))),
        Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Nat.add(1024n, Nat.add(NR, PD)), EV(name, hb)))

# (((L + 512) + NR) + PD) + 512 = L + ((1024 + NR) + PD)
def A4(+L: Nat, +NR: Nat, +PD: Nat) -> {Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n) == Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)) : Nat}:
  +Y = Nat.add(NR, PD)
  +X = Nat.add(512n, Y)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(Nat.add(L, 512n), Y), Nat.add(L, X), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD), Arr.C4.Nat.add_assoc(L, 512n, Y))
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n), Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), Nat.add(L, X), e1),
    Equal.trans(Nat, Nat.add(Nat.add(L, X), 512n), Nat.add(L, Nat.add(X, 512n)), Nat.add(L, Nat.add(Nat.add(1024n, NR), PD)), Arr.C4.Nat.add_assoc(L, X, 512n),
      Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n))))

# the data starts after the head: xoff + 512 = L + entry_len
def XST(b: Bool, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +name: String, +off: U32, +L: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(L, U32.to_nat(Ustar.entry_len_if(b, name))), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((xoff(b, name, off) + 512 : U32)) == Nat.add(L, U32.to_nat(Ustar.entry_len_if(b, name))) : Nat}:
  match b:
    case False{}:
      Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
    case True{}:
      +nr = Ustar.slen(Ustar.pax_record(name), 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +E = Nat.add(Nat.add(1024n, NR), PD)
      +eE = EV(name, hb)
      +hB2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, E), Lk.Bd(d)), Nat.is_lt(Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), Lk.Bd(d)), E, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), E, eE)), hB)
      +P4 = Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n)
      +eA = A4(L, NR, PD)
      +b4 = Equal.trans(Bool, Nat.is_lt(P4, Lk.Bd(d)), Nat.is_lt(Nat.add(L, E), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), P4, Nat.add(L, E), eA), hB2)
      +b3 = Arr.V.Lt.mono(Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n, Lk.Bd(d), b4)
      +b2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, Lk.Bd(d), b3)
      +b1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, Lk.Bd(d), b2)
      +u1 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, b1)
      +u2 = Lk.uadd(d, h2, (off + 512 : U32), nr, Nat.add(L, 512n), NR, u1, {==}, b2)
      +u3 = Lk.uadd(d, h2, (off + 512 + nr : U32), Ustar.padding(nr), Nat.add(Nat.add(L, 512n), NR), PD, u2, {==}, b3)
      +u4 = Lk.uadd(d, h2, (off + 512 + nr + Ustar.padding(nr) : U32), 512, Nat.add(Nat.add(Nat.add(L, 512n), NR), PD), 512n, u3, {==}, b4)
      Equal.trans(Nat, U32.to_nat((off + 512 + nr + Ustar.padding(nr) + 512 : U32)), P4, Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), u4,
        Equal.trans(Nat, P4, Nat.add(L, E), Nat.add(L, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32))), eA, Equal.cong(Nat, Nat, z => Nat.add(L, z), E, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), Equal.sym(Nat, U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), E, eE))))

# a member's head is entry_len bytes, as a byte list (gralha-ustar's law
# head_len)
def EHL(+name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.str_bytes(Ustar.entry_head(name, sz))) == U32.to_nat(Ustar.entry_len(name)) : Nat}:
  +EH = Ustar.entry_head(name, sz)
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(EH)), String.length(EH), U32.to_nat(Ustar.entry_len(name)), Lk.lenn.sb(EH), UL.head_len(name, sz, hc, hb))

# The member's bytes
# ------------------

# its head, then its data, its padding and what follows
def XB(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>)
    -> {BL.app(pre, BL.app(T.xmember_bytes(name, data), Rt)) == BL.app(BL.app(pre, BL.str_bytes(Ustar.entry_head(name, BL.len(data)))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))), Rt))) : List<&2, U32>}:
  +HB = BL.str_bytes(Ustar.entry_head(name, BL.len(data)))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(BL.len(data))))
  +e1 = Equal.trans(List<&2, U32>, BL.app(BL.app(HB, BL.app(data, PD)), Rt), BL.app(HB, BL.app(BL.app(data, PD), Rt)), BL.app(HB, BL.app(data, BL.app(PD, Rt))), Lk.app.assoc(HB, BL.app(data, PD), Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(HB, l), BL.app(BL.app(data, PD), Rt), BL.app(data, BL.app(PD, Rt)), Lk.app.assoc(data, PD, Rt)))
  Equal.trans(List<&2, U32>, BL.app(pre, BL.app(BL.app(HB, BL.app(data, PD)), Rt)), BL.app(pre, BL.app(HB, BL.app(data, BL.app(PD, Rt)))), BL.app(BL.app(pre, HB), BL.app(data, BL.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(HB, BL.app(data, PD)), Rt), BL.app(HB, BL.app(data, BL.app(PD, Rt))), e1),
    Equal.sym(List<&2, U32>, BL.app(BL.app(pre, HB), BL.app(data, BL.app(PD, Rt))), BL.app(pre, BL.app(HB, BL.app(data, BL.app(PD, Rt)))), Lk.app.assoc(pre, HB, BL.app(data, BL.app(PD, Rt)))))

# the bytes up to the data: L + entry_len
def XLP2(+pre: List<&2, U32>, +name: String, +sz: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Pk.lenn(BL.app(pre, BL.str_bytes(Ustar.entry_head(name, sz)))) == Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))) : Nat}:
  +HB = BL.str_bytes(Ustar.entry_head(name, sz))
  Equal.trans(Nat, Pk.lenn(BL.app(pre, HB)), Nat.add(Pk.lenn(pre), Pk.lenn(HB)), Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))), Lk.lenn.app(pre, HB), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(HB), U32.to_nat(Ustar.entry_len(name)), EHL(name, sz, hc, hb)))

# the bytes up to the next member
def XLP(+pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Pk.lenn(BL.app(pre, T.xmember_bytes(name, data))) == Nat.add(Nat.add(Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len(name))), Pk.lenn(data)), Pk.lenn(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))))) : Nat}:
  +HB = BL.str_bytes(Ustar.entry_head(name, BL.len(data)))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(BL.len(data))))
  +L = Pk.lenn(pre)
  +E = U32.to_nat(Ustar.entry_len(name))
  +ld = Pk.lenn(data)
  +lp = Pk.lenn(PD)
  +e0 = Equal.sym(List<&2, U32>, BL.app(BL.app(pre, HB), BL.app(data, PD)), BL.app(pre, BL.app(HB, BL.app(data, PD))), Lk.app.assoc(pre, HB, BL.app(data, PD)))
  +e1 = Equal.trans(Nat, Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Pk.lenn(BL.app(pre, HB)), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Lk.lenn.app(BL.app(pre, HB), BL.app(data, PD)),
    Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(pre, HB)), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Pk.lenn(BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(data, PD))), Pk.lenn(BL.app(pre, HB)), Nat.add(L, E), XLP2(pre, name, BL.len(data), hc, hb)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Pk.lenn(BL.app(data, PD)), Nat.add(ld, lp), Lk.lenn.app(data, PD))))
  Equal.trans(Nat, Pk.lenn(BL.app(pre, T.xmember_bytes(name, data))), Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.app(pre, T.xmember_bytes(name, data)), BL.app(BL.app(pre, HB), BL.app(data, PD)), e0),
    Equal.trans(Nat, Pk.lenn(BL.app(BL.app(pre, HB), BL.app(data, PD))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp), e1, Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# The header
# ----------

def XEH(b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hne: {String.eq(name, SNil{}) == False{} : Bool}, +hp: {Ustar.needs_pax(name) == b : Bool},
    +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), U32.to_nat(Ustar.entry_len_if(b, name))), 1n+Pk.lenn(xs)) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, BL.len(data), 48, xoff(b, name, off), False{}} : Ustar.Hdr}:
  match b:
    case False{}:
      UL.read_header(d, hd, h2, xs, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hc, hb, hp)
    case True{}:
      UL.read_pax(d, hd, h2, xs, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hc, hb, hp)

# The next member
# ---------------

# next_off from the member's own header: past its data and padding
def XNO(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +o: U32, +P2: Nat, +hst: {U32.to_nat((o + 512 : U32)) == P2 : Nat}, +sz: U32, +ld: Nat, +hsz: {U32.to_nat(sz) == ld : Nat}, +lp: Nat, +hlp: {U32.to_nat(Ustar.padding(sz)) == lp : Nat}, +hB: {Nat.is_lt(Nat.add(Nat.add(P2, ld), lp), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat(Tar.next_off(o, sz)) == Nat.add(Nat.add(P2, ld), lp) : Nat}:
  +b1 = Arr.V.Lt.mono(Nat.add(P2, ld), lp, Lk.Bd(d), hB)
  +u2 = Lk.uadd(d, h2, (o + 512 : U32), sz, P2, ld, hst, hsz, b1)
  Lk.uadd(d, h2, (o + 512 + sz : U32), Ustar.padding(sz), Nat.add(P2, ld), lp, u2, hlp, hB)

# the next quarter offset
def XQ(+Q: Nat, +L: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +sz: U32, +ld: Nat, +hsz: {U32.to_nat(sz) == ld : Nat}, +lp: Nat, +hlp: {U32.to_nat(Ustar.padding(sz)) == lp : Nat})
    -> {Nat.double(Nat.double(Nat.add(Nat.add(Q, qE(Ustar.needs_pax(name), name)), Pk.q4(Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz))))))) == Nat.add(Nat.add(Nat.add(L, U32.to_nat(Ustar.entry_len(name))), ld), lp) : Nat}:
  +q = qE(Ustar.needs_pax(name), name)
  +E = U32.to_nat(Ustar.entry_len(name))
  +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
  +e1 = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, E), Nt.DDA(Q, q),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(q))), Nat.add(L, Nat.double(Nat.double(q))), Nat.add(L, E), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(q))), Nat.double(Nat.double(Q)), L, hQ), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(q)), E, XQE(Ustar.needs_pax(name), name, hb))))
  +e2 = Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Nat.add(ld, lp), UL.padded(sz), Nt.uaeq(sz, Ustar.padding(sz), ld, lp, hsz, hlp))
  Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Nat.add(Q, q), Pk.q4(Xp)))), Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nt.DDA(Nat.add(Q, q), Pk.q4(Xp)),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Nat.add(Nat.add(Nat.add(L, E), ld), lp),
      Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, q))), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.double(Nat.double(Pk.q4(Xp)))), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Pk.q4(Xp)))), Nat.double(Nat.double(Nat.add(Q, q))), Nat.add(L, E), e1), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, E), z), Nat.double(Nat.double(Pk.q4(Xp))), Nat.add(ld, lp), e2)),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(L, E), ld), lp), Nat.add(Nat.add(L, E), Nat.add(ld, lp)), Arr.C4.Nat.add_assoc(Nat.add(L, E), ld, lp))))

# a member is at least 512 bytes: the fuel left bounds the rest
def XF(+name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +p: Nat, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(BL.app(T.xmember_bytes(name, data), Rt)), Nat.add(512n, Nat.mul(p, 512n))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Rt), Nat.mul(p, 512n)) == True{} : Bool}:
  +MB = T.xmember_bytes(name, data)
  +E = U32.to_nat(Ustar.entry_len(name))
  +lr = Pk.lenn(Rt)
  +lp = Pk.lenn(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data)))))
  +Y = Nat.add(Pk.lenn(data), lp)
  +eM = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Nat.add(Nat.add(0n, E), Pk.lenn(data)), lp), Nat.add(E, Y), XLP([], name, data, hc, hb), Arr.C4.Nat.add_assoc(E, Pk.lenn(data), lp))
  +h1 = Nt.le.trans(512n, E, Pk.lenn(MB), Nt.nlt.le(512n, E, XEL(Ustar.needs_pax(name), name, hb)), Equal.trans(Bool, Nat.is_lt(E, 1n+Pk.lenn(MB)), Nat.is_lt(E, 1n+Nat.add(E, Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Pk.lenn(MB), Nat.add(E, Y), eM), Nt.le.addr(E, Y)))
  +h2 = Nt.add.le.l(512n, Pk.lenn(MB), lr, h1)
  +hf2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n))), Nat.is_lt(Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(512n, Nat.mul(p, 512n))), Nat.add(Pk.lenn(MB), lr), Pk.lenn(BL.app(MB, Rt)), Equal.sym(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(Pk.lenn(MB), lr), Lk.lenn.app(MB, Rt))), hf)
  Nt.lt.addl.inv(512n, lr, Nat.mul(p, 512n), Nt.lelt(Nat.add(512n, lr), Nat.add(Pk.lenn(MB), lr), Nat.add(512n, Nat.mul(p, 512n)), h2, hf2))

# a head is below 10240 bytes (a pax head at most 9726)
def XEU(b: Bool, +name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.entry_len_if(b, name)), 10240n) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +r = Ustar.pax_record(name)
      +nr = Ustar.slen(r, 0)
      +NR = U32.to_nat(nr)
      +PD = U32.to_nat(Ustar.padding(nr))
      +X = Nat.add(Nat.add(1024n, NR), PD)
      +h8 = UL.record_len(name, hb)
      +g1 = Nt.add.le(1024n, NR, 1024n, 8191n, Nt.le.refl(1024n), h8)
      +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9215n, 511n, g1, UL.padding(nr))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), 10240n), Nat.is_lt(X, 10240n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 10240n), U32.to_nat((1024 + nr + Ustar.padding(nr) : U32)), X, EV(name, hb)), Nt.ltB(X, 9726n, 10240n, g2, {==}))
