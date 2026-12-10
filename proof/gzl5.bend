# tar cz's create loop, part 5: the batches in the model's terms. The
# payloads put together are the stream from the batch's state on (ALLB);
# the size the trailer gets counts them mod 2^32 (TOT: U32.from_nat of
# the count, gzip-frame's gsy CNT); and they are batches the gzip law
# conforms_u64 covers (FIT: Bt.batches_fit, NE: at least one).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../core.bend as Tar
import ./fm.bend as M
import ./fs1.bend as F1
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./wk1.bend as W1
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/gzip-frame/proof/gsy.bend as Sy
import ../../bend2-libs/deflate/batches.bend as Bt

# rev_onto onto w cancels
def rcan2(+X: List<&2, U32>, +Y: List<&2, U32>, +w: List<&2, U32>, +e: {Lk.rev_onto(X, w) == Lk.rev_onto(Y, w) : List<&2, U32>}) -> {X == Y : List<&2, U32>}:
  -L = List<&2, U32>
  +e1 = Equal.trans(L, Lk.rev_onto(w, BL.app(X, [])), Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(w, BL.app(Y, [])),
    Equal.sym(L, Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(w, BL.app(X, [])), W1.roro(X, w, [])),
    Equal.trans(L, Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(Lk.rev_onto(Y, w), []), Lk.rev_onto(w, BL.app(Y, [])),
      Equal.cong(L, L, z => Lk.rev_onto(z, []), Lk.rev_onto(X, w), Lk.rev_onto(Y, w), e),
      W1.roro(Y, w, [])))
  +e2 = G1.rcan(w, BL.app(X, []), BL.app(Y, []), e1)
  Equal.trans(L, X, BL.app(X, []), Y, Equal.sym(L, BL.app(X, []), X, Lk.app.nil(X)), Equal.trans(L, BL.app(X, []), BL.app(Y, []), Y, e2, Lk.app.nil(Y)))

# a batch's stream: its payload, then the stream after it
def GSB(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat, +hp: {M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, D) == True{} : Bool})
    -> {M.gs(W, g) == BL.app(G1.pb(g, dc, pay, W), M.gs(W, M.pf.g(G1.fr(g, H, dc, pay, W)))) : List<&2, U32>}:
  -L = List<&2, U32>
  +w = Lk.rev_onto(R.carry(H), [])
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +G = M.gs(W, M.pf.g(r))
  +e1 = F1.ST(16384n, True{}, g, w, dc, (dc + pay : U32), W, D, hp)
  +e2 = Equal.cong(L, L, z => Lk.rev_onto(G, z), M.pf.acc(r), Lk.rev_onto(b, w), G1.FA(g, H, dc, pay, W))
  +e3 = Equal.sym(L, Lk.rev_onto(BL.app(b, G), w), Lk.rev_onto(G, Lk.rev_onto(b, w)), GZM.ROA(b, G, w))
  rcan2(M.gs(W, g), BL.app(b, G), w, Equal.trans(L, Lk.rev_onto(M.gs(W, g), w), Lk.rev_onto(G, M.pf.acc(r)), Lk.rev_onto(BL.app(b, G), w), e1, Equal.trans(L, Lk.rev_onto(G, M.pf.acc(r)), Lk.rev_onto(G, Lk.rev_onto(b, w)), Lk.rev_onto(BL.app(b, G), w), e2, e3)))

# The payloads are the stream
# ---------------------------

def ALLB(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {R.all_bytes(G2.bsF(nb, g, H, dc, pay, W)) == M.gs(W, g) : List<&2, U32>}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({R.all_bytes(G2.bsF(0n, g, H, dc, pay, W)) == M.gs(W, g) : List<&2, U32>}, hk)
    case 1n+(+n), True{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +hg = PL2.ornt(d, PL2.gdn(g1), eb, G2.bf.c14(r, b, H, dc, k, D, B23, P24, B29, hb))
      +X0 = R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})
      +X1 = R.cat_bytes(b, [])
      +X2 = BL.app(b, [])
      +X3 = BL.app(b, M.gs(W, g1))
      +X4 = M.gs(W, g)
      +e1 = Equal.cong(Bool, L, z => R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, True{}, eb)
      +e2 = G1.capp(b, [])
      +e3 = Equal.cong(L, L, z => BL.app(b, z), [], M.gs(W, g1), Equal.sym(L, M.gs(W, g1), [], PL2.GDN(W, g1, hg)))
      +e4 = Equal.sym(L, M.gs(W, g), BL.app(b, M.gs(W, g1)), GSB(g, H, dc, pay, W, D, G2.ok.pk(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)))
      Equal.trans(L, X0, X1, X4, e1, Equal.trans(L, X1, X2, X4, e2, Equal.trans(L, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = ALLB(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +X0 = R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})
      +X1 = R.cat_bytes(b, A1)
      +X2 = BL.app(b, A1)
      +X3 = BL.app(b, M.gs(W, g1))
      +X4 = M.gs(W, g)
      +e1 = Equal.cong(Bool, L, z => R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, False{}, eb)
      +e2 = G1.capp(b, A1)
      +e3 = Equal.cong(L, L, z => BL.app(b, z), A1, M.gs(W, g1), ih)
      +e4 = Equal.sym(L, M.gs(W, g), BL.app(b, M.gs(W, g1)), GSB(g, H, dc, pay, W, D, G2.ok.pk(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)))
      Equal.trans(L, X0, X1, X4, e1, Equal.trans(L, X1, X2, X4, e2, Equal.trans(L, X2, X3, X4, e3, e4)))

# The size
# --------

# the last payload
def LN1(+H: List<&2, U32>, +b: List<&2, U32>) -> {Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, []))) == Nat.add(Pk.lenn(H), Pk.lenn(b)) : Nat}:
  -L = List<&2, U32>
  Equal.cong(L, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(z)), R.cat_bytes(b, []), b, Equal.trans(L, R.cat_bytes(b, []), BL.app(b, []), b, G1.capp(b, []), Lk.app.nil(b)))

# the history's length after a payload
def LH(+H: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(R.push_bytes(b, H)) == Nat.add(Pk.lenn(b), Pk.lenn(H)) : Nat}:
  Equal.trans(Nat, Pk.lenn(R.push_bytes(b, H)), Pk.lenn(Lk.rev_onto(b, H)), Nat.add(Pk.lenn(b), Pk.lenn(H)), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), R.push_bytes(b, H), Lk.rev_onto(b, H), GZM.PB(b, H)), GZM.lro(b, H))

# a payload, then the rest
def LNX(+H: List<&2, U32>, +b: List<&2, U32>, +A: List<&2, U32>) -> {Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, A))) == Nat.add(Pk.lenn(R.push_bytes(b, H)), Pk.lenn(A)) : Nat}:
  -L = List<&2, U32>
  +h = Pk.lenn(H)
  +l = Pk.lenn(b)
  +x = Pk.lenn(A)
  +e1 = Equal.cong(L, Nat, z => Nat.add(h, Pk.lenn(z)), R.cat_bytes(b, A), BL.app(b, A), G1.capp(b, A))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(h, z), Pk.lenn(BL.app(b, A)), Nat.add(l, x), G1.lnapp(b, A))
  +e3 = Equal.sym(Nat, Nat.add(Nat.add(h, l), x), Nat.add(h, Nat.add(l, x)), Arr.C4.Nat.add_assoc(h, l, x))
  +e4 = Equal.cong(Nat, Nat, z => Nat.add(z, x), Nat.add(h, l), Nat.add(l, h), Arr.C4.Nat.add_comm(h, l))
  +e5 = Equal.cong(Nat, Nat, z => Nat.add(z, x), Nat.add(l, h), Pk.lenn(R.push_bytes(b, H)), Equal.sym(Nat, Pk.lenn(R.push_bytes(b, H)), Nat.add(l, h), LH(H, b)))
  Equal.trans(Nat, Nat.add(h, Pk.lenn(R.cat_bytes(b, A))), Nat.add(h, Pk.lenn(BL.app(b, A))), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e1,
    Equal.trans(Nat, Nat.add(h, Pk.lenn(BL.app(b, A))), Nat.add(h, Nat.add(l, x)), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e2,
      Equal.trans(Nat, Nat.add(h, Nat.add(l, x)), Nat.add(Nat.add(h, l), x), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e3,
        Equal.trans(Nat, Nat.add(Nat.add(h, l), x), Nat.add(Nat.add(l, h), x), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e4, e5))))

# the size after a batch
def TT1(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +total: U32, +k: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat,+B23: Nat, +P24: Nat, +B29: Nat,
    +e0: {total == U32.from_nat(Pk.lenn(H)) : U32}, +hb: {G2.bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, D, B23, P24, B29) == True{} : Bool})
    -> {(total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32) == U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(G1.pb(g, dc, pay, W)))) : U32}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +n = (M.pf.pos(r) - dc : U32)
  +ep = Equal.trans(Nat, U32.to_nat(n), U32.to_nat(BL.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, z => U32.to_nat(z), n, BL.len(b), G2.st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb)), Pk.eq.true(U32.to_nat(BL.len(b)), Pk.lenn(b), G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)))
  %Equal.sym(U32, total, U32.from_nat(Pk.lenn(H)), e0) : {(_ + n : U32) == U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(b))) : U32}
  Equal.trans(U32, (U32.from_nat(Pk.lenn(H)) + n : U32), U32.from_nat(Nat.add(Pk.lenn(H), U32.to_nat(n))), U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(b))), Sy.CNT.r(Pk.lenn(H), n),
    Equal.cong(Nat, U32, z => U32.from_nat(Nat.add(Pk.lenn(H), z)), U32.to_nat(n), Pk.lenn(b), ep))

def TOT(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +total: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat,
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +e0: {total == U32.from_nat(Pk.lenn(H)) : U32}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {G2.totF(nb, g, H, dc, total, pay, W) == U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(nb, g, H, dc, pay, W))))) : U32}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({G2.totF(0n, g, H, dc, total, pay, W) == U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(0n, g, H, dc, pay, W))))) : U32}, hk)
    case 1n+(+n), True{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +TT = (total + (M.pf.pos(r) - dc : U32) : U32)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +X0 = G2.pick_u(d, TT, G2.totF(n, g1, H1, 32768, TT, pay, W))
      +X2 = Nat.add(Pk.lenn(H), Pk.lenn(b))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, [])))
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, TT, G2.totF(n, g1, H1, 32768, TT, pay, W)), d, True{}, eb)
      +e2 = TT1(g, H, dc, total, k, pay, W, D, B23, P24, B29, e0, hb)
      +e3 = Equal.sym(Nat, X3, X2, LN1(H, b))
      +e4 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), True{}, d, Equal.sym(Bool, d, True{}, eb))
      +e5 = Equal.cong(Nat, U32, z => U32.from_nat(z), X2, X4, Equal.trans(Nat, X2, X3, X4, e3, e4))
      Equal.trans(U32, X0, TT, U32.from_nat(X4), e1, Equal.trans(U32, TT, U32.from_nat(X2), U32.from_nat(X4), e2, e5))
    case 1n+(+n), False{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +TT = (total + (M.pf.pos(r) - dc : U32) : U32)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +en = Equal.trans(Nat, Nat.add(Pk.lenn(H), Pk.lenn(b)), Nat.add(Pk.lenn(b), Pk.lenn(H)), Pk.lenn(H1), Arr.C4.Nat.add_comm(Pk.lenn(H), Pk.lenn(b)), Equal.sym(Nat, Pk.lenn(H1), Nat.add(Pk.lenn(b), Pk.lenn(H)), LH(H, b)))
      +e0n = Equal.trans(U32, TT, U32.from_nat(Nat.add(Pk.lenn(H), Pk.lenn(b))), U32.from_nat(Pk.lenn(H1)), TT1(g, H, dc, total, k, pay, W, D, B23, P24, B29, e0, hb),
        Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(Pk.lenn(H), Pk.lenn(b)), Pk.lenn(H1), en))
      +ih = TOT(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, TT, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, e0n, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +X0 = G2.pick_u(d, TT, G2.totF(n, g1, H1, 32768, TT, pay, W))
      +X1 = G2.totF(n, g1, H1, 32768, TT, pay, W)
      +X2 = Nat.add(Pk.lenn(H1), Pk.lenn(A1))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, A1)))
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, TT, G2.totF(n, g1, H1, 32768, TT, pay, W)), d, False{}, eb)
      +e3 = Equal.sym(Nat, X3, X2, LNX(H, b, A1))
      +e4 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), False{}, d, Equal.sym(Bool, d, False{}, eb))
      +e5 = Equal.cong(Nat, U32, z => U32.from_nat(z), X2, X4, Equal.trans(Nat, X2, X3, X4, e3, e4))
      Equal.trans(U32, X0, X1, U32.from_nat(X4), e1, Equal.trans(U32, X1, U32.from_nat(X2), U32.from_nat(X4), ih, e5))

# The batches are the law's
# -------------------------

# the last batch: it fits
def fitt(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat,
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == True{} : Bool}, +hk: {G2.gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {Bt.batches_fit(G2.bsF(1n+n, g, H, dc, pay, W)) == True{} : Bool}:
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +d = M.pf.done(r)
  +g1 = M.pf.g(r)
  +H1 = R.push_bytes(b, H)
  +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
  +c8 = G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)
  +c11 = G2.bf.c11(r, b, H, dc, k, D, B23, P24, B29, hb)
  +hh = G1.tt(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), True{}, G1.tt(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), c8, c11), {==})
  Equal.trans(Bool, Bt.batches_fit(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))}), Bt.batches_fit(Con{b, []}), True{},
    Equal.cong(Bool, Bool, z => Bt.batches_fit(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, True{}, eb),
    hh)

def FIT(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat,
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {Bt.batches_fit(G2.bsF(nb, g, H, dc, pay, W)) == True{} : Bool}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({Bt.batches_fit(G2.bsF(0n, g, H, dc, pay, W)) == True{} : Bool}, hk)
    case 1n+(+n), True{}:
      fitt(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk)
    case 1n+(+n), False{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +ih = FIT(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +c8 = G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)
      +c11 = G2.bf.c11(r, b, H, dc, k, D, B23, P24, B29, hb)
      +ha = G1.tt(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(G2.bsF(n, g1, H1, 32768, pay, W)), G1.tt(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), c8, c11), ih)
      Equal.trans(Bool, Bt.batches_fit(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))}), Bt.batches_fit(Con{b, G2.bsF(n, g1, H1, 32768, pay, W)}), True{},
        Equal.cong(Bool, Bool, z => Bt.batches_fit(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, False{}, eb),
        ha)

# at least one batch
def NE(nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat,
    +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {Nat.is_lt(0n, Bt.batch_count(G2.bsF(nb, g, H, dc, pay, W))) == True{} : Bool}:
  match nb:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Bt.batch_count(G2.bsF(0n, g, H, dc, pay, W))) == True{} : Bool}, hk)
    case 1n+n:
      {==}
