# tar c's plain batches from the world: the batch hypotheses of the plain
# create proof (pc.bend's PLAINF) hold for every world with world_ok, at
# 4096 batches. pd2: arithmetic; pd3: one batch (generic in its starting
# buffer, for gzip's); pd4: the first stream from the world; pd5: n
# batches. The stream is below 2^63 = 2^44 2^19 bytes (the archive is at
# most 2^62) and a batch that is not the last consumes 2^19 of it; the
# run's fuel is 2^64 (rcc.bend).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./fi.bend as I
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./cm.bend as CM
import ./pd2.bend as A
import ./pd4.bend as D
import ./pd5.bend as P5
import ../../bend2-libs/proof-kit/nat.bend as Nt

# 2^44 2^19 = 2^63
def K4L() -> {Nat.mul(Arr.AR.P2(44n), Arr.AR.P2(19n)) == Arr.AR.P2(63n) : Nat}:
  +n = Arr.AR.P2(44n)
  +e1 = Equal.cong(Nat, Nat, z => Nat.mul(n, z), Arr.AR.P2(19n), Arr.C4.Nat.up(19n, 1n), A.p2u(19n))
  +e2 = A.mup(19n, n)
  +e3 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(19n, z), n, Arr.C4.Nat.up(44n, 1n), A.p2u(44n))
  +e4 = Nt.upa(19n, 44n, 1n)
  +e5 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(19n, 44n), 63n, {==})
  +e6 = Equal.sym(Nat, Arr.AR.P2(63n), Arr.C4.Nat.up(63n, 1n), A.p2u(63n))
  Equal.trans(Nat, Nat.mul(n, Arr.AR.P2(19n)), Nat.mul(n, Arr.C4.Nat.up(19n, 1n)), Arr.AR.P2(63n), e1,
    Equal.trans(Nat, Nat.mul(n, Arr.C4.Nat.up(19n, 1n)), Arr.C4.Nat.up(19n, n), Arr.AR.P2(63n), e2,
      Equal.trans(Nat, Arr.C4.Nat.up(19n, n), Arr.C4.Nat.up(19n, Arr.C4.Nat.up(44n, 1n)), Arr.AR.P2(63n), e3,
        Equal.trans(Nat, Arr.C4.Nat.up(19n, Arr.C4.Nat.up(44n, 1n)), Arr.C4.Nat.up(Nat.add(19n, 44n), 1n), Arr.AR.P2(63n), e4,
          Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(19n, 44n), 1n), Arr.C4.Nat.up(63n, 1n), Arr.AR.P2(63n), e5, e6)))))

# 2^44 (16384 + 1) <= 2^62 (the turns of 2^44 batches)
def K5L() -> {Nat.is_lt(Nat.mul(Arr.AR.P2(44n), 1n+16384n), 1n+Arr.AR.P2(1n+61n)) == True{} : Bool}:
  +n = Arr.AR.P2(44n)
  +a1 = I.ltL(Arr.AR.P2(14n), 16384n, Arr.AR.P2(15n), True{}, Pk.eq.true(Arr.AR.P2(14n), 16384n, {==}), Arr.AR.p2.lt(14n, 15n, {==}))
  +a2 = A.ltS(16384n, Arr.C4.Nat.up(15n, 1n), I.ltR(16384n, Arr.AR.P2(15n), Arr.C4.Nat.up(15n, 1n), True{}, A.p2u(15n), a1))
  +a3 = Nt.MR(n, 1n+16384n, Arr.C4.Nat.up(15n, 1n), a2)
  +e = Equal.trans(Nat, Nat.mul(n, Arr.C4.Nat.up(15n, 1n)), Arr.C4.Nat.up(15n, n), Arr.AR.P2(59n), A.mup(15n, n),
    Equal.trans(Nat, Arr.C4.Nat.up(15n, n), Arr.C4.Nat.up(15n, Arr.C4.Nat.up(44n, 1n)), Arr.AR.P2(59n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(15n, z), n, Arr.C4.Nat.up(44n, 1n), A.p2u(44n)),
      Equal.trans(Nat, Arr.C4.Nat.up(15n, Arr.C4.Nat.up(44n, 1n)), Arr.C4.Nat.up(Nat.add(15n, 44n), 1n), Arr.AR.P2(59n), Nt.upa(15n, 44n, 1n),
        Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(15n, 44n), 1n), Arr.C4.Nat.up(59n, 1n), Arr.AR.P2(59n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(15n, 44n), 59n, {==}), Equal.sym(Nat, Arr.AR.P2(59n), Arr.C4.Nat.up(59n, 1n), A.p2u(59n))))))
  +a4 = I.ltR(Nat.mul(n, 1n+16384n), 1n+Nat.mul(n, Arr.C4.Nat.up(15n, 1n)), 1n+Arr.AR.P2(59n), True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(n, Arr.C4.Nat.up(15n, 1n)), Arr.AR.P2(59n), e), a3)
  +a5 = Nt.lt.le1(Arr.AR.P2(59n), Arr.AR.P2(1n+61n), Arr.AR.p2.lt(59n, 1n+61n, {==}))
  Nt.le.trans(Nat.mul(n, 1n+16384n), Arr.AR.P2(59n), Arr.AR.P2(1n+61n), a4, a5)

# 4 2^62 = 2^64
def E64() -> {Nat.double(Nat.double(Arr.AR.P2(1n+61n))) == Arr.C4.Nat.up(64n, 1n) : Nat}:
  +Y = Arr.AR.P2(1n+61n)
  +Yu = Arr.C4.Nat.up(1n+61n, 1n)
  +e1 = Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Y, Yu, A.p2u(1n+61n))
  +e2 = Equal.sym(Nat, Arr.C4.Nat.up(2n, Yu), Nat.double(Nat.double(Yu)), A.up2(Yu))
  +e3 = Nt.upa(2n, 1n+61n, 1n)
  +e4 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(2n, 1n+61n), 64n, {==})
  Equal.trans(Nat, Nat.double(Nat.double(Y)), Nat.double(Nat.double(Yu)), Arr.C4.Nat.up(64n, 1n), e1,
    Equal.trans(Nat, Nat.double(Nat.double(Yu)), Arr.C4.Nat.up(2n, Yu), Arr.C4.Nat.up(64n, 1n), e2,
      Equal.trans(Nat, Arr.C4.Nat.up(2n, Yu), Arr.C4.Nat.up(Nat.add(2n, 1n+61n), 1n), Arr.C4.Nat.up(64n, 1n), e3, e4)))

# 1 < 2^62
def hYL() -> {Nat.is_lt(1n, Arr.AR.P2(1n+61n)) == True{} : Bool}:
  I.ltL(Arr.AR.P2(0n), 1n, Arr.AR.P2(1n+61n), True{}, {==}, Arr.AR.p2.lt(0n, 1n+61n, {==}))

def ALL(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {P5.pall(Arr.AR.P2(44n), PC.g0(W), th, W, 1n+16384n) == True{} : Bool}:
  +hm0 = I.ltR(Pk.lenn(M.gs(W, PC.g0(W))), Arr.AR.P2(63n), Nat.mul(Arr.AR.P2(44n), Arr.AR.P2(19n)), True{}, Equal.sym(Nat, Nat.mul(Arr.AR.P2(44n), Arr.AR.P2(19n)), Arr.AR.P2(63n), K4L()), D.G0(W, ok))
  P5.PLI(Arr.AR.P2(44n), M.pf.done(PL.pr(PC.g0(W), PC.pay(th), W)), PC.g0(W), th, W, 1n+16384n, {==}, Arr.AR.P2(19n), A.PAY(th), A.K3(), {==}, D.gok0(W, ok), D.bs0(W, ok), hm0)

def k(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL.plok(Arr.AR.P2(44n), PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  P5.X.k(Arr.AR.P2(44n), PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

def v(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL2.plv(Arr.AR.P2(44n), PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  P5.X.v(Arr.AR.P2(44n), PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

def n(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL.pldone(Arr.AR.P2(44n), PC.g0(W), PC.pay(th), W) == True{} : Bool}:
  P5.X.n(Arr.AR.P2(44n), PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

# the fuel: the names' turns + requests + 2 < 2^64, verbose or not
def Fv(+vb: Bool, +W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 1n+PL.plt(Arr.AR.P2(44n), PC.g0(W), PC.pay(th), W)), Arr.C4.Nat.up(64n, 1n)) == True{} : Bool}:
  +NL = CM.nlv(vb, Wo.names(W))
  +PT = PL.plt(Arr.AR.P2(44n), PC.g0(W), PC.pay(th), W)
  +Y = Arr.AR.P2(1n+61n)
  +S = Nat.add(NL, 1n+PT)
  +i4 = P5.X.t(Arr.AR.P2(44n), PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))
  +h2 = Nt.le.trans(PT, Nat.mul(Arr.AR.P2(44n), 1n+16384n), Y, i4, K5L())
  +fu = A.FU2(Y, NL, PT, D.NLv(vb, W, ok), h2, hYL())
  +hf = I.ltR(2n+S, Nat.double(Nat.double(Y)), Arr.C4.Nat.up(64n, 1n), True{}, E64(), fu)
  Arr.BP.lt.trans(1n+S, 2n+S, Arr.C4.Nat.up(64n, 1n), Nt.le.refl(1n+S), hf)
