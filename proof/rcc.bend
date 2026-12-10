# tar c's run as its machine: run_create is its one-step loop at fuel
# 2^64 (fu.bend; core's depth() is 64). Only RC0 unfolds a run; 2^64
# itself is never expanded, every other step matches syntactically.
# (The create half of the old rc.bend; rc.bend keeps the extract side.)
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64
import ./cm.bend as CM
import ./gl.bend as GL
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./fu.bend as FU

def RC0(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +ns: List<&2, String>, +gz: Bool, +level: U32, +th: U32) -> {Tar.run_create_v(W, ns, gz, vb, ot, level, th) == Tar.wc_out(Tar.wc_run(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th)) : List<&2, U32>}:
  {==}

def RC(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +ns: List<&2, String>, +gz: Bool, +level: U32, +th: U32) -> {Tar.run_create_v(W, ns, gz, vb, ot, level, th) == Tar.wc_go(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Tar.run_create_v(W, ns, gz, vb, ot, level, th), Tar.wc_out(Tar.wc_run(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th)), Tar.wc_go(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th),
    RC0(vb, ot, hot, W, ns, gz, level, th),
    Equal.trans(List<&2, U32>, Tar.wc_out(Tar.wc_run(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th)), Tar.wc_out(FU.wst(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th)), Tar.wc_go(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th),
      Equal.cong(Tar.Wt, List<&2, U32>, z => Tar.wc_out(z), Tar.wc_run(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th), FU.wst(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th), FU.WRE(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th, FU.WR(64n, Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th))),
      Equal.sym(List<&2, U32>, Tar.wc_go(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th), Tar.wc_out(FU.wst(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th)), FU.WG(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, vb, ot, level), [], W, th), W, th))))

def PLAIN(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +nb: Nat,
    +hd: {Nat.is_lt(U32.to_nat(PC.dep(th)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(PC.dep(th)), 32n) == True{} : Bool},
    +hk: {PL.plok(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}, +hv: {PL2.plv(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool},
    +hn: {PL.pldone(nb, PC.g0(W), PC.pay(th), W) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool},
    +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 1n+PL.plt(nb, PC.g0(W), PC.pay(th), W)), Arr.C4.Nat.up(64n, 1n)) == True{} : Bool})
    -> {Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th) == T.xarchive(Wo.members(W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th), Tar.wc_go(Arr.C4.Nat.up(64n, 1n), Tar.wc_turn(Tar.create_start(Wo.names(W), False{}, vb, ot, level), [], W, th), W, th), T.xarchive(Wo.members(W)),
    RC(vb, ot, hot, W, Wo.names(W), False{}, level, th),
    PC.PLAINF(vb, ot, hot, W, level, th, nb, Arr.C4.Nat.up(64n, 1n), hd, h2, hk, hv, hn, hW, hf, hok, hs, hF))
