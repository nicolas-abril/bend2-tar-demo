# tar x on damaged gzip'd input dies (tar_gz_bad). The run's first two
# steps (the size, the first window) bring it to gb2's invariant (gb4's
# STA); gb3's IXD keeps it over the 2^88 steps of the run (fu's XR), which
# stops (sf's TOTAL); a stopped run with the invariant died unless the
# drive stopped at RDone (gb3's XDIED), and on damaged input it does not
# (gb4's NOFIN, from gzip-frame's law source_rejected). The magic test:
# gz, or the input starts with gzip's magic, which the first window shows
# (mgw's MTW).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ./fu.bend as Fu
import ./ap.bend as AP
import ./sf.bend as Sf
import ./gb2.bend as G2
import ./gb3.bend as G3
import ./gb4.bend as G4
import ./mgw.bend as Mg
import ../world.bend as Wo

# the invariant carried along an equation
def XIT(-t1: Tar.Xt, -t2: Tar.Xt, +z: List<&2, U32>, -a0: Array<U32>, e: {t1 == t2 : Tar.Xt}, h: G2.xi(t2, z, a0)) -> G2.xi(t1, z, a0):
  %Equal.sym(Tar.Xt, t1, t2, e) : G2.xi(_, z, a0)
  h

# a run that is N steps from E, with the invariant at E, died
def GZG(+N: Nat, +z: List<&2, U32>, +gz: Bool, -a0: Array<U32>, -E: Tar.Xt, ee: {Tar.extract_run(z, gz) == Fu.xst(N, E) : Tar.Xt}, d: G3.XD(E, z, a0), hr: @d: G2.DN(z, a0) -> Empty) -> {Tar.extract_died(z, gz) == True{} : Bool}:
  match d:
    case (y, c):
      match c:
        case (h, hx):
          +eY = Equal.trans(Tar.Xt, Tar.extract_run(z, gz), Fu.xst(N, E), Fu.xst(N, y), ee, Equal.cong(Tar.Xt, Tar.Xt, u => Fu.xst(N, u), E, y, h))
          G3.XDIED(Tar.extract_run(z, gz), z, a0, XIT(Tar.extract_run(z, gz), Fu.xst(N, y), z, a0, eY, G3.IXD(N, y, z, a0, hx)), Sf.TOTAL(z, gz), hr)

# 1 < 2^(1+k)
def P1(+k: Nat) -> {Nat.is_lt(1n, Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  Nt.lt.s.dbl(1n, Arr.C4.Nat.up(k, 1n), Sf.POS(k), Sf.POS(k))

# a number above 1 is 2 + r
def SUC2(Y: Nat, +hY: {Nat.is_lt(1n, Y) == True{} : Bool}) -> Sigma<&1, &1, Nat, r => {Y == 2n+r : Nat}>:
  match Y:
    case 0n:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, r => {0n == 2n+r : Nat}>, hY)
    case 1n+Y1:
      match Y1:
        case 0n:
          Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, r => {1n == 2n+r : Nat}>, hY)
        case 1n+r:
          (r, {==})

def t0(+z: List<&2, U32>, +gz: Bool) -> Tar.Xt:
  Tar.xt_turn_w(Tar.x_start(gz, True{}, False{}, "in"), [], [Tar.Wf{"in", z}])

# the run is 2^88 - 2 steps after its first two
def GZ2(+z: List<&2, U32>, +gz: Bool, -a0: Array<U32>, s: Sigma<&1, &1, Nat, r => {Arr.C4.Nat.up(88n, 1n) == 2n+r : Nat}>, d: G3.XD(Tar.xt_run(0n, Tar.xt_run(0n, t0(z, gz))), z, a0), hr: @d: G2.DN(z, a0) -> Empty) -> {Tar.extract_died(z, gz) == True{} : Bool}:
  match s:
    case (+r, +e):
      +ee = Equal.trans(Tar.Xt, Tar.xt_run(88n, t0(z, gz)), Fu.xst(Arr.C4.Nat.up(88n, 1n), t0(z, gz)), Fu.xst(2n+r, t0(z, gz)), Fu.XRE(88n, t0(z, gz), Fu.XR(88n, t0(z, gz))), Equal.cong(Nat, Tar.Xt, k => Fu.xst(k, t0(z, gz)), Arr.C4.Nat.up(88n, 1n), 2n+r, e))
      GZG(r, z, gz, a0, Tar.xt_run(0n, Tar.xt_run(0n, t0(z, gz))), ee, d, hr)

# the first window's bytes
def DZ(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, U64.to_nat(U64.zero())) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def HB(+z: List<&2, U32>, +K: U32) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), Array.new(U32, 18n, 0), 0) == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}:
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), AP.WBP(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Equal.cong(List<&2, U32>, Array<U32>, xs => Dr.put_bytes(List.take(&2, U32, xs, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, z, U64.to_nat(U64.zero())), z, DZ(z)))

# the run's first two steps reach the invariant
def XDB(+z: List<&2, U32>, +gz: Bool, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hm: {Bool.or(gz, G4.mg(Gzip.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)))) == True{} : Bool}) -> G3.XD(Tar.xt_run(0n, Tar.xt_run(0n, t0(z, gz))), z, Array.new(U32, 18n, 0)):
  G4.STA(gz, z, U64.clamp(Tar.fsize(z), Tar.wcap()), Tar.fsize(z), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0), WB.MIR(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), hm, HB(z, U64.clamp(Tar.fsize(z), Tar.wcap())), G4.KD(z, U64.up(64n, 1n), {==}, hz), G4.FSN(z, U64.up(64n, 1n), {==}, hz))

# the drive's start is d0's at the run's own array
def HA(+z: List<&2, U32>) -> G4.HAT(z, Array.new(U32, 18n, 0)):
  f => ss => G4.HAD(z, 18n, f, ss)

# damaged input: the drive never stops at RDone
def NO(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, d: G2.DN(z, Array.new(U32, 18n, 0))) -> Empty:
  G4.NOFIN(z, out, v, isb, hz, ho, Array.new(U32, 18n, 0), HA(z), Arr.AR.P2(20n), {==}, d)

# tar x of damaged input, given the magic test of its first window, dies
def GZM(+z: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +hm: {Bool.or(gz, G4.mg(Gzip.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)))) == True{} : Bool}) -> {Tar.extract_died(z, gz) == True{} : Bool}:
  GZ2(z, gz, Array.new(U32, 18n, 0), SUC2(Arr.C4.Nat.up(88n, 1n), P1(87n)), XDB(z, gz, hz, hm), d => NO(z, out, v, isb, hz, ho, d))

# gz_in's test: gz, or the input's magic, which the first window shows
def MAG(+z: List<&2, U32>, gz: Bool, +gin: {Wo.gz_in(z, gz) == True{} : Bool}) -> {Bool.or(gz, G4.mg(Gzip.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)))) == True{} : Bool}:
  match gz:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Array<U32> & Bool, Bool, r => G4.mg(r), Gzip.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), Array.new(U32, 18n, 0), 0)), (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(U64.clamp(Tar.fsize(z), Tar.wcap()))), []))), True{}), Mg.MTW(z, gin))

# tar_gz_bad (gzip-frame's source_rejected, through gb4's NB)
def GZB(+z: List<&2, U32>, gz: Bool, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +gin: {Wo.gz_in(z, gz) == True{} : Bool}) -> {Tar.extract_died(z, gz) == True{} : Bool}:
  match gz:
    case True{}:
      GZM(z, True{}, out, v, isb, hz, ho, MAG(z, True{}, gin))
    case False{}:
      GZM(z, False{}, out, v, isb, hz, ho, MAG(z, False{}, gin))
