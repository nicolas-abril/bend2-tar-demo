# Laws.tar_real's two halves: run_create and run_extract as their loops at
# fuel 2^32 (rc.bend), then the plain and gzip'd round trips.
import Base
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../core.bend as Tar
import ../world.bend as Wo
import ./pl.bend as PL
import ./rc.bend as RC
import ./rcc.bend as RCC
import ../../bend2-libs/u64/u64.bend as U64
import ./cf.bend as CF
import ./pd.bend as PD
import ./pd4.bend as PD4
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cm.bend as CM
import ./ck.bend as CK
import ./lg.bend as LG
import ./dd.bend as DD
import ./sf.bend as Sf
import ./gl.bend as GL
import ./wk1.bend as W1
import ./pc.bend as PC
import ./gzl2.bend as G2
import ./gzl6.bend as G6
import ./gx.bend as GX
import ./gxk.bend as GK
import ./pg.bend as PG
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/packed.bend as Pk

# tar cf then tar xf
def PLAINX(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th), False{}, xv) == W : List<&2, Tar.Wf>}:
  -L = List<&2, U32>
  +ec = RCC.PLAIN(vb, ot, hot, W, level, th, Arr.AR.P2(44n), CF.hd(th), CF.h2(th), PD.k(W, th, ok), PD.v(W, th, ok), PD.n(W, th, ok), PD4.hW(W, ok), hf, hok, hs, PD.Fv(vb, W, th, ok))
  Equal.trans(List<&2, Tar.Wf>, Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th), False{}, xv), Tar.run_extract_v(T.xarchive(Wo.members(W)), False{}, xv), W,
    Equal.cong(L, List<&2, Tar.Wf>, z => Tar.run_extract_v(z, False{}, xv), Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th), T.xarchive(Wo.members(W)), ec),
    RC.XPW(xv, W, PD4.mo(W, ok), PD4.big(W, ok), PD4.nl(W, ok), sn))

def RXFGz(+xv: Bool, F: Nat, +xs: List<&2, U32>) -> {GX.RXF.gz(xv, F, xs) == Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])) : List<&2, Tar.Wf>}:
  {==}

def RXZ(+xv: Bool, +xs: List<&2, U32>) -> {Tar.run_extract_v(xs, True{}, xv) == GX.RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), xs) : List<&2, Tar.Wf>}:
  Equal.trans(List<&2, Tar.Wf>, Tar.run_extract_v(xs, True{}, xv), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), GX.RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), xs),
    RC.RXG(xv, xs, True{}),
    Equal.sym(List<&2, Tar.Wf>, GX.RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), xs), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), RXFGz(xv, Arr.C4.Nat.up(32n, 1n), xs)))

# tar czf's output: tar c's gzip stream of the world's batches (2^44 of
# them at most), its trailer's size the archive's mod 2^32
def GZC0(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool})
    -> {Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th) == GR.gz_stream(level, G6.crcT(Arr.AR.P2(44n), W, th), G6.bsT(Arr.AR.P2(44n), W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W))))) : List<&2, U32>}:
  -L = List<&2, U32>
  +nb = Arr.AR.P2(44n)
  +F = Arr.C4.Nat.up(64n, 1n)
  +N = U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W))))
  Equal.trans(L, Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), Tar.wc_go(F, Tar.wc_turn(Tar.create_start(Wo.names(W), True{}, vb, ot, level), [], W, th), W, th), GR.gz_stream(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), N),
    RCC.RC(vb, ot, hot, W, Wo.names(W), True{}, level, th),
    G6.GZC(vb, ot, hot, W, level, th, nb, F, PG.k(W, th, ok), PD4.hW(W, ok), hf, hok, hs, PG.Fv(vb, W, th, level, ok)))

# tar czf then tar xzf, given the gzip batches' facts and fuel
def GZX(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +hk: {G2.gzok(4096n, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), True{}, xv) == W : List<&2, Tar.Wf>}:
  -L = List<&2, U32>
  -Wl = List<&2, Tar.Wf>
  +hW = PD4.hW(W, ok)
  +N = BL.len(T.xarchive(Wo.members(W)))
  +cr = G6.crcT(4096n, W, th)
  +ec = Equal.trans(L, Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(Wo.names(W), True{}, vb, ot, level), [], W, th), W, th), GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N),
    RC.RC(vb, ot, hot, W, Wo.names(W), True{}, level, th),
    G6.GZC(vb, ot, hot, W, level, th, 4096n, Arr.C4.Nat.up(32n, 1n), hk, hW, hf, hok, hs, RC.TOUP(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), hF)))
  Equal.trans(Wl, Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), True{}, xv), Tar.run_extract_v(GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N), True{}, xv), W,
    Equal.cong(L, Wl, z => Tar.run_extract_v(z, True{}, xv), Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N), ec),
    Equal.trans(Wl, Tar.run_extract_v(GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N), True{}, xv), GX.RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N)), W,
      RXZ(xv, GR.gz_stream(level, cr, G6.bsT(4096n, W, th), N)),
      GX.GXW(xv, W, level, cr, G6.bsT(4096n, W, th), GK.CRT(W, th, 4096n, hk, hW), G6.GZA(W, th, 4096n, hk, hW), G6.GZB(W, th, 4096n, hk), PD4.mo(W, ok), PD4.big(W, ok), sn, PD4.nl(W, ok))))

# Laws.tar_real: plain or gzip'd
def TR(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th), gz, xv) == W : List<&2, Tar.Wf>}:
  match gz:
    case False{}:
      PLAINX(xv, vb, ot, hot, W, level, th, ok, hf, hok, hs, sn)
    case True{}:
      GZX(xv, vb, ot, hot, W, level, th, ok, hf, hok, hs, sn, PG.k(W, th, ok), PG.Fv(vb, W, th, level, ok))

# tar c's output, plain and gzip'd, is never empty when its check passes
def NEP(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool})
    -> {DD.ne(Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th)) == True{} : Bool}:
  +ec = RCC.PLAIN(vb, ot, hot, W, level, th, Arr.AR.P2(44n), CF.hd(th), CF.h2(th), PD.k(W, th, ok), PD.v(W, th, ok), PD.n(W, th, ok), PD4.hW(W, ok), hf, hok, hs, PD.Fv(vb, W, th, ok))
  Equal.trans(Bool, DD.ne(Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th)), DD.ne(T.xarchive(Wo.members(W))), True{},
    Equal.cong(List<&2, U32>, Bool, z => DD.ne(z), Tar.run_create_v(W, Wo.names(W), False{}, vb, ot, level, th), T.xarchive(Wo.members(W)), ec), DD.AN(Wo.members(W)))

def NEZ(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool})
    -> {DD.ne(Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th)) == True{} : Bool}:
  -L = List<&2, U32>
  +nb = Arr.AR.P2(44n)
  +Z = GR.gz_stream(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W)))))
  Equal.trans(Bool, DD.ne(Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th)), DD.ne(Z), True{},
    Equal.cong(L, Bool, z => DD.ne(z), Tar.run_create_v(W, Wo.names(W), True{}, vb, ot, level, th), Z, GZC0(vb, ot, hot, W, level, th, ok, hf, hok, hs)), DD.GN(level, G6.crcT(nb, W, th), G6.bsT(nb, W, th), U32.from_nat(Pk.lenn(T.xarchive(Wo.members(W))))))

def NE(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}, +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool})
    -> {DD.ne(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th)) == True{} : Bool}:
  match gz:
    case False{}:
      NEP(vb, ot, hot, W, level, th, ok, hf, hok, hs)
    case True{}:
      NEZ(vb, ot, hot, W, level, th, ok, hf, hok, hs)

# From the check
# --------------

def CO.g(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}) -> {Wo.good(Wo.names(W)) == True{} : Bool}:
  Arr.BP.and.l(Wo.good(Wo.names(W)), Tar.room(Wo.total(W, Wo.names(W))), h)

# the total did not pass the cap
def CO.c(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}) -> {U64.lt(Tar.arch_cap(), Wo.total(W, Wo.names(W))) == False{} : Bool}:
  +T = Wo.total(W, Wo.names(W))
  +hr = Arr.BP.and.r(Wo.good(Wo.names(W)), Tar.room(T), h)
  CK.LEC(T, Tar.arch_cap(), Arr.BP.and.l(U64.le(T, Tar.arch_cap()), U64.le(U64.add_u32(T, 1024), Tar.arch_cap()), hr))

def WOK(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}) -> {Wo.world_ok(W) == True{} : Bool}:
  +B = Wo.create_ok(W)
  +nl = Wo.nl_ok(Wo.members(W))
  Sf.amk(Wo.distinct(W), Bool.and(T.xmembers_ok(Wo.members(W)), Bool.and(nl, B)), CK.DG(W, W, CO.g(W, h)),
    Sf.amk(T.xmembers_ok(Wo.members(W)), Bool.and(nl, B), mo, Sf.amk(nl, B, CK.NL(W, W, CO.g(W, h)), h)))

def HOK(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}) -> {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}) == True{} : Bool}:
  Equal.trans(Bool, CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}), Wo.create_ok(W), True{}, CK.BR(W), h)

# the round trip, the check passed
def TRC(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +h: {Wo.create_ok(W) == True{} : Bool}, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th), gz, xv) == W : List<&2, Tar.Wf>}:
  TR(xv, vb, ot, hot, gz, W, level, th, WOK(W, h, mo), CK.AF(W), HOK(W, h), CK.SMG(W, Wo.names(W), CO.c(W, h)), CK.NM(W, W, CO.g(W, h)))

# tar c dies exactly when its check fails
def DEAD(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, b: Bool, +e: {Wo.create_ok(W) == b : Bool})
    -> {Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      DD.KN(Tar.create_run_v(W, Wo.names(W), gz, vb, ot, level, th), NE(vb, ot, hot, gz, W, level, th, WOK(W, e, mo), CK.AF(W), HOK(W, e), CK.SMG(W, Wo.names(W), CO.c(W, e))))
    case False{}:
      DD.DIED(vb, ot, hot, W, Wo.names(W), gz, level, th, CK.AF(W), Equal.trans(Bool, CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}), Wo.create_ok(W), False{}, CK.BR(W), e))

def COMP(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th) == Bool.not(Wo.create_ok(W)) : Bool}:
  DEAD(vb, ot, hot, gz, W, level, th, mo, Wo.create_ok(W), {==})

# a tar c that did not die: tar x gives the world back
def SND(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nd: {Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th) == False{} : Bool}, b: Bool, +e: {Wo.create_ok(W) == b : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th), gz, xv) == W : List<&2, Tar.Wf>}:
  match b:
    case True{}:
      TRC(xv, vb, ot, hot, gz, W, level, th, e, mo)
    case False{}:
      +d = DD.DIED(vb, ot, hot, W, Wo.names(W), gz, level, th, CK.AF(W), Equal.trans(Bool, CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}), Wo.create_ok(W), False{}, CK.BR(W), e))
      Arr.C1.Bool.clash.tf({Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th), gz, xv) == W : List<&2, Tar.Wf>}, Equal.trans(Bool, True{}, Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th), False{}, Equal.sym(Bool, Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th), True{}, d), nd))

def SOUND(+xv: Bool, +vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +mo: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nd: {Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th) == False{} : Bool})
    -> {Tar.run_extract_v(Tar.run_create_v(W, Wo.names(W), gz, vb, ot, level, th), gz, xv) == W : List<&2, Tar.Wf>}:
  SND(xv, vb, ot, hot, gz, W, level, th, mo, nd, Wo.create_ok(W), {==})

# tar c dies on a world that fails its check, with no other condition
def CHECK(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +gz: Bool, +level: U32, +th: U32, +bad: {Wo.create_ok(W) == False{} : Bool})
    -> {Tar.create_died_v(W, Wo.names(W), gz, vb, ot, level, th) == True{} : Bool}:
  DD.DIED(vb, ot, hot, W, Wo.names(W), gz, level, th, CK.AF(W), Equal.trans(Bool, CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], U64.zero(), True{}), Wo.create_ok(W), False{}, CK.BR(W), bad))
