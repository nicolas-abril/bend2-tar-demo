# C, batch by batch: the CRC of a byte list is a fold (gralha-crc32's
# crcp clm, Crc32.list's register fold), so the CRC carried across tar
# cz's batches as prior is the CRC of all their bytes (CF).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../core.bend as Tar
import ../../bend2-libs/crc32/proof/crc.bend as Crc
import ../../bend2-libs/crc32/proof/crcl.bend as L
import ../../bend2-libs/crc32/proof/crcf.bend as F
import ./fm.bend as M
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzb.bend as GB
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/crc32/proof/crcp.bend as Cp

# The fold
# --------

def CLA(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) -> {Cp.clm(c, T.app(xs, ys)) == Cp.clm(Cp.clm(c, xs), ys) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      CLA(t, ys, Crc32.byte(c, U32.and(x, 255)))

def XX(+x: U32) -> {U32.xor(U32.xor(x, 4294967295), 4294967295) == x : U32}:
  Equal.trans(U32, U32.xor(U32.xor(x, 4294967295), 4294967295), U32.xor(x, U32.xor(4294967295, 4294967295)), x, L.u.xa(x, 4294967295, 4294967295), L.u.x0(x))

# Reading a packed list
# ---------------------

# A batch
# -------

# a batch's CRC, from a word-aligned start: the fold over its payload
def BCV(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +hb: {G2.bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29) == True{} : Bool})
    -> {GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc) == U32.xor(Cp.clm(U32.xor(crc, 4294967295), G1.pb(g, dc, pay, W)), 4294967295) : U32}:
  -LU = List<&2, U32>
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +w = Lk.rev_onto(R.carry(H), [])
  +a = M.pf.acc(r)
  +pos = M.pf.pos(r)
  +n = (pos - dc : U32)
  +cc = U32.xor(crc, 4294967295)
  +S = Cp.al(u)
  +ra = Lk.rev_onto(b, w)
  +t1 = Pk.packr(D, ra)
  +FA = G1.FA(g, H, dc, pay, W)
  +ep = Equal.trans(Nat, U32.to_nat(n), U32.to_nat(BL.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, z => U32.to_nat(z), n, BL.len(b), G2.st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb)), Pk.eq.true(U32.to_nat(BL.len(b)), Pk.lenn(b), G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)))
  +e7 = Pk.eq.true(U32.to_nat(dc), Pk.lenn(w), G2.bf.c7(r, b, H, dc, k, D, B23, P24, B29, hb))
  +hjS = Equal.trans(Nat, U32.to_nat(S), U32.to_nat(dc), Pk.lenn(w), Equal.cong(U32, Nat, z => U32.to_nat(z), S, dc, Equal.sym(U32, dc, S, hu)), e7)
  +c2 = G2.bf.c2(r, b, H, dc, k, D, B23, P24, B29, hb)
  +ela = Equal.cong(LU, Nat, z => Pk.lenn(z), a, ra, FA)
  +eLa = Equal.trans(Nat, Pk.lenn(a), Pk.lenn(ra), Nat.add(Pk.lenn(w), Pk.lenn(b)), ela, Equal.trans(Nat, Pk.lenn(ra), Nat.add(Pk.lenn(b), Pk.lenn(w)), Nat.add(Pk.lenn(w), Pk.lenn(b)), GZM.lro(b, w), Arr.C4.Nat.add_comm(Pk.lenn(b), Pk.lenn(w))))
  +hbB = Arr.BP.le.lt.trans(Nat.add(Pk.lenn(w), Pk.lenn(b)), Nat.add(Pk.lenn(a), 16n), Lk.Bd(D),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Pk.lenn(a), Nat.add(Pk.lenn(w), Pk.lenn(b)), eLa),
      DM.nlt_add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n)), c2)
  +hl = Arr.BP.le.lt.trans(Pk.lenn(ra), Nat.add(Pk.lenn(a), 16n), Lk.Bd(D),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Pk.lenn(ra)), Nat.is_lt(Nat.add(Pk.lenn(ra), 16n), Pk.lenn(ra)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), Pk.lenn(ra)), Pk.lenn(a), Pk.lenn(ra), ela),
      DM.nlt_add(Pk.lenn(ra), 16n)), c2)
  +pma = Cp.PMA(Pk.lenn(b), D, hd, h2, b, w, cc, S, 0n, Pk.lenn(w), F.ADD0(Pk.lenn(w)), hjS, hbB, hl)
  Equal.trans(U32, Crc.CV(Pk.packr(D, a), dc, n, crc), Crc.CV(t1, dc, n, crc), U32.xor(Cp.clm(cc, b), 4294967295),
    Equal.cong(LU, U32, z => Crc.CV(Pk.packr(D, z), dc, n, crc), a, ra, FA),
    Equal.trans(U32, Crc.CV(t1, dc, n, crc), Crc.CV(t1, S, n, crc), U32.xor(Cp.clm(cc, b), 4294967295),
      Equal.cong(U32, U32, z => Crc.CV(t1, z, n, crc), dc, S, hu),
      Equal.trans(U32, Crc.CV(t1, S, n, crc), U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t1, Crc.mm(cc, S))), 4294967295), U32.xor(Cp.clm(cc, b), 4294967295),
        F.FASTA(t1, u, n, crc),
        Equal.trans(U32, U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t1, Crc.mm(cc, S))), 4294967295), U32.xor(Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), 4294967295), U32.xor(Cp.clm(cc, b), 4294967295),
          Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t1, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(b), ep),
          Equal.trans(U32, U32.xor(Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), 4294967295), U32.xor(Cp.cl(cc, Cp.sub(b, 0n, Pk.lenn(b))), 4294967295), U32.xor(Cp.clm(cc, b), 4294967295),
            Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), Cp.cl(cc, Cp.sub(b, 0n, Pk.lenn(b))), pma),
            Equal.trans(U32, U32.xor(Cp.cl(cc, Cp.sub(b, 0n, Pk.lenn(b))), 4294967295), U32.xor(Cp.cl(cc, BL.bytes(b)), 4294967295), U32.xor(Cp.clm(cc, b), 4294967295),
              Equal.cong(LU, U32, z => U32.xor(Cp.cl(cc, z), 4294967295), Cp.sub(b, 0n, Pk.lenn(b)), BL.bytes(b), Cp.SUBB(b)),
              Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Cp.cl(cc, BL.bytes(b)), Cp.clm(cc, b), Cp.CLB(b, cc))))))))

# The batches
# -----------

# the CRC carried as prior across the batches is the fold over all their
# payloads
def CF(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {G2.crcF(nb, g, H, dc, crc, dep, pay, W) == U32.xor(Cp.clm(U32.xor(crc, 4294967295), R.all_bytes(G2.bsF(nb, g, H, dc, pay, W))), 4294967295) : U32}:
  match nb, B:
    case 0n, bb:
      Arr.C1.Bool.clash.ft({G2.crcF(0n, g, H, dc, crc, dep, pay, W) == U32.xor(Cp.clm(U32.xor(crc, 4294967295), R.all_bytes(G2.bsF(0n, g, H, dc, pay, W))), 4294967295) : U32}, hk)
    case 1n+(+n), True{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +cc = U32.xor(crc, 4294967295)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = U32.xor(Cp.clm(cc, b), 4294967295)
      +X3 = U32.xor(Cp.clm(cc, R.cat_bytes(b, [])), 4294967295)
      +X4 = U32.xor(Cp.clm(cc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295)
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, True{}, eb)
      +e2 = BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb)
      +ecat = Equal.trans(LU, R.cat_bytes(b, []), T.app(b, []), b, G1.capp(b, []), T1.app.nil(b))
      +e3 = Equal.cong(LU, U32, z => U32.xor(Cp.clm(cc, z), 4294967295), b, R.cat_bytes(b, []), Equal.sym(LU, R.cat_bytes(b, []), b, ecat))
      +e4 = Equal.cong(Bool, U32, z => U32.xor(Cp.clm(cc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295), True{}, d, Equal.sym(Bool, d, True{}, eb))
      Equal.trans(U32, X0, BC, X4, e1, Equal.trans(U32, BC, X2, X4, e2, Equal.trans(U32, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +cc = U32.xor(crc, 4294967295)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = CF(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, Cp.tl2(32768), {==}, BC, (k + 1 : U32), dep, pay, W, B23, P24, B29, hd, h2, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +ebc = Equal.trans(U32, U32.xor(BC, 4294967295), U32.xor(U32.xor(Cp.clm(cc, b), 4294967295), 4294967295), Cp.clm(cc, b),
        Equal.cong(U32, U32, z => U32.xor(z, 4294967295), BC, U32.xor(Cp.clm(cc, b), 4294967295), BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb)),
        XX(Cp.clm(cc, b)))
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = U32.xor(Cp.clm(U32.xor(BC, 4294967295), A1), 4294967295)
      +X3 = U32.xor(Cp.clm(Cp.clm(cc, b), A1), 4294967295)
      +X4 = U32.xor(Cp.clm(cc, T.app(b, A1)), 4294967295)
      +X5 = U32.xor(Cp.clm(cc, R.cat_bytes(b, A1)), 4294967295)
      +X6 = U32.xor(Cp.clm(cc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295)
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, False{}, eb)
      +e3 = Equal.cong(U32, U32, z => U32.xor(Cp.clm(z, A1), 4294967295), U32.xor(BC, 4294967295), Cp.clm(cc, b), ebc)
      +e4 = Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Cp.clm(Cp.clm(cc, b), A1), Cp.clm(cc, T.app(b, A1)), Equal.sym(U32, Cp.clm(cc, T.app(b, A1)), Cp.clm(Cp.clm(cc, b), A1), CLA(b, A1, cc)))
      +e5 = Equal.cong(LU, U32, z => U32.xor(Cp.clm(cc, z), 4294967295), T.app(b, A1), R.cat_bytes(b, A1), Equal.sym(LU, R.cat_bytes(b, A1), T.app(b, A1), G1.capp(b, A1)))
      +e6 = Equal.cong(Bool, U32, z => U32.xor(Cp.clm(cc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295), False{}, d, Equal.sym(Bool, d, False{}, eb))
      Equal.trans(U32, X0, CN, X6, e1, Equal.trans(U32, CN, X2, X6, ih, Equal.trans(U32, X2, X3, X6, e3, Equal.trans(U32, X3, X4, X6, e4, Equal.trans(U32, X4, X5, X6, e5, e6)))))

# The decoded archive
# -------------------
