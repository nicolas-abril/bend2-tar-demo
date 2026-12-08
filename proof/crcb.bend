# C, batch by batch: a batch's CRC is Crc32.list of its bytes (BCV:
# gralha-crc32's laws keeps, fast and segment), and the CRC of an append
# is the CRC of its second part after the first's (law append), so the
# CRC carried across tar cz's batches as prior is the CRC of all their
# bytes (CF).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/crc32/LAWS.bend as CrcL
import ../../bend2-libs/crc32/PROOF.bend as CrcP
import ../core.bend as Tar
import ./fm.bend as M
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzb.bend as GB
import ../../bend2-libs/byte-words/lists.bend as BL

# The lists
# ---------

def APL(xs: List<&2, U32>, +ys: List<&2, U32>) -> {T.app(xs, ys) == List.append(&2, U32, xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, T.app(t, ys), List.append(&2, U32, t, ys), APL(t, ys))

# a word-aligned position's 30 high bits
def tl2(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      match w:
        case WCon{a, w1}:
          match w1:
            case WCon{b, t}:
              t

# A batch
# -------

# a batch's CRC, from a word-aligned start: Crc32.list of its payload
def BCV(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +hb: {G2.bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29) == True{} : Bool})
    -> {GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc) == Crc32.list(crc, G1.pb(g, dc, pay, W)) : U32}:
  -LU = List<&2, U32>
  -AU = Array<U32> & U32
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +w = Lk.rev_onto(R.carry(H), [])
  +a = M.pf.acc(r)
  +pos = M.pf.pos(r)
  +n = (pos - dc : U32)
  +ra = Lk.rev_onto(b, w)
  +FA = G1.FA(g, H, dc, pay, W)
  +ep = Equal.trans(Nat, U32.to_nat(n), U32.to_nat(BL.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, z => U32.to_nat(z), n, BL.len(b), G2.st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb)), Pk.eq.true(U32.to_nat(BL.len(b)), Pk.lenn(b), G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)))
  +e7 = Pk.eq.true(U32.to_nat(dc), Pk.lenn(w), G2.bf.c7(r, b, H, dc, k, D, B23, P24, B29, hb))
  +hjS = Equal.trans(Nat, U32.to_nat(U32{WCon{False{}, WCon{False{}, u}}}), U32.to_nat(dc), Pk.lenn(w), Equal.cong(U32, Nat, z => U32.to_nat(z), U32{WCon{False{}, WCon{False{}, u}}}, dc, Equal.sym(U32, dc, U32{WCon{False{}, WCon{False{}, u}}}, hu)), e7)
  +c2 = G2.bf.c2(r, b, H, dc, k, D, B23, P24, B29, hb)
  +ela = Equal.cong(LU, Nat, z => Pk.lenn(z), a, ra, FA)
  +eLa = Equal.trans(Nat, Pk.lenn(a), Pk.lenn(ra), Nat.add(Pk.lenn(w), Pk.lenn(b)), ela, Equal.trans(Nat, Pk.lenn(ra), Nat.add(Pk.lenn(b), Pk.lenn(w)), Nat.add(Pk.lenn(w), Pk.lenn(b)), GZM.lro(b, w), Arr.C4.Nat.add_comm(Pk.lenn(b), Pk.lenn(w))))
  +hbB = Arr.BP.le.lt.trans(Nat.add(Pk.lenn(w), Pk.lenn(b)), Nat.add(Pk.lenn(a), 16n), Lk.Bd(D),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Pk.lenn(a), Nat.add(Pk.lenn(w), Pk.lenn(b)), eLa),
      DM.nlt_add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n)), c2)
  -X0 = Pair.snd(Array<U32>, U32, Crc32.fast(Arr.AR.toArr(Pk.packr(D, a)), dc, n, crc))
  -X1 = Pair.snd(Array<U32>, U32, Crc32.fast(Arr.AR.toArr(Pk.packr(D, ra)), dc, n, crc))
  -X2 = Pair.snd(Array<U32>, U32, Crc32.fast(Arr.AR.toArr(Pk.packr(D, ra)), U32{WCon{False{}, WCon{False{}, u}}}, n, crc))
  -X3 = Pair.snd(Array<U32>, U32, Crc32.pure(Arr.AR.toArr(Pk.packr(D, ra)), U32{WCon{False{}, WCon{False{}, u}}}, n, crc))
  -X4 = Pair.snd(Array<U32>, U32, (Arr.AR.toArr(Pk.packr(D, ra)), Crc32.list(crc, b)))
  -X5 = Crc32.list(crc, b)
  +e1 = Equal.cong(LU, U32, z => Pair.snd(Array<U32>, U32, Crc32.fast(Arr.AR.toArr(Pk.packr(D, z)), dc, n, crc)), a, ra, FA)
  +e2 = Equal.cong(U32, U32, z => Pair.snd(Array<U32>, U32, Crc32.fast(Arr.AR.toArr(Pk.packr(D, ra)), z, n, crc)), dc, U32{WCon{False{}, WCon{False{}, u}}}, hu)
  +e3 = Equal.cong(AU, U32, z => Pair.snd(Array<U32>, U32, z), Crc32.fast(Arr.AR.toArr(Pk.packr(D, ra)), U32{WCon{False{}, WCon{False{}, u}}}, n, crc), Crc32.pure(Arr.AR.toArr(Pk.packr(D, ra)), U32{WCon{False{}, WCon{False{}, u}}}, n, crc), CrcL.fast(Arr.AR.toArr(Pk.packr(D, ra)), u, n, crc))
  +e4 = Equal.cong(AU, U32, z => Pair.snd(Array<U32>, U32, z), Crc32.pure(Arr.AR.toArr(Pk.packr(D, ra)), U32{WCon{False{}, WCon{False{}, u}}}, n, crc), (Arr.AR.toArr(Pk.packr(D, ra)), Crc32.list(crc, b)), CrcL.segment(D, h2, w, b, hbB, u, hjS, n, ep, crc))
  Equal.trans(U32, X0, X1, X5, e1, Equal.trans(U32, X1, X2, X5, e2, Equal.trans(U32, X2, X3, X5, e3, Equal.trans(U32, X3, X4, X5, e4, {==}))))

# The batches
# -----------

# the CRC carried as prior across the batches is the CRC of all their
# payloads
def CF(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {G2.crcF(nb, g, H, dc, crc, dep, pay, W) == Crc32.list(crc, R.all_bytes(G2.bsF(nb, g, H, dc, pay, W))) : U32}:
  match nb, B:
    case 0n, bb:
      Arr.C1.Bool.clash.ft({G2.crcF(0n, g, H, dc, crc, dep, pay, W) == Crc32.list(crc, R.all_bytes(G2.bsF(0n, g, H, dc, pay, W))) : U32}, hk)
    case 1n+(+n), True{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = Crc32.list(crc, b)
      +X3 = Crc32.list(crc, R.cat_bytes(b, []))
      +X4 = Crc32.list(crc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))}))
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, True{}, eb)
      +e2 = BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb)
      +ecat = Equal.trans(LU, R.cat_bytes(b, []), T.app(b, []), b, G1.capp(b, []), T1.app.nil(b))
      +e3 = Equal.cong(LU, U32, z => Crc32.list(crc, z), b, R.cat_bytes(b, []), Equal.sym(LU, R.cat_bytes(b, []), b, ecat))
      +e4 = Equal.cong(Bool, U32, z => Crc32.list(crc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), True{}, d, Equal.sym(Bool, d, True{}, eb))
      Equal.trans(U32, X0, BC, X4, e1, Equal.trans(U32, BC, X2, X4, e2, Equal.trans(U32, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = CF(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, tl2(32768), {==}, BC, (k + 1 : U32), dep, pay, W, B23, P24, B29, hd, h2, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = Crc32.list(BC, A1)
      +X3 = Crc32.list(Crc32.list(crc, b), A1)
      +X4 = Crc32.list(crc, List.append(&2, U32, b, A1))
      +X5 = Crc32.list(crc, T.app(b, A1))
      +X6 = Crc32.list(crc, R.cat_bytes(b, A1))
      +X7 = Crc32.list(crc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))}))
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, False{}, eb)
      +e3 = Equal.cong(U32, U32, z => Crc32.list(z, A1), BC, Crc32.list(crc, b), BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb))
      +e4 = Equal.sym(U32, X4, X3, CrcL.append(crc, b, A1))
      +e5 = Equal.cong(LU, U32, z => Crc32.list(crc, z), List.append(&2, U32, b, A1), T.app(b, A1), Equal.sym(LU, T.app(b, A1), List.append(&2, U32, b, A1), APL(b, A1)))
      +e6 = Equal.cong(LU, U32, z => Crc32.list(crc, z), T.app(b, A1), R.cat_bytes(b, A1), Equal.sym(LU, R.cat_bytes(b, A1), T.app(b, A1), G1.capp(b, A1)))
      +e7 = Equal.cong(Bool, U32, z => Crc32.list(crc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), False{}, d, Equal.sym(Bool, d, False{}, eb))
      Equal.trans(U32, X0, CN, X7, e1, Equal.trans(U32, CN, X2, X7, ih, Equal.trans(U32, X2, X3, X7, e3, Equal.trans(U32, X3, X4, X7, e4, Equal.trans(U32, X4, X5, X7, e5, Equal.trans(U32, X5, X6, X7, e6, e7))))))

# The decoded archive
# -------------------
