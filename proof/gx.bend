# tar x -z of tar's gzip stream gives the world back. RXF.gz is
# run_extract's body for gz = True at any fuel F; GXW is the exported law,
# at run_extract's fuel 2^32. The way down: wb_go packs the stream (it
# fits: gralha-gzip-frame's law size, td's D4.*), the magic test leaves
# the array as it is, -z decodes and verifies the trailer
# (gralha-gzip-frame's law verified_at at tar's depth: the CRC tar cz
# writes is the archive's Crc32.list, gxk's CRT), and the walk over the
# decoded archive is wk2's GZF.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/tar5.bend as T5
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../core.bend as Tar
import ../world.bend as Wo
import ./sk1.bend as S1
import ./wk1.bend as W1
import ./wk2.bend as W2
import ./aw.bend as Aw
import ./xm.bend as XM
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ./td.bend as TD

# run_extract's body for gz = True, at any fuel F
def RXF.gz(+xv: Bool, F: Nat, +xs: List<&2, U32>) -> List<&2, Tar.Wf>:
  +n = Tar.llen(xs, 0)
  Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), n)}), []))

# the magic test hands back the packed array as it is
def ISM(+t: Arr.D.BT) -> {Gz.is_gzip(Arr.AR.toArr(t)) == (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)) : Array<U32> & Bool}:
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), S1.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), S1.GG(t, 1))
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)), e1, e2)

# tar x -z of a stream Z that fits (hB) and gzip-decodes as run_extract
# decodes it to the bytes A of the world's archive (hG, hA), at any fuel
# F = 2^32
def GXZ(+xv: Bool, +W: List<&2, Tar.Wf>, +Z: List<&2, U32>, +A: List<&2, U32>,
    +hB: {Nat.is_lt(Nat.add(Pk.lenn(Z), 20n), 1n+Lk.Bd(29n)) == True{} : Bool},
    +hV: {Gz.decode_verified(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(Z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(Z, []))), Tar.llen(Z, 0)) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), BL.len(A)} : Gz.Gv},
    +hA: {A == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool},
    +F: Nat, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat})
  -> {RXF.gz(xv, F, Z) == W : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  -M = List<&1, T.Member>
  +n = Tar.llen(Z, 0)
  +D = Words.depth_for(((n >> 2n) + 4 : U32))
  +XS = T.xarchive(Wo.members(W))
  +hd = TD.D4.e(Z, 29n, {==}, hB)
  +h2 = TD.D4.e2(Z, 29n, {==}, hB)
  +hl = TD.D4.lt(Z, 29n, {==}, hB)
  +t = Pk.packr(D, Lk.rev_onto(Z, []))
  +MB = U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)
  +cm = XM.md(W)
  +mu = XM.MU(W)
  +Y = T.xarchive(T5.mup(cm))
  +hAY = Equal.trans(List<&2, U32>, A, XS, Y, hA, Equal.cong(M, List<&2, U32>, z => T.xarchive(z), Wo.members(W), T5.mup(cm), Equal.sym(M, T5.mup(cm), Wo.members(W), mu)))
  +okY = Equal.trans(Bool, T.xmembers_ok(T5.mup(cm)), T.xmembers_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => T.xmembers_ok(z), T5.mup(cm), Wo.members(W), mu), mok)
  +snY = Equal.trans(Bool, W1.nm_ok(T5.mup(cm)), W1.nm_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => W1.nm_ok(z), T5.mup(cm), Wo.members(W), mu), sn)
  +nlY = Equal.trans(Bool, Wo.nl_ok(T5.mup(cm)), Wo.nl_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => Wo.nl_ok(z), T5.mup(cm), Wo.members(W), mu), nl)
  +bigY = Equal.trans(Bool, BL.large(Y), BL.large(XS), True{}, Equal.cong(M, Bool, z => BL.large(T.xarchive(z)), T5.mup(cm), Wo.members(W), mu), big)
  +E = Words.depth_for(((BL.len(Y) >> 2n) + 3 : U32))
  +X1 = Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(Tar.wb_go(Z, Array.new(U32, D, 0), 0), n)}), []))
  +X2 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(Gz.is_gzip(Arr.AR.toArr(t)), n, True{}, True{}, xv), []))
  +X3 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_check(Gz.decode_verified(Arr.AR.toArr(t), n), True{}, xv), []))
  +X4 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), BL.len(A)), True{}, xv), []))
  +X5 = Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(Y, []))), BL.len(Y)), True{}, xv), []))
  +X6 = W1.wfs(T5.mup(cm))
  +X7 = W1.wfs(Wo.members(W))
  +e1 = Equal.cong(Array<U32>, L, a => Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{True{}, True{}, xv}, Tar.AData{(a, n)}), [])), Tar.wb_go(Z, Array.new(U32, D, 0), 0), Arr.AR.toArr(t), Aw.wb.new(D, hd, h2, Z, hl))
  +e2 = Equal.cong(Array<U32> & Bool, L, r => Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(r, n, True{}, True{}, xv), [])), Gz.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), MB), ISM(t))
  +e3 = Equal.cong(Gz.Gv, L, g => Tar.xt_go(F, Tar.xt_turn(Tar.walk_check(g, True{}, xv), [])), Gz.decode_verified(Arr.AR.toArr(t), n), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(A) >> 2n) + 3 : U32)), Lk.rev_onto(A, []))), BL.len(A)}, hV)
  +e4 = Equal.cong(List<&2, U32>, L, l => Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(l) >> 2n) + 3 : U32)), Lk.rev_onto(l, []))), BL.len(l)), True{}, xv), [])), A, Y, hAY)
  +e5 = W2.GZF(xv, cm, E, Lk.OUT.e(Y, bigY), Lk.OUT.e2(Y, bigY), Lk.OUT.room(Y, bigY), okY, snY, nlY, F, hU)
  +e6 = Equal.cong(M, L, z => W1.wfs(z), T5.mup(cm), Wo.members(W), mu)
  Equal.trans(L, X1, X2, W, e1,
    Equal.trans(L, X2, X3, W, e2,
      Equal.trans(L, X3, X4, W, e3,
        Equal.trans(L, X4, X5, W, e4,
          Equal.trans(L, X5, X6, W, e5,
            Equal.trans(L, X6, X7, W, e6, XM.WM(W)))))))

# the batches bs through a Data copy c (stl4's DUP)
def GXC(+xv: Bool, +W: List<&2, Tar.Wf>, +level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>,
    +hc: {crc == Crc32.list(0, T.xarchive(Wo.members(W))) : U32},
    +same: {R.all_bytes(bs) == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +ok: {R.batches_ok(bs) == True{} : Bool},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool})
  -> {RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, crc, bs, BL.len(T.xarchive(Wo.members(W))))) == W : List<&2, Tar.Wf>}:
  match r:
    case (+c, +ec):
      -L = List<&2, Tar.Wf>
      -BL = List<&1, List<&2, U32>>
      +XS = T.xarchive(Wo.members(W))
      +hA = Equal.trans(List<&2, U32>, R.all_bytes(Lk.up(c)), R.all_bytes(bs), XS, Equal.cong(BL, List<&2, U32>, l => R.all_bytes(l), Lk.up(c), bs, ec), same)
      +okc = Equal.trans(Bool, R.batches_ok(Lk.up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), Lk.up(c), bs, ec), ok)
      +bigA = Equal.trans(Bool, BL.large(R.all_bytes(Lk.up(c))), BL.large(XS), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), R.all_bytes(Lk.up(c)), XS, hA), big)
      +hc2 = Equal.trans(U32, crc, Crc32.list(0, XS), Crc32.list(0, R.all_bytes(Lk.up(c))), hc, Equal.cong(List<&2, U32>, U32, x => Crc32.list(0, x), XS, R.all_bytes(Lk.up(c)), Equal.sym(List<&2, U32>, R.all_bytes(Lk.up(c)), XS, hA)))
      +Zc = GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))
      +hB = GzL.size(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), okc, bigA)
      +hV = Equal.trans(Gz.Gv, Gz.decode_verified(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(Zc, 0) >> 2n) + 4 : U32)), Lk.rev_onto(Zc, []))), Tar.llen(Zc, 0)), Gz.decode_verified(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(Zc, 0) >> 2n) + 4 : U32)), Lk.rev_onto(Zc, []))), BL.len(Zc)), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(Lk.up(c))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(Lk.up(c)), []))), BL.len(R.all_bytes(Lk.up(c)))},
        Equal.cong(U32, Gz.Gv, k => Gz.decode_verified(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(Zc, 0) >> 2n) + 4 : U32)), Lk.rev_onto(Zc, []))), k), Tar.llen(Zc, 0), BL.len(Zc), Equal.sym(U32, BL.len(Zc), Tar.llen(Zc, 0), TD.ll.bl(Zc))),
        GzL.verified_at(level, Lk.up(c), okc, bigA, Words.depth_for(((Tar.llen(Zc, 0) >> 2n) + 4 : U32)), TD.D4.e2(Zc, 29n, {==}, hB), TD.D4.m(Zc, 29n, {==}, hB)))
      +g = GXZ(xv, W, Zc, R.all_bytes(Lk.up(c)), hB, hV, hA, mok, big, sn, nl, Arr.C4.Nat.up(32n, 1n), {==})
      +e0 = Equal.cong(U32, L, k => RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, k, bs, BL.len(XS))), crc, Crc32.list(0, R.all_bytes(Lk.up(c))), hc2)
      +e1 = Equal.cong(BL, L, l => RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), l, BL.len(XS))), bs, Lk.up(c), Equal.sym(BL, Lk.up(c), bs, ec))
      +e2 = Equal.cong(List<&2, U32>, L, l => RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(l))), XS, R.all_bytes(Lk.up(c)), Equal.sym(List<&2, U32>, R.all_bytes(Lk.up(c)), XS, hA))
      Equal.trans(L, RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, crc, bs, BL.len(XS))), RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), bs, BL.len(XS))), W, e0,
        Equal.trans(L, RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), bs, BL.len(XS))), RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(XS))), W, e1,
          Equal.trans(L, RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(XS))), RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), W, e2, g)))

# Exported: tar x -z of tar's gzip stream gives the world back. For any
# level and crc and batches bs whose bytes are the world's archive
# (batches_ok, the members well formed, the archive at most 2^30 bytes),
# run_extract's body at its fuel, over gz_stream(level, crc, bs, len), is W
def GXW(+xv: Bool, +W: List<&2, Tar.Wf>, +level: U32, +crc: U32, bs: List<&1, List<&2, U32>>,
    +hc: {crc == Crc32.list(0, T.xarchive(Wo.members(W))) : U32},
    +same: {R.all_bytes(bs) == T.xarchive(Wo.members(W)) : List<&2, U32>},
    +ok: {R.batches_ok(bs) == True{} : Bool},
    +mok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool},
    +big: {BL.large(T.xarchive(Wo.members(W))) == True{} : Bool},
    +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool},
    +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool})
  -> {RXF.gz(xv, Arr.C4.Nat.up(32n, 1n), GR.gz_stream(level, crc, bs, BL.len(T.xarchive(Wo.members(W))))) == W : List<&2, Tar.Wf>}:
  GXC(xv, W, level, crc, bs, Lk.DUP(bs), hc, same, ok, mok, big, sn, nl)
