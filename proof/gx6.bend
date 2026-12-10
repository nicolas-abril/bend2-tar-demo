# tar x -z of good input: a member's data appended from a gzip window
# (dt_go's QAppend: GAPD) and a member's put cut to it (core's cut: GCUT),
# px7's APD and px11's CUT over Y = drop(out, b): the window's bytes from t
# are Y's (gz2's RBW reads them with rb_go), the window's facts are handed
# on unchanged (GWR), the phase goes from 5 (appending, a put pending) to
# 1 + px1's dph.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fs1.bend as F1
import ./gl.bend as GL
import ./rw.bend as RW
import ./sk1.bend as S1
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px6.bend as P6
import ./px7.bend as P7
import ./px11.bend as P11
import ./gz2.bend as GZ2
import ./gx1.bend as GX1
import ./gx2.bend as GX2
import ./gmir.bend as GM

# the potential: a phase c below k, a unit of fuel spent
def GPH(+c: Nat, +k: Nat, +G: Nat, +H: Nat, +p: Nat, +hc: {Nat.is_lt(c, k) == True{} : Bool}, +h: {Nat.is_lt(GX1.gph(G, H, k), 1n+p) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G, H, c), p) == True{} : Bool}:
  Nt.lt.le(GX1.gph(G, H, k), GX1.gph(G, H, c), p, GX2.ADDLT(c, k, P1.q4(Nat.add(Nat.double(G), H)), hc), h)

# the window, rebuilt from its pieces (its array toArr(tr), its path "in")
def GWR(+tr: Arr.D.BT, +d: GM.GsD, +n: U32, +eof: Bool, +out: List<&2, U32>, +z: List<&2, U32>, +b: U32, +G: Nat,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G))
    -> GX1.gwin(Arr.AR.toArr(tr), GM.up(d), n, eof, "in", out, z, b, G):
  ({==}, (tr, ({==}, (hu, (hb0, (hn0, gn))))))

# The append
# ----------

def GAPD.k(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +left: U32, +t: U32, +next: U32, +k: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>, +Z: List<&2, U32>,
    +hZ: {Z == BL.app(BL.zeros(P), T.xarchive(R)) : List<&2, U32>},
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(Dr, Z) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), 1n+p) == True{} : Bool},
    +ha: {Nat.is_lt(U32.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph((left - k : U32), (t + k : U32), n), 4n) == True{} : Bool})
    -> GX1.ggi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  -L = List<&2, U32>
  -Fs = List<&2, Tar.Wf>
  +Y = List.drop(&2, U32, out, U32.to_nat(b))
  +Tt = U32.to_nat(t)
  +Kk = U32.to_nat(k)
  +Nn = U32.to_nat(n)
  +SLc = List.take(&2, U32, List.drop(&2, U32, Y, Tt), Kk)
  +D2 = List.drop(&2, U32, Dr, Kk)
  +hDK = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Dr), Kk), Nat.is_lt(U32.to_nat(left), Kk), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Kk), Pk.lenn(Dr), U32.to_nat(left), h2), ha)
  +eL = P2.LDT(Dr, Kk, hDK)
  +eTK = Arr.BP.U.add(t, k, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))
  +Rm = Nat.sub(Nn, Nat.add(Tt, Kk))
  +M = Nat.add(Nat.add(Tt, Kk), Rm)
  +eNr = Equal.sym(Nat, M, Nn, Arr.V.Sub.back(Nn, Nat.add(Tt, Kk), hb))
  +hw = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, Nn), S1.LA(tr, M, 0n),
    Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, Nn, Equal.sym(Nat, Nn, M, eNr)),
    Equal.trans(L, List.take(&2, U32, Y, Nn), S1.LA(tr, Nn, 0n), S1.LA(tr, M, 0n), GZ2.WLA(tr, n, Y, hu), Equal.cong(Nat, L, z => S1.LA(tr, z, 0n), Nn, M, eNr)))
  +eS = Equal.trans(L, SLc, List.take(&2, U32, BL.app(Dr, Z), Kk), List.take(&2, U32, Dr, Kk), Equal.cong(L, L, l => List.take(&2, U32, l, Kk), List.drop(&2, U32, Y, Tt), BL.app(Dr, Z), h1), RW.TAP(Dr, Kk, Z, hDK))
  +er = GZ2.RBW(tr, Y, Tt, Kk, Rm, hw, [], t, {==}, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))
  +h1n = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat((t + k : U32))), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
    Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK),
    Equal.trans(L, List.drop(&2, U32, Y, Nat.add(Tt, Kk)), List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
      Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), F1.dd(Y, Tt, Kk)),
      Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
        Equal.cong(L, L, z => List.drop(&2, U32, z, Kk), List.drop(&2, U32, Y, Tt), BL.app(Dr, Z), h1),
        Equal.trans(L, List.drop(&2, U32, BL.app(Dr, Z), Kk), BL.app(D2, Z), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))), RW.DAP(Dr, Kk, Z, hDK),
          Equal.cong(L, L, z => BL.app(D2, z), Z, BL.app(BL.zeros(P), T.xarchive(R)), hZ)))))
  +h2n = Equal.trans(Nat, Pk.lenn(D2), Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), U32.to_nat((left - k : U32)),
    Equal.sym(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Pk.lenn(D2), Arr.V.Sub.add(Kk, Pk.lenn(D2))),
    Equal.trans(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Nat.sub(U32.to_nat(left), Kk), U32.to_nat((left - k : U32)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Kk), Nat.add(Kk, Pk.lenn(D2)), U32.to_nat(left), Equal.trans(Nat, Nat.add(Kk, Pk.lenn(D2)), Pk.lenn(Dr), U32.to_nat(left), Equal.sym(Nat, Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL), h2)),
      Equal.sym(Nat, U32.to_nat((left - k : U32)), Nat.sub(U32.to_nat(left), Kk), Arr.BP.U.sub(left, k, ha))))
  +hnt = Equal.trans(Bool, Nat.is_lt(Nn, U32.to_nat((t + k : U32))), Nat.is_lt(Nn, Nat.add(Tt, Kk)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nn, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK), hb)
  +eA = Equal.trans(L, BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, BL.app(SLc, D2)), BL.app(Dp, Dr), Lk.app.assoc(Dp, SLc, D2),
    Equal.cong(L, L, z => BL.app(Dp, z), BL.app(SLc, D2), Dr, Equal.trans(L, BL.app(SLc, D2), BL.app(List.take(&2, U32, Dr, Kk), D2), Dr, Equal.cong(L, L, z => BL.app(z, D2), SLc, List.take(&2, U32, Dr, Kk), eS), P7.TDS(Dr, Kk))))
  +h3n = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(BL.app(Dp, SLc), D2)}, W1.wfs(R)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W,
    Equal.cong(L, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, z}, W1.wfs(R)}), BL.app(BL.app(Dp, SLc), D2), BL.app(Dp, Dr), eA), h3)
  +h5n = Equal.trans(Nat, U32.to_nat(next), Nat.add(Nat.add(Tt, Pk.lenn(Dr)), P), Nat.add(Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)), P), h5,
    Equal.cong(Nat, Nat, z => Nat.add(z, P), Nat.add(Tt, Pk.lenn(Dr)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
      Equal.trans(Nat, Nat.add(Tt, Pk.lenn(Dr)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
        Equal.cong(Nat, Nat, z => Nat.add(Tt, z), Pk.lenn(Dr), Nat.add(Kk, Pk.lenn(D2)), eL),
        Equal.trans(Nat, Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
          Equal.sym(Nat, Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Arr.C4.Nat.add_assoc(Tt, Kk, Pk.lenn(D2))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(D2)), Nat.add(Tt, Kk), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK))))))
  +hFn = GPH(1n+P1.dph((left - k : U32), (t + k : U32), n), 5n, G, H, p, hc, hF)
  +BB = List.reverse(&2, U32, Lk.rev_onto(SLc, []))
  +Cf : List<&2, Tar.Wf> = Con{Tar.Wf{name, Dp}, F0}
  +h0n = Equal.trans(Fs, Tar.xr_app(files, name, BB, Tar.named(name, files)), Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
    Equal.cong(Fs, Fs, z => Tar.xr_app(z, name, BB, Tar.named(name, z)), files, Cf, h0),
    Equal.trans(Fs, Tar.xr_app(Cf, name, BB, Tar.named(name, Cf)), Tar.xr_app(Cf, name, BB, True{}), Con{Tar.Wf{name, BL.app(Dp, SLc)}, F0},
      Equal.cong(Bool, Fs, c => Tar.xr_app(Cf, name, BB, c), Tar.named(name, Cf), True{}, GL.seq(name)),
      Equal.cong(L, Fs, z => Con{Tar.Wf{name, z}, F0}, List.append(&2, U32, Dp, BB), BL.app(Dp, SLc),
        Equal.trans(L, List.append(&2, U32, Dp, BB), List.append(&2, U32, Dp, SLc), BL.app(Dp, SLc), Equal.cong(L, L, z => List.append(&2, U32, Dp, z), BB, SLc, W1.RVD(SLc)), Equal.sym(L, BL.app(Dp, SLc), List.append(&2, U32, Dp, SLc), P7.APL(Dp, SLc))))))
  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}, Tar.xr_append(name, _, files), P1.wz(z)}, out, z, W)
  ({==}, ({==}, (b, (G, (H, (GWR(tr, d, n, eof, out, z, b, G, hu, hb0, hn0, gn), ((BL.app(Dp, SLc), (D2, (P, (R, (F0, (h0n, (h1n, (h2n, (h3n, (h4, (hH, (h5n, (q, hq))))))))))))), hFn)))))))

# R copied (it is linear)
def GAPD.r(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +left: U32, +t: U32, +next: U32, +k: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, -R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), 1n+p) == True{} : Bool},
    +ha: {Nat.is_lt(U32.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph((left - k : U32), (t + k : U32), n), 4n) == True{} : Bool}, r: P6.RDP(R))
    -> GX1.ggi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  match r:
    case (R2, _r0):
      match _r0:
        case (R3, _r1):
          match _r1:
            case (R4, _r2):
              match _r2:
                case (+e2, _r3):
                  match _r3:
                    case (+e3, +e4):
                      -M = List<&1, T.Member>
                      -Ls = List<&2, U32>
                      -Fs = List<&2, Tar.Wf>
                      +hZ = Equal.cong(M, Ls, z => BL.app(BL.zeros(P), T.xarchive(z)), R3, R2, Equal.trans(M, R3, R, R2, e3, Equal.sym(M, R2, R, e2)))
                      +h1z = Equal.trans(Ls, List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R3))), h1, Equal.cong(M, Ls, z => BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
                      +h3b = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R2)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(z)}), R2, R, e2), h3)
                      +h4b = Equal.trans(Bool, P1.mok(R2), P1.mok(R), True{}, Equal.cong(M, Bool, z => P1.mok(z), R2, R, e2), h4)
                      +hHb = Equal.trans(Nat, P1.mn(R2), P1.mn(R), H, Equal.cong(M, Nat, z => P1.mn(z), R2, R, e2), hH)
                      GAPD.k(out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, left, t, next, k, Dp, Dr, P, R2, F0, BL.app(BL.zeros(P), T.xarchive(R3)), hZ, h0, h1z, h2, h3b, h4b, H, hHb, h5, q, hq, hF, ha, hb, hc)

# Exported: the append of k bytes (dt_go's take, its facts tk)
def GAPD(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +left: U32, +t: U32, +next: U32, +k: U32,
    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), 1n+p) == True{} : Bool},
    tk: P7.TKP(left, t, n, k))
    -> GX1.ggi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  match tk:
    case (+ha, _r0):
      match _r0:
        case (+hb, +hc):
          GAPD.r(out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, left, t, next, k, Dp, Dr, P, R, F0, h0, h1, h2, h3, h4, H, hH, h5, q, hq, hF, ha, hb, hc, P6.RDUP(R))

# The put
# -------

def GCUT.k(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +size: U32, +t: U32, +next: U32, +k: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +Z: List<&2, U32>,
    +hZ: {Z == BL.app(BL.zeros(P), T.xarchive(R)) : List<&2, U32>},
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(D, Z) : List<&2, U32>}, +h2: {Pk.lenn(D) == U32.to_nat(size) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), p) == True{} : Bool},
    +ha: {Nat.is_lt(U32.to_nat(size), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool})
    -> GX1.ggi(Tar.Go{Tar.QPut{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (size - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  -L = List<&2, U32>
  -Fs = List<&2, Tar.Wf>
  +Y = List.drop(&2, U32, out, U32.to_nat(b))
  +Tt = U32.to_nat(t)
  +Kk = U32.to_nat(k)
  +Nn = U32.to_nat(n)
  +SLc = List.take(&2, U32, List.drop(&2, U32, Y, Tt), Kk)
  +D2 = List.drop(&2, U32, D, Kk)
  +hDK = Equal.trans(Bool, Nat.is_lt(Pk.lenn(D), Kk), Nat.is_lt(U32.to_nat(size), Kk), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Kk), Pk.lenn(D), U32.to_nat(size), h2), ha)
  +eL = P2.LDT(D, Kk, hDK)
  +eTK = Arr.BP.U.add(t, k, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))
  +Rm = Nat.sub(Nn, Nat.add(Tt, Kk))
  +M = Nat.add(Nat.add(Tt, Kk), Rm)
  +eNr = Equal.sym(Nat, M, Nn, Arr.V.Sub.back(Nn, Nat.add(Tt, Kk), hb))
  +hw = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, Nn), S1.LA(tr, M, 0n),
    Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, Nn, Equal.sym(Nat, Nn, M, eNr)),
    Equal.trans(L, List.take(&2, U32, Y, Nn), S1.LA(tr, Nn, 0n), S1.LA(tr, M, 0n), GZ2.WLA(tr, n, Y, hu), Equal.cong(Nat, L, z => S1.LA(tr, z, 0n), Nn, M, eNr)))
  +eS = Equal.trans(L, SLc, List.take(&2, U32, BL.app(D, Z), Kk), List.take(&2, U32, D, Kk), Equal.cong(L, L, l => List.take(&2, U32, l, Kk), List.drop(&2, U32, Y, Tt), BL.app(D, Z), h1), RW.TAP(D, Kk, Z, hDK))
  +er = GZ2.RBW(tr, Y, Tt, Kk, Rm, hw, [], t, {==}, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))
  +h1n = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat((t + k : U32))), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
    Equal.cong(Nat, L, z => List.drop(&2, U32, Y, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK),
    Equal.trans(L, List.drop(&2, U32, Y, Nat.add(Tt, Kk)), List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
      Equal.sym(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, Y, Nat.add(Tt, Kk)), F1.dd(Y, Tt, Kk)),
      Equal.trans(L, List.drop(&2, U32, List.drop(&2, U32, Y, Tt), Kk), List.drop(&2, U32, BL.app(D, Z), Kk), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))),
        Equal.cong(L, L, z => List.drop(&2, U32, z, Kk), List.drop(&2, U32, Y, Tt), BL.app(D, Z), h1),
        Equal.trans(L, List.drop(&2, U32, BL.app(D, Z), Kk), BL.app(D2, Z), BL.app(D2, BL.app(BL.zeros(P), T.xarchive(R))), RW.DAP(D, Kk, Z, hDK),
          Equal.cong(L, L, z => BL.app(D2, z), Z, BL.app(BL.zeros(P), T.xarchive(R)), hZ)))))
  +h2n = Equal.trans(Nat, Pk.lenn(D2), Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), U32.to_nat((size - k : U32)),
    Equal.sym(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Pk.lenn(D2), Arr.V.Sub.add(Kk, Pk.lenn(D2))),
    Equal.trans(Nat, Nat.sub(Nat.add(Kk, Pk.lenn(D2)), Kk), Nat.sub(U32.to_nat(size), Kk), U32.to_nat((size - k : U32)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, Kk), Nat.add(Kk, Pk.lenn(D2)), U32.to_nat(size), Equal.trans(Nat, Nat.add(Kk, Pk.lenn(D2)), Pk.lenn(D), U32.to_nat(size), Equal.sym(Nat, Pk.lenn(D), Nat.add(Kk, Pk.lenn(D2)), eL), h2)),
      Equal.sym(Nat, U32.to_nat((size - k : U32)), Nat.sub(U32.to_nat(size), Kk), Arr.BP.U.sub(size, k, ha))))
  +hnt = Equal.trans(Bool, Nat.is_lt(Nn, U32.to_nat((t + k : U32))), Nat.is_lt(Nn, Nat.add(Tt, Kk)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nn, z), U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK), hb)
  +h5n = Equal.trans(Nat, U32.to_nat(next), Nat.add(Nat.add(Tt, Pk.lenn(D)), P), Nat.add(Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)), P), h5,
    Equal.cong(Nat, Nat, z => Nat.add(z, P), Nat.add(Tt, Pk.lenn(D)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
      Equal.trans(Nat, Nat.add(Tt, Pk.lenn(D)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
        Equal.cong(Nat, Nat, z => Nat.add(Tt, z), Pk.lenn(D), Nat.add(Kk, Pk.lenn(D2)), eL),
        Equal.trans(Nat, Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(U32.to_nat((t + k : U32)), Pk.lenn(D2)),
          Equal.sym(Nat, Nat.add(Nat.add(Tt, Kk), Pk.lenn(D2)), Nat.add(Tt, Nat.add(Kk, Pk.lenn(D2))), Arr.C4.Nat.add_assoc(Tt, Kk, Pk.lenn(D2))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(D2)), Nat.add(Tt, Kk), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(Tt, Kk), eTK))))))
  +BB = List.reverse(&2, U32, Lk.rev_onto(SLc, []))
  +eA = Equal.trans(L, BL.app(BB, D2), BL.app(List.take(&2, U32, D, Kk), D2), D,
    Equal.cong(L, L, z => BL.app(z, D2), BB, List.take(&2, U32, D, Kk), Equal.trans(L, BB, SLc, List.take(&2, U32, D, Kk), W1.RVD(SLc), eS)), P7.TDS(D, Kk))
  +h3n = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, BL.app(BB, D2)}, W1.wfs(R)}), W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}), W,
    Equal.cong(L, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, z}, W1.wfs(R)}), BL.app(BB, D2), D, eA), h3)
  +hFn = GPH(1n+P1.dph((size - k : U32), (t + k : U32), n), 6n, G, H, p, P11.DPL5((size - k : U32), (t + k : U32), n), hF)
  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, (size - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}, Tar.xr_put(name, _, files), P1.wz(z)}, out, z, W)
  ({==}, ({==}, (b, (G, (H, (GWR(tr, d, n, eof, out, z, b, G, hu, hb0, hn0, gn), ((BB, (D2, (P, (R, (files, ({==}, (h1n, (h2n, (h3n, (h4, (hH, (h5n, (q, hq))))))))))))), hFn)))))))

# R copied (it is linear)
def GCUT.r(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +size: U32, +t: U32, +next: U32, +k: U32, +D: List<&2, U32>, +P: Nat, -R: List<&1, T.Member>,
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, +h2: {Pk.lenn(D) == U32.to_nat(size) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), p) == True{} : Bool},
    +ha: {Nat.is_lt(U32.to_nat(size), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, r: P6.RDP(R))
    -> GX1.ggi(Tar.Go{Tar.QPut{name, Arr.AR.toArr(tr), t, k}, Tar.SOArr{Tar.WData{name, (size - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  match r:
    case (R2, _r0):
      match _r0:
        case (R3, _r1):
          match _r1:
            case (R4, _r2):
              match _r2:
                case (+e2, _r3):
                  match _r3:
                    case (+e3, +e4):
                      -M = List<&1, T.Member>
                      -Ls = List<&2, U32>
                      -Fs = List<&2, Tar.Wf>
                      +hZ = Equal.cong(M, Ls, z => BL.app(BL.zeros(P), T.xarchive(z)), R3, R2, Equal.trans(M, R3, R, R2, e3, Equal.sym(M, R2, R, e2)))
                      +h1z = Equal.trans(Ls, List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)), BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))), BL.app(D, BL.app(BL.zeros(P), T.xarchive(R3))), h1, Equal.cong(M, Ls, z => BL.app(D, BL.app(BL.zeros(P), T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
                      +h3b = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R2)}), W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(z)}), R2, R, e2), h3)
                      +h4b = Equal.trans(Bool, P1.mok(R2), P1.mok(R), True{}, Equal.cong(M, Bool, z => P1.mok(z), R2, R, e2), h4)
                      +hHb = Equal.trans(Nat, P1.mn(R2), P1.mn(R), H, Equal.cong(M, Nat, z => P1.mn(z), R2, R, e2), hH)
                      GCUT.k(out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, size, t, next, k, D, P, R2, BL.app(BL.zeros(P), T.xarchive(R3)), hZ, h1z, h2, h3b, h4b, H, hHb, h5, q, hq, hF, ha, hb)

def GCUT.a(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +off: U32, +size: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>,
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat((off + 512 : U32))) == BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, +h2: {Pk.lenn(D) == U32.to_nat(size) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(Tar.next_off(off, size)) == Nat.add(Nat.add(U32.to_nat((off + 512 : U32)), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(Tar.next_off(off, size)) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), p) == True{} : Bool},
    tk: Sigma<&1, &1, {Nat.is_lt(U32.to_nat(size), U32.to_nat(Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0)))) == False{} : Bool}, a => {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat((off + 512 : U32)), U32.to_nat(Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0))))) == False{} : Bool}>)
    -> GX1.ggi(Tar.Go{Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0))}, Tar.SOArr{Tar.WData{name, (size - Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0)) : U32), ((off + 512 : U32) + Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0)) : U32), Tar.next_off(off, size)}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  match tk:
    case (+ha, +hb):
      GCUT.r(out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, size, (off + 512 : U32), Tar.next_off(off, size), Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0)), D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF, ha, hb, P6.RDUP(R))

# Exported: core's cut of a member's put at off (its data from off + 512)
def GCUT(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G),
    +name: String, +off: U32, +size: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>,
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat((off + 512 : U32))) == BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, +h2: {Pk.lenn(D) == U32.to_nat(size) : Nat},
    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(Tar.next_off(off, size)) == Nat.add(Nat.add(U32.to_nat((off + 512 : U32)), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(Tar.next_off(off, size)) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), p) == True{} : Bool},
    +h6: {Nat.is_lt(U32.to_nat(n), U32.to_nat((off + 512 : U32))) == False{} : Bool})
    -> GX1.ggi(Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v), files, out, z, W):
  GCUT.a(out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, off, size, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF,
    P11.TKQ(U32.is_lt((off + 512 : U32), n), size, (off + 512 : U32), n, Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0)), {==}, {==}, h6))
