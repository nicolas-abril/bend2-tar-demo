# tar x -z of good input: a member's data done in a gzip window (dt_go's
# first case): the want becomes the next header's, at next, in the same
# window (px6's DDN over Y = drop(out, b); the window's facts unchanged),
# the phase from 3 to 2.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../core.bend as Tar
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px6.bend as P6
import ./gx1.bend as GX1

# a head want from R2 = R
def GMKH(+t: U32, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +W: List<&2, Tar.Wf>, R2: List<&1, T.Member>, -R: List<&1, T.Member>, +e: {R2 == R : List<&1, T.Member>},
    +hd: {List.drop(&2, U32, Y, U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(t) : Nat}) -> GX1.gwant(Tar.WHead{t}, files, Y, H, W):
  -M = List<&1, T.Member>
  (R2, (Equal.trans(List<&2, U32>, List.drop(&2, U32, Y, U32.to_nat(t)), T.xarchive(R), T.xarchive(R2), hd, Equal.cong(M, List<&2, U32>, z => T.xarchive(z), R, R2, Equal.sym(M, R2, R, e))),
    (Equal.trans(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R2)), W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)), W, Equal.cong(M, List<&2, Tar.Wf>, z => W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(z)), R2, R, e), h2),
    (Equal.trans(Bool, P1.mok(R2), P1.mok(R), True{}, Equal.cong(M, Bool, z => P1.mok(z), R2, R, e), h3),
    (Equal.trans(Nat, P1.mn(R2), P1.mn(R), H, Equal.cong(M, Nat, z => P1.mn(z), R2, R, e), hH), (q, hq))))))

# the potential: phase 3 to 2, a unit of fuel spent
def GDF(+G: Nat, +H: Nat, +p: Nat, +left: U32, +t: U32, +n: U32, +hl: {U32.is_eq(left, 0) == True{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G, H, 2n), p) == True{} : Bool}:
  +NONE = U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)
  +e2 = Equal.cong(Bool, Nat, z => P1.dph2(z, NONE), U32.is_eq(left, 0), True{}, hl)
  Equal.trans(Bool, Nat.is_lt(GX1.gph(G, H, 3n), 1n+p), Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(GX1.gph(G, H, 1n+z), 1n+p), 2n, P1.dph(left, t, n), Equal.sym(Nat, P1.dph(left, t, n), 2n, e2)), hF)

def GDDN.k(-a: Array<U32>, s: Rr.Gs, +n: U32, eof: Bool, +path: String, +out: List<&2, U32>, +z: List<&2, U32>, +b: U32, +G: Nat, gw: GX1.gwin(a, s, n, eof, path, out, z, b, G), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat,
    +name: String, +left: U32, +t: U32, +next: U32, +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, -R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>,
    +h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>},
    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat}, +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},
    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool}, +hl: {U32.is_eq(left, 0) == True{} : Bool}, r: P6.RDP(R))
    -> GX1.gwi(Tar.WHead{next}, a, Tar.CGz{s, n, eof, path}, p, files, out, z, W):
  match r:
    case (R2, r1):
      match r1:
        case (R3, r2):
          match r2:
            case (R4, r3):
              match r3:
                case (+e2, r4):
                  match r4:
                    case (+e3, +e4):
                      -M = List<&1, T.Member>
                      -L = List<&2, U32>
                      -Fs = List<&2, Tar.Wf>
                      +Y = List.drop(&2, U32, out, U32.to_nat(b))
                      +h1b = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat(t)), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R3))), h1, Equal.cong(M, L, z => BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
                      +hd = Equal.trans(L, List.drop(&2, U32, Y, U32.to_nat(next)), T.xarchive(R3), T.xarchive(R), P6.DDH(Y, U32.to_nat(t), Dr, P, T.xarchive(R3), U32.to_nat(next), h1b, h5), Equal.cong(M, L, z => T.xarchive(z), R3, R, e3))
                      +h3b = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R4)}), W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(z)}), R4, R, e4), h3)
                      +hw = Equal.trans(Fs, W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)), W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R4)), W, Equal.cong(M, Fs, z => W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(z)), R, R4, Equal.sym(M, R4, R, e4)), P6.DDW(files, name, left, Dp, Dr, W1.wfs(R4), F0, W, h0, h2, h3b, hl))
                      (b, (G, (H, (gw, (GMKH(next, files, Y, W, R2, R, e2, hd, hw, h4, H, hH, q, hq), GDF(G, H, p, left, t, n, hl, hF))))))

# Exported: data done looked at in a gzip window: the next header's want,
# same window, one phase lower
def GDDN(-a: Array<U32>, s: Rr.Gs, +n: U32, eof: Bool, +path: String, +out: List<&2, U32>, +z: List<&2, U32>, +b: U32, +G: Nat, gw: GX1.gwin(a, s, n, eof, path, out, z, b, G), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat,
    +name: String, +left: U32, +t: U32, +next: U32, +H: Nat, k: GX1.gwant(Tar.WData{name, left, t, next}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W),
    +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool}, +hl: {U32.is_eq(left, 0) == True{} : Bool})
    -> GX1.gwi(Tar.WHead{next}, a, Tar.CGz{s, n, eof, path}, p, files, out, z, W):
  match k:
    case (+Dp, k1):
      match k1:
        case (+Dr, k2):
          match k2:
            case (+P, k3):
              match k3:
                case (R, k4):
                  match k4:
                    case (+F0, k5):
                      match k5:
                        case (+h0, k6):
                          match k6:
                            case (+h1, k7):
                              match k7:
                                case (+h2, k8):
                                  match k8:
                                    case (+h3, k9):
                                      match k9:
                                        case (+h4, k10):
                                          match k10:
                                            case (+hH, k11):
                                              match k11:
                                                case (+h5, k12):
                                                  match k12:
                                                    case (+q, +hq):
                                                      GDDN.k(a, s, n, eof, path, out, z, b, G, gw, files, W, p, name, left, t, next, Dp, Dr, P, R, F0, h0, h1, h2, h3, h4, H, hH, h5, q, hq, hF, hl, P6.RDUP(R))
