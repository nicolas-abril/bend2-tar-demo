# tar x -z of good input: a data want looked at in a gzip window (GDTX,
# over dt_go), px8's DTX over Y = drop(out, b): the data done is the next
# head's want (gx5's GDDN), else as much as the window holds is appended
# (gx6's GAPD), else the window is refilled from t (gx4's GDRF); the
# input can't end inside a member's data (gnx at eof: n is all of Y, and
# Y holds the data past t).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./px1.bend as P1
import ./px2.bend as P2
import ./px7.bend as P7
import ./gb1.bend as GB1
import ./gx1.bend as GX1
import ./gx4.bend as GX4
import ./gx5.bend as GX5
import ./gx6.bend as GX6
import ./gmir.bend as GM

# a want's phase, by its done and none
def DPH(+left: U32, +t: U32, +n: U32, +d0: Bool, +n0: Bool, +hd: {U32.is_eq(left, 0) == d0 : Bool}, +hk: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == n0 : Bool}) -> {P1.dph(left, t, n) == P1.dph2(d0, n0) : Nat}:
  Equal.trans(Nat, P1.dph2(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), P1.dph2(d0, U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), P1.dph2(d0, n0),
    Equal.cong(Bool, Nat, x => P1.dph2(x, U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0)), U32.is_eq(left, 0), d0, hd), Equal.cong(Bool, Nat, y => P1.dph2(d0, y), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0), n0, hk))

# done: the next head's want, the window unchanged
def GDTA(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G), +name: String, +left: U32, +t: U32, +next: U32, +H: Nat, pk: GX1.gwant(Tar.WData{name, left, t, next}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool},
    +hd: {U32.is_eq(left, 0) == True{} : Bool})
    -> GX1.gwi(Tar.WHead{next}, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, eof, "in"}, p, files, out, z, W):
  GX5.GDDN(Arr.AR.toArr(tr), GM.up(sd), n, eof, "in", out, z, b, G, GX6.GWR(tr, sd, n, eof, out, z, b, G, hu, hb0, hn0, gn), files, W, p, name, left, t, next, H, pk, hF, hd)

# as much as the window holds appended
def GDTB(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G), +name: String, +left: U32, +t: U32, +next: U32, +H: Nat, pk: GX1.gwant(Tar.WData{name, left, t, next}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool},
    +hd: {U32.is_eq(left, 0) == False{} : Bool}, +hk: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == False{} : Bool})
    -> GX1.ggi(Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0))}, Tar.SOArr{Tar.WData{name, (left - Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)) : U32), (t + Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)) : U32), next}, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v}}, files, out, z, W):
  match pk:
    case (+Dp, _r0):
      match _r0:
        case (+Dr, _r1):
          match _r1:
            case (+P, _r2):
              match _r2:
                case (R, _r3):
                  match _r3:
                    case (+F0, _r4):
                      match _r4:
                        case (+h0, _r5):
                          match _r5:
                            case (+h1, _r6):
                              match _r6:
                                case (+h2, _r7):
                                  match _r7:
                                    case (+h3, _r8):
                                      match _r8:
                                        case (+h4, _r9):
                                          match _r9:
                                            case (+hH, _r10):
                                              match _r10:
                                                case (+h5, _r11):
                                                  match _r11:
                                                    case (+q, +hq):
                                                      GX6.GAPD(out, z, W, files, n, sd, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, left, t, next, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), Dp, Dr, P, R, F0, h0, h1, h2, h3, h4, H, hH, h5, q, hq,
                                                        Equal.trans(Bool, Nat.is_lt(GX1.gph(G, H, 1n+P1.dph2(False{}, False{})), 1n+p), Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(GX1.gph(G, H, 1n+x), 1n+p), P1.dph2(False{}, False{}), P1.dph(left, t, n), Equal.sym(Nat, P1.dph(left, t, n), P1.dph2(False{}, False{}), DPH(left, t, n, False{}, False{}, hd, hk))), hF),
                                                        P7.TK(U32.is_lt(t, n), left, t, n, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), {==}, {==}, hk))

# cut short by the input's end: impossible (n is all of Y, Y holds the data past t)
def GDTC(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, +w6: {U32.to_nat(n) == Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))) : Nat}, +name: String, +left: U32, +t: U32, +next: U32, +H: Nat, pk: GX1.gwant(Tar.WData{name, left, t, next}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W),
    +hd: {U32.is_eq(left, 0) == False{} : Bool}, +hk: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == True{} : Bool})
    -> Empty:
  match pk:
    case (+Dp, _r0):
      match _r0:
        case (+Dr, _r1):
          match _r1:
            case (+P, _r2):
              match _r2:
                case (R, _r3):
                  match _r3:
                    case (+F0, _r4):
                      match _r4:
                        case (+h0, _r5):
                          match _r5:
                            case (+h1, _r6):
                              match _r6:
                                case (+h2, _r7):
                                  match _r7:
                                    case (+h3, _r8):
                                      match _r8:
                                        case (+h4, _r9):
                                          match _r9:
                                            case (+hH, _r10):
                                              match _r10:
                                                case (+h5, _r11):
                                                  match _r11:
                                                    case (+q, +hq):
                                                      -Ls = List<&2, U32>
                                                      +Tt = U32.to_nat(t)
                                                      +lt = P2.DNL(List.drop(&2, U32, out, U32.to_nat(b)), Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), Tt))), Nat.is_lt(0n, Pk.lenn(BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))))), True{}, Equal.cong(Ls, Bool, x => Nat.is_lt(0n, Pk.lenn(x)), List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), Tt), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), h1), P2.AP0(Dr, BL.app(BL.zeros(P), T.xarchive(R)), P2.AP0(BL.zeros(P), T.xarchive(R), P2.XAL(R)))))
                                                      +nl = Equal.trans(Bool, Nat.is_lt(Tt, Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b)))), Nat.is_lt(Tt, U32.to_nat(n)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Tt, x), Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), w6)), Nt.u.nlt(t, n, GB1.TK1(left, n, t, U32.is_lt(t, n), {==}, hd, hk)))
                                                      Arr.C1.Bool.clash.tf(Empty, Equal.trans(Bool, True{}, Nat.is_lt(Tt, Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b)))), False{}, Equal.sym(Bool, Nat.is_lt(Tt, Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b)))), True{}, lt), nl))

# Exported: a data want looked at
def GDTX(+done: Bool, +none: Bool, +eof: Bool, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G), +name: String, +left: U32, +t: U32, +next: U32, +H: Nat, pk: GX1.gwant(Tar.WData{name, left, t, next}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W),
    +hd: {U32.is_eq(left, 0) == done : Bool}, +hk: {U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0) == none : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.dt_go(done, none, eof, name, left, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), t, next, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), p, files, out, z, W):
  match done, none, eof:
    case True{}, k1, k2:
      (Tar.AcWin{Tar.WHead{next}, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, k2, "in"}}, ({==}, GDTA(out, z, W, files, n, sd, k2, p, v, b, G, tr, big, hu, hb0, hn0, gn, name, left, t, next, H, pk, hF, hd)))
    case False{}, False{}, k2:
      (Tar.AcGo{Tar.Go{Tar.QAppend{name, Arr.AR.toArr(tr), t, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0))}, Tar.SOArr{Tar.WData{name, (left - Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)) : U32), (t + Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)) : U32), next}, Tar.CGz{GM.up(sd), n, k2, "in"}, p, True{}, v}}}, ({==}, GDTB(out, z, W, files, n, sd, k2, p, v, b, G, tr, big, hu, hb0, hn0, gn, name, left, t, next, H, pk, hF, hd, hk)))
    case False{}, True{}, True{}:
      Empty.absurd(GX1.GAD(Tar.dt_go(False{}, True{}, True{}, name, left, Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), t, next, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, True{}, "in"}, p, True{}, v), p, files, out, z, W), GDTC(out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, gn, name, left, t, next, H, pk, hd, hk))
    case False{}, True{}, False{}:
      GX4.GDRF(name, left, t, next, Arr.AR.toArr(tr), GM.up(sd), n, "in", p, v, files, out, z, W, big, b, G, H, {==}, tr, {==}, hb0, hn0, gn, pk, hd, hk,
        GX6.GPH(0n, 1n+P1.dph(left, t, n), G, H, p, {==}, hF), (sd, {==}))
