#!/usr/bin/env python3
# writes proof/gx8.bend (the data want in a gzip window, over dt_go)
import os, sys
P = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, P)
from destr import destr

Y = 'List.drop(&2, U32, out, U32.to_nat(b))'
A = 'Arr.AR.toArr(tr)'
K = 'Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0))'
def CG(e):
    return 'Tar.CGz{GM.up(sd), n, ' + e + ', "in"}'
GWP = ('+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},\n'
       '    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ' + Y + ', U32.to_nat(n)) : List<&2, U32>},\n'
       '    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(' + Y + '), U32.to_nat(n)) == False{} : Bool}')
def GWA(e):
    return 'out, z, W, files, n, sd, ' + e + ', p, v, b, G, tr, big, hu, hb0, hn0'
def GN(e):
    return 'gn: GX1.gnx(' + e + ', tr, GM.up(sd), n, b, out, z, G)'
def GWR(e):
    return f'GX6.GWR(tr, sd, n, {e}, out, z, b, G, hu, hb0, hn0, gn)'
WD = 'Tar.WData{name, left, t, next}'
WANT = f'pk: GX1.gwant({WD}, files, {Y}, H, W)'
HF = '+hF: {Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p) == True{} : Bool}'
DW = '+name: String, +left: U32, +t: U32, +next: U32, +H: Nat'
KF = ["+Dp", "+Dr", "+P", "R", "+F0", "+h0", "+h1", "+h2", "+h3", "+h4", "+hH", "+h5", "+q", "+hq"]
def PAD(e):
    return f'GX1.GAD({e}, p, files, out, z, W)'
def DT(d, k, e):
    return f'Tar.dt_go({d}, {k}, {e}, name, left, {K}, t, next, {A}, {CG(e)}, p, True{{}}, v)'
GO = f'Tar.Go{{Tar.QAppend{{name, {A}, t, {K}}}, Tar.SOArr{{Tar.WData{{name, (left - {K} : U32), (t + {K} : U32), next}}, {CG("eof")}, p, True{{}}, v}}}}'

L = []
def emit(s=''):
    L.extend(s.split('\n'))

emit(f'''# tar x -z of good input: a data want looked at in a gzip window (GDTX,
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
def DPH(+left: U32, +t: U32, +n: U32, +d0: Bool, +n0: Bool, +hd: {{U32.is_eq(left, 0) == d0 : Bool}}, +hk: {{U32.is_eq({K}, 0) == n0 : Bool}}) -> {{P1.dph(left, t, n) == P1.dph2(d0, n0) : Nat}}:
  Equal.trans(Nat, P1.dph2(U32.is_eq(left, 0), U32.is_eq({K}, 0)), P1.dph2(d0, U32.is_eq({K}, 0)), P1.dph2(d0, n0),
    Equal.cong(Bool, Nat, x => P1.dph2(x, U32.is_eq({K}, 0)), U32.is_eq(left, 0), d0, hd), Equal.cong(Bool, Nat, y => P1.dph2(d0, y), U32.is_eq({K}, 0), n0, hk))

# done: the next head's want, the window unchanged
def GDTA({GWP}, {GN("eof")}, {DW}, {WANT}, {HF},
    +hd: {{U32.is_eq(left, 0) == True{{}} : Bool}})
    -> GX1.gwi(Tar.WHead{{next}}, {A}, {CG("eof")}, p, files, out, z, W):
  GX5.GDDN({A}, GM.up(sd), n, eof, "in", out, z, b, G, {GWR("eof")}, files, W, p, name, left, t, next, H, pk, hF, hd)

# as much as the window holds appended
def GDTB({GWP}, {GN("eof")}, {DW}, {WANT}, {HF},
    +hd: {{U32.is_eq(left, 0) == False{{}} : Bool}}, +hk: {{U32.is_eq({K}, 0) == False{{}} : Bool}})
    -> GX1.ggi({GO}, files, out, z, W):''')
HF5 = (f'Equal.trans(Bool, Nat.is_lt(GX1.gph(G, H, 1n+P1.dph2(False{{}}, False{{}})), 1n+p), Nat.is_lt(GX1.gph(G, H, 1n+P1.dph(left, t, n)), 1n+p), True{{}}, '
       f'Equal.cong(Nat, Bool, x => Nat.is_lt(GX1.gph(G, H, 1n+x), 1n+p), P1.dph2(False{{}}, False{{}}), P1.dph(left, t, n), Equal.sym(Nat, P1.dph(left, t, n), P1.dph2(False{{}}, False{{}}), DPH(left, t, n, False{{}}, False{{}}, hd, hk))), hF)')
L.extend(destr("pk", KF, [
    f'GX6.GAPD({GWA("eof").replace("big, ", "")}, gn, name, left, t, next, {K}, Dp, Dr, P, R, F0, h0, h1, h2, h3, h4, H, hH, h5, q, hq,',
    f'  {HF5},',
    f'  P7.TK(U32.is_lt(t, n), left, t, n, {K}, {{==}}, {{==}}, hk))'], 2))
emit(f'''
# cut short by the input's end: impossible (n is all of Y, Y holds the data past t)
def GDTC({GWP.replace('+eof: Bool, ', '')}, +w6: {{U32.to_nat(n) == Pk.lenn({Y}) : Nat}}, {DW}, {WANT},
    +hd: {{U32.is_eq(left, 0) == False{{}} : Bool}}, +hk: {{U32.is_eq({K}, 0) == True{{}} : Bool}})
    -> Empty:''')
L.extend(destr("pk", KF, [
    '-Ls = List<&2, U32>',
    f'+Tt = U32.to_nat(t)',
    f'+lt = P2.DNL({Y}, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, {Y}, Tt))), Nat.is_lt(0n, Pk.lenn(BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))))), True{{}}, Equal.cong(Ls, Bool, x => Nat.is_lt(0n, Pk.lenn(x)), List.drop(&2, U32, {Y}, Tt), BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))), h1), P2.AP0(Dr, BL.app(BL.zeros(P), T.xarchive(R)), P2.AP0(BL.zeros(P), T.xarchive(R), P2.XAL(R)))))',
    f'+nl = Equal.trans(Bool, Nat.is_lt(Tt, Pk.lenn({Y})), Nat.is_lt(Tt, U32.to_nat(n)), False{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(Tt, x), Pk.lenn({Y}), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn({Y}), w6)), Nt.u.nlt(t, n, GB1.TK1(left, n, t, U32.is_lt(t, n), {{==}}, hd, hk)))',
    f'Arr.C1.Bool.clash.tf(Empty, Equal.trans(Bool, True{{}}, Nat.is_lt(Tt, Pk.lenn({Y})), False{{}}, Equal.sym(Bool, Nat.is_lt(Tt, Pk.lenn({Y})), True{{}}, lt), nl))'], 2))
emit(f'''
# Exported: a data want looked at
def GDTX(+done: Bool, +none: Bool, +eof: Bool, {GWP.replace('+eof: Bool, ', '')}, {GN("eof")}, {DW}, {WANT},
    +hd: {{U32.is_eq(left, 0) == done : Bool}}, +hk: {{U32.is_eq({K}, 0) == none : Bool}}, {HF})
    -> {PAD(DT("done", "none", "eof"))}:
  match done, none, eof:
    case True{{}}, k1, k2:
      (Tar.AcWin{{Tar.WHead{{next}}, {A}, {CG("k2")}}}, ({{==}}, GDTA({GWA("k2")}, gn, name, left, t, next, H, pk, hF, hd)))
    case False{{}}, False{{}}, k2:
      (Tar.AcGo{{{GO.replace(CG("eof"), CG("k2"))}}}, ({{==}}, GDTB({GWA("k2")}, gn, name, left, t, next, H, pk, hF, hd, hk)))
    case False{{}}, True{{}}, True{{}}:
      Empty.absurd({PAD(DT("False{}", "True{}", "True{}"))}, GDTC({GWA("True{}").replace("True{}, ", "")}, gn, name, left, t, next, H, pk, hd, hk))
    case False{{}}, True{{}}, False{{}}:
      GX4.GDRF(name, left, t, next, {A}, GM.up(sd), n, "in", p, v, files, out, z, W, big, b, G, H, {{==}}, tr, {{==}}, hb0, hn0, gn, pk, hd, hk,
        GX6.GPH(0n, 1n+P1.dph(left, t, n), G, H, p, {{==}}, hF), (sd, {{==}}))''')
open(P + 'gx8.bend', 'w').write('\n'.join(L).rstrip('\n') + '\n')
