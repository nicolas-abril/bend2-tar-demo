#!/usr/bin/env python3
# writes proof/gx9.bend (a look at a gzip window, over win_go)
import os, sys
P = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, P)
from destr import destr

Y = 'List.drop(&2, U32, out, U32.to_nat(b))'
A = 'Arr.AR.toArr(tr)'
K = 'Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0))'
COND = '(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)))'
CS = 'Tar.CGz{s, n, eof, path}'
COM = ('+p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool}')
MS = 'ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>'
def PAD(e):
    return f'GX1.GAD({e}, p, files, out, z, W)'
def WG(w, a, src):
    return f'Tar.win_go(Tar.src_win({src}), {w}, {a}, p, True{{}}, v)'
WIN = 'out, z, W, files, n, d, p, v, b, G, tr, big, hu, hb0, hn0, GNS(eof, s, d, es, tr, n, b, out, z, G, gn)'

L = []
def emit(s=''):
    L.extend(s.split('\n'))

emit(f'''# tar x -z of good input: a look at a gzip window (GWSTEP, over win_go):
# a unit of fuel spent, the want's step (gx7's GHDX, gx8's GDTX, gx4's
# GEND) keeps the invariant. The window's source state s is seen as up(d)
# (gmir's MGS), its array as toArr(tr), its path as "in".
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../core.bend as Tar
import ./gx1.bend as GX1
import ./gx4.bend as GX4
import ./gx7.bend as GX7
import ./gx8.bend as GX8
import ./gmir.bend as GM

# the source's next windows, s seen as up(d)
def GNS(+eof: Bool, -s: Rr.Gs, +d: GM.GsD, +es: {{GM.up(d) == s : Rr.Gs}}, +tr: Arr.D.BT, +n: U32, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat,
    gn: GX1.gnx(eof, tr, s, n, b, out, z, G)) -> GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G):
  match eof:
    case True{{}}:
      gn
    case False{{}}:
      GX4.GDS(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), tr, n, b, out, z, G, gn)
''')

def step(fn, wpat, wargs, wv, call):
    w = wv
    emit(f'''def {fn}({wargs}, -a: Array<U32>, -s: Rr.Gs, +n: U32, +eof: Bool, +path: String, {COM}, {MS},
    h: GX1.gwi({w}, a, {CS}, 1n+p, files, out, z, W))
    -> {PAD(WG(w, 'a', CS))}:
  match ms:
    case (+d, +es):''')
    body = [
        f'%ea : {PAD(WG(w, "_", CS))}',
        f'%es : {PAD(WG(w, A, "Tar.CGz{_, n, eof, path}"))}',
        f'%Equal.sym(String, path, "in", h0) : {PAD(WG(w, A, "Tar.CGz{GM.up(d), n, eof, _}"))}',
        call,
    ]
    inner = destr("r3", ["k", "+hF"], body, 0)
    inner = [l.replace('_r', '_w') for l in destr("gw", ["+h0", "+tr", "+ea", "+hu", "+hb0", "+hn0", "gn"], [l.replace('_r', '@@') for l in inner], 0)]
    L.extend([l.replace('@@', '_r') for l in destr("h", ["+b", "+G", "+H", "gw", "r3"], inner, 6)])
    emit('')

emit('# a header want')
step('GWS.hd', None, '+t: U32', 'Tar.WHead{t}',
     f'GX7.GHDX(eof, {COND}, {WIN}, t, H, {{==}}, k, hF)')
emit('# a data want')
step('GWS.dt', None, '+name: String, +left: U32, +t: U32, +next: U32', 'Tar.WData{name, left, t, next}',
     f'GX8.GDTX(U32.is_eq(left, 0), U32.is_eq({K}, 0), eof, {WIN}, name, left, t, next, H, k, {{==}}, {{==}}, hF)')

emit(f'''# a gzip window looked at
def GWS(w: Tar.Want, -a: Array<U32>, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, {COM},
    h: GX1.gwi(w, a, {CS}, 1n+p, files, out, z, W))
    -> {PAD(WG('w', 'a', CS))}:
  match w:
    case Tar.WHead{{+t}}:
      GWS.hd(t, a, s, n, eof, path, p, v, files, out, z, W, big, GM.MGS(s), h)
    case Tar.WData{{+name, +left, +t, +next}}:
      GWS.dt(name, left, t, next, a, s, n, eof, path, p, v, files, out, z, W, big, GM.MGS(s), h)
    case Tar.WEnd{{}}:
      GX4.GEND(eof, a, s, n, path, p, v, files, out, z, W, big, h)

# Exported: a window looked at, a unit of fuel spent
def GWSTEP(w: Tar.Want, -a: Array<U32>, src: Tar.Src, {COM},
    h: GX1.gwi(w, a, src, 1n+p, files, out, z, W))
    -> {PAD(WG('w', 'a', 'src'))}:
  match src:
    case Tar.CFile{{n, B, S, path}}:
      Empty.absurd({PAD(WG('w', 'a', 'Tar.CFile{n, B, S, path}'))}, h)
    case Tar.CMem{{n}}:
      Empty.absurd({PAD(WG('w', 'a', 'Tar.CMem{n}'))}, h)
    case Tar.CGz{{s, +n, +eof, +path}}:
      GWS(w, a, s, n, eof, path, p, v, files, out, z, W, big, h)''')
open(P + 'gx9.bend', 'w').write('\n'.join(L).rstrip('\n') + '\n')
