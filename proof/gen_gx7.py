#!/usr/bin/env python3
# writes proof/gx7.bend (the header want in a gzip window) from
# px12's HMM.k, px10's ERD and px13.in
import re, os
P = os.path.dirname(os.path.abspath(__file__)) + '/'

def defbody(fn, name, first):
    s = open(P + fn).read()
    ls = s[s.index('def ' + name + '('):].split('\n')
    i = [j for j, l in enumerate(ls) if l.startswith(first)][0]
    out = []
    for l in ls[i:]:
        if not l.startswith('  '):
            break
        out.append(l)
    return out

Y = 'List.drop(&2, U32, out, U32.to_nat(b))'
A = 'Arr.AR.toArr(tr)'
CG = 'Tar.CGz{GM.up(sd), n, eof, "in"}'
O = '(t + Ustar.entry_len(name) - 512 : U32)'
O5 = f'({O} + 512 : U32)'

# HMM.k's body
hmm = []
for l in defbody('px12.bend', 'HMM.k', '  -Ls = '):
    l = re.sub(r'\bd\b', 'dd', l)
    l = l.replace('List.drop(&2, U32, X, U32.to_nat(B))', Y)
    l = l.replace('LDAT(X, B, t, name, data, xr, hbig, hd)', 'P12.LDAT(out, b, t, name, data, xr, big, hd)')
    l = l.replace('P10.UNP(tr, hp, n, Y, hn, hu)', 'hu')
    l = l.replace('P10.BIG(X, B, tr, hp, n, hn, hu, hbig)', 'BIGW(tr, n, out, b, big, hu)')
    l = l.replace('Lk.Bd(18n)', 'Lk.Bd(dd)')
    l = l.replace('P10.OFF5(18n, {==},', 'P10.OFF5(dd, h2d,')
    l = l.replace('OLT(18n, {==},', 'P12.OLT(dd, h2d,')
    l = l.replace('LEL(n, Tar.wcap(), 4294966784, hn, {==})', 'hn4')
    l = re.sub(r'(?<![.\w])(SUMB|PHM)\(', r'P12.\1(', l)
    if l.startswith('  +h7 = '):
        l = '  +h7 = GPHM(G, H, H1, p, eH, hF)'
    if l.startswith('  (hx, (hf,'):
        l = '  (hx, (hf, (P9.SZB(data, ldat), (hname, (b, (G, (gw, ({==}, (data, (P, (Rt, (h1, (Equal.sym(Nat, U32.to_nat(sz), ld, hsz), (h2, (hmok, (H1, (hH1, (h5, (q2, (hq2, (h6, h7)))))))))))))))))))))'
    hmm.append(l)
assert not any('X,' in l or 'hbig' in l or 'hp' in l.split('=')[0] for l in hmm), [l for l in hmm if 'X,' in l or 'hbig' in l][:2]

erd = []
for l in defbody('px10.bend', 'ERD', '  -Ls = '):
    l = l.replace('List.drop(&2, U32, X, U32.to_nat(B))', Y)
    l = l.replace('UNP(tr, hp, n, Y, hn, hu)', 'hu')
    l = l.replace('BIG(X, B, tr, hp, n, hn, hu, hbig)', 'BIGW(tr, n, out, b, big, hu)')
    l = re.sub(r'(?<![.\w])(ZA|NTL)\(', r'P10.\1(', l)
    erd.append(l)

WINP = ('+tr: Arr.D.BT, +n: U32, +out: List<&2, U32>, +b: U32, +big: {BL.large(out) == True{} : Bool},\n'
        '    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ' + Y + ', U32.to_nat(n)) : List<&2, U32>}')
# the window's pieces, gn last (it is linear)
GWP = ('+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},\n'
       '    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ' + Y + ', U32.to_nat(n)) : List<&2, U32>},\n'
       '    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(' + Y + '), U32.to_nat(n)) == False{} : Bool}')
GWA = 'out, z, W, files, n, sd, eof, p, v, b, G, tr, big, hu, hb0, hn0'
GN = 'gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G)'
GWIN = f'GX1.gwin({A}, GM.up(sd), n, eof, "in", out, z, b, G)'
GWR = 'GX6.GWR(tr, sd, n, eof, out, z, b, G, hu, hb0, hn0, gn)'
HF = ('+t: U32, R: List<&1, T.Member>, +hd: {List.drop(&2, U32, ' + Y + ', U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>},\n'
      '    +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool}')
HA = 't, R, hd, h2, h3, H, hH, q, h4, hF'

def PAD(e):
    return f'GX1.GAD({e}, p, files, out, z, W)'

L = []
def emit(s=''):
    L.extend(s.split('\n'))

emit(f'''# tar x -z of good input: a header want looked at in a gzip window (GHDX,
# over hd_go), px13's HDX over Y = drop(out, b): at the input's end (n is
# all of Y) or where the window holds 32 KiB past t, the head is read
# (ustar's read_head / read_end_at through wh.bend's RH / RE: the window's
# bytes are Y's first n, gwin's hu) and walked (hd_live / hd_fit); else
# the window is refilled from t (gx4's GHRF). A member's head is put (gx6's
# GCUT) or named first (its put pending, gx1's gput), its fuel a member
# lower (4 less, the phase from 2 to 5); the archive's end block is WEnd.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./fi.bend as Fi
import ./fs1.bend as F1
import ./rw.bend as RW
import ./lw.bend as LW
import ./wh.bend as WH
import ./wk1.bend as W1
import ./wkx.bend as Wx
import ./px1.bend as P1
import ./px2.bend as P2
import ./px6.bend as P6
import ./px9.bend as P9
import ./px10.bend as P10
import ./px12.bend as P12
import ./gx1.bend as GX1
import ./gx4.bend as GX4
import ./gx6.bend as GX6
import ./gmir.bend as GM

# Numbers
# -------

# a member lower: from a head's phase 2 to a put's 5, a unit spent
def GPHM(+G: Nat, +H: Nat, +H1: Nat, +p: Nat, +eH: {{1n+H1 == H : Nat}}, +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}}) -> {{Nat.is_lt(GX1.gph(G, H1, 5n), p) == True{{}} : Bool}}:
  +dG = Nat.double(G)
  Equal.trans(Bool, Nat.is_lt(Nat.add(2n, P1.q4(1n+Nat.add(dG, H1))), 1n+p), Nat.is_lt(GX1.gph(G, H, 2n), 1n+p), True{{}},
    Equal.trans(Bool, Nat.is_lt(Nat.add(2n, P1.q4(1n+Nat.add(dG, H1))), 1n+p), Nat.is_lt(Nat.add(2n, P1.q4(Nat.add(dG, 1n+H1))), 1n+p), Nat.is_lt(GX1.gph(G, H, 2n), 1n+p),
      Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(2n, P1.q4(x)), 1n+p), 1n+Nat.add(dG, H1), Nat.add(dG, 1n+H1), Equal.sym(Nat, Nat.add(dG, 1n+H1), 1n+Nat.add(dG, H1), Arr.C4.Nat.add_succ(dG, H1))),
      Equal.cong(Nat, Bool, h => Nat.is_lt(GX1.gph(G, h, 2n), 1n+p), 1n+H1, H, eH)), hF)

# a window's bytes are large
def BIGW({WINP}) -> {{BL.large(BL.unpack(Arr.AR.toArr(tr), n)) == True{{}} : Bool}}:
  Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(tr), n)), BL.large(List.take(&2, U32, {Y}, U32.to_nat(n))), True{{}},
    Equal.cong(List<&2, U32>, Bool, x => BL.large(x), BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, {Y}, U32.to_nat(n)), hu), LW.LWN(out, U32.to_nat(b), U32.to_nat(n), big))

# n <= |Y| < 2^31: n's offsets do not wrap
def N4(+n: U32, +Y: List<&2, U32>, +lg: {{BL.large(Y) == True{{}} : Bool}}, +hn0: {{Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)) == False{{}} : Bool}}) -> {{U32.is_lt(n, 4294966784) == True{{}} : Bool}}:
  +lY = BL.len(Y)
  +le = Equal.trans(Bool, U32.is_le(n, lY), Bool.not(Nat.is_lt(U32.to_nat(lY), U32.to_nat(n))), True{{}}, Arr.BP.U.le(n, lY),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(lY), U32.to_nat(n))), Bool.not(Nat.is_lt(Pk.lenn(Y), U32.to_nat(n))), True{{}}, Equal.cong(Nat, Bool, x => Bool.not(Nat.is_lt(x, U32.to_nat(n))), U32.to_nat(lY), Pk.lenn(Y), Lk.OUT.n(Y, lg)),
      Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)), False{{}}, hn0)))
  P12.LEL(n, lY, 4294966784, le, P12.LEL(lY, 2147483648, 4294966784, P9.SZB(Y, lg), {{==}}))

# n < 2^31
def NB29(+n: U32, +Y: List<&2, U32>, +lg: {{BL.large(Y) == True{{}} : Bool}}, +hn0: {{Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)) == False{{}} : Bool}}) -> {{Nat.is_lt(U32.to_nat(n), Lk.Bd(29n)) == True{{}} : Bool}}:
  Nt.ltB(U32.to_nat(n), Pk.lenn(Y), Lk.Bd(29n), Nt.nlt.le(U32.to_nat(n), Pk.lenn(Y), hn0), P12.XB29(Y, lg))

# A member's head
# ---------------

# the head's offset field, and what the member brings: its head as read,
# that its head fits the window, its size, its name, its put pending
def ghpk(-a: Array<U32>, +t: U32, +n: U32, +name: String, +data: List<&2, U32>, +sd: GM.GsD, +eof: Bool, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, {{Ustar.header_at_x(a, t, n) == Ustar.Hdr{{a, name, BL.len(data), 48, {O}, False{{}}}} : Ustar.Hdr}}, hx =>
  Sigma<&1, &1, {{(U32.is_lt({O}, 4294966784) && U32.is_le({O5}, n)) == True{{}} : Bool}}, hf =>
  Sigma<&1, &1, {{U32.is_le(BL.len(data), 2147483648) == True{{}} : Bool}}, hz =>
  Sigma<&1, &1, {{Tar.name_ok(name) == True{{}} : Bool}}, hm =>
  GX1.gput(a, name, {O}, BL.len(data), n, {CG}, p, files, out, z, W)>>>>

def GHMM.k(+dd: Nat, +h2d: {{Nat.is_lt(2n+dd, 32n) == True{{}} : Bool}}, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: {GWIN},
    +hu: {{BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, {Y}, U32.to_nat(n)) : List<&2, U32>}}, +hnb: {{Nat.is_lt(U32.to_nat(n), Lk.Bd(dd)) == True{{}} : Bool}}, +hn4: {{U32.is_lt(n, 4294966784) == True{{}} : Bool}},
    +big: {{BL.large(out) == True{{}} : Bool}}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, {Y}),
    +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>, +xr: List<&2, U32>, +exr: {{xr == T.xarchive(Rt) : List<&2, U32>}},
    +hd: {{List.drop(&2, U32, {Y}, U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), xr) : List<&2, U32>}},
    +h2: {{W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, data}}, W1.wfs(Rt)}}) == W : List<&2, Tar.Wf>}},
    +hc: {{T.nchars_ok(name) == True{{}} : Bool}}, +hname: {{Tar.name_ok(name) == True{{}} : Bool}}, +hb: {{Nat.is_lt(String.length(name), 4097n) == True{{}} : Bool}}, +hmok: {{P1.mok(Rt) == True{{}} : Bool}},
    +H: Nat, +hH: {{1n+P1.mn(Rt) == H : Nat}}, +q: Nat, +h4: {{P1.q4(q) == U32.to_nat(t) : Nat}}, +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}},
    +hYd: {{Nat.is_lt(Pk.lenn({Y}), Lk.Bd(dd)) == True{{}} : Bool}})
    -> ghpk({A}, t, n, name, data, sd, eof, p, files, out, z, W):''')
L.extend(hmm)
emit(f'''
# its facts, with Rt copied (it is linear)
def GHMM.r(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: {GWIN},
    +hu: {{BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, {Y}, U32.to_nat(n)) : List<&2, U32>}}, +hnb: {{Nat.is_lt(U32.to_nat(n), Lk.Bd(29n)) == True{{}} : Bool}}, +hn4: {{U32.is_lt(n, 4294966784) == True{{}} : Bool}},
    +big: {{BL.large(out) == True{{}} : Bool}}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, {Y}),
    +name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>,
    +hd: {{List.drop(&2, U32, {Y}, U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)) : List<&2, U32>}},
    +h2: {{W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, data}}, W1.wfs(Rt)}}) == W : List<&2, Tar.Wf>}},
    +hc: {{T.nchars_ok(name) == True{{}} : Bool}}, +hname: {{Tar.name_ok(name) == True{{}} : Bool}}, +hb: {{Nat.is_lt(String.length(name), 4097n) == True{{}} : Bool}}, +hmok: {{P1.mok(Rt) == True{{}} : Bool}},
    +H: Nat, +hH: {{1n+P1.mn(Rt) == H : Nat}}, +q: Nat, +h4: {{P1.q4(q) == U32.to_nat(t) : Nat}}, +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}},
    +hYd: {{Nat.is_lt(Pk.lenn({Y}), Lk.Bd(29n)) == True{{}} : Bool}}, r: P6.RDP(Rt))
    -> ghpk({A}, t, n, name, data, sd, eof, p, files, out, z, W):
  match r:
    case (R2, r0):
      match r0:
        case (R3, r1):
          match r1:
            case (R4, r2):
              match r2:
                case (+e2, r3):
                  match r3:
                    case (+e3, +e4):
                      GHMM.k(29n, {{==}}, out, z, W, files, n, sd, eof, p, b, G, tr, gw, hu, hnb, hn4, big, e, t, wf, name, data, R2, T.xarchive(R3),
                        Equal.cong(List<&1, T.Member>, List<&2, U32>, x => T.xarchive(x), R3, R2, Equal.trans(List<&1, T.Member>, R3, Rt, R2, e3, Equal.sym(List<&1, T.Member>, R2, Rt, e2))),
                        Equal.trans(List<&2, U32>, List.drop(&2, U32, {Y}, U32.to_nat(t)), BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)), BL.app(T.xmember_bytes(name, data), T.xarchive(R3)), hd,
                          Equal.cong(List<&1, T.Member>, List<&2, U32>, x => BL.app(T.xmember_bytes(name, data), T.xarchive(x)), Rt, R3, Equal.sym(List<&1, T.Member>, R3, Rt, e3))),
                        Equal.trans(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, data}}, W1.wfs(R2)}}), W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, data}}, W1.wfs(Rt)}}), W,
                          Equal.cong(List<&1, T.Member>, List<&2, Tar.Wf>, x => W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, data}}, W1.wfs(x)}}), R2, Rt, e2), h2),
                        hc, hname, hb, Equal.trans(Bool, P1.mok(R2), P1.mok(Rt), True{{}}, Equal.cong(List<&1, T.Member>, Bool, x => P1.mok(x), R2, Rt, e2), hmok),
                        H, Equal.trans(Nat, 1n+P1.mn(R2), 1n+P1.mn(Rt), H, Equal.cong(List<&1, T.Member>, Nat, x => 1n+P1.mn(x), R2, Rt, e2), hH), q, h4, hF, hYd)

# the head read, its put pending (let-free: bounds over 2^20 among the args)
def GHMM(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: {GWIN},
    +hu: {{BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, {Y}, U32.to_nat(n)) : List<&2, U32>}}, +hn0: {{Nat.is_lt(Pk.lenn({Y}), U32.to_nat(n)) == False{{}} : Bool}},
    +big: {{BL.large(out) == True{{}} : Bool}}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, {Y}), +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>,
    +hd: {{List.drop(&2, U32, {Y}, U32.to_nat(t)) == T.xarchive(Con{{T.Member{{name, data}}, Rt}}) : List<&2, U32>}},
    +h2: {{W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(Con{{T.Member{{name, data}}, Rt}})) == W : List<&2, Tar.Wf>}},
    +h3: {{P1.mok(Con{{T.Member{{name, data}}, Rt}}) == True{{}} : Bool}}, +H: Nat, +hH: {{P1.mn(Con{{T.Member{{name, data}}, Rt}}) == H : Nat}}, +q: Nat, +h4: {{P1.q4(q) == U32.to_nat(t) : Nat}},
    +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}})
    -> ghpk({A}, t, n, name, data, sd, eof, p, files, out, z, W):
  GHMM.r(out, z, W, files, n, sd, eof, p, b, G, tr, gw, hu, NB29(n, {Y}, P12.LGY(out, b, big), hn0), N4(n, {Y}, P12.LGY(out, b, big), hn0), big, e, t, wf, name, data, Rt, hd, h2,
    P12.MOKc(name, data, Rt, h3), P12.MOKn(name, data, Rt, h3), P12.MOKb(name, data, Rt, h3), P12.MOKm(name, data, Rt, h3),
    H, hH, q, h4, hF, P12.XB29({Y}, P12.LGY(out, b, big)), P6.RDUP(Rt))

# the put pending, cut to the window (its own array: gput's window)
def GCUTQ(-a: Array<U32>, +sd: GM.GsD, +n: U32, +eof: Bool, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +name: String, +off: U32, +size: U32, pp: GX1.gput(a, name, off, size, n, {CG}, p, files, out, z, W))
    -> GX1.ggi(Tar.cut(Tar.QPut{{name, a, (off + 512 : U32), size}}, off, size, n, {CG}, p, True{{}}, v), files, out, z, W):''')
GPF = ["+b", "+G", "gw", "+he", "+D", "+P", "R", "+h1", "+h2", "+h3", "+h4", "+H", "+hH", "+h5", "+q", "+hq", "+h6", "+hF"]
GWF = ["+h0", "+tr", "+ea", "+hu", "+hb0", "+hn0", "gn"]
import sys
sys.path.insert(0, P)
from destr import destr
body = [
  f"%ea : GX1.ggi(Tar.cut(Tar.QPut{{name, _, (off + 512 : U32), size}}, off, size, n, {CG}, p, True{{}}, v), files, out, z, W)",
  f"GX6.GCUT(out, z, W, files, n, sd, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, off, size, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF, h6)",
]
def destr2(pk, fields, body, ind, pre):
    return [l.replace('_r', pre) for l in destr(pk, fields, [l.replace('_r', '@@') for l in body], ind)]
inner = destr2("pq", GPF[3:], body, 0, '_q')
inner = destr2("gw", GWF, inner, 0, '_w')
L.extend([l.replace('@@', '_r') for l in destr("pp", GPF[:3] + ["pq"], inner, 2)])
emit(f'''
# walk_next on a member's head: put (cut), or its name said first
def GHMX(v: Bool, +sd: GM.GsD, +n: U32, +eof: Bool, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +tr: Arr.D.BT,
    +name: String, +off: U32, +size: U32, +hname: {{Tar.name_ok(name) == True{{}} : Bool}}, +hz: {{U32.is_le(size, 2147483648) == True{{}} : Bool}}, pp: GX1.gput({A}, name, off, size, n, {CG}, p, files, out, z, W))
    -> {PAD(f"Tar.hd_live(Ustar.Hdr{{{A}, name, size, 48, off, False{{}}}}, n, {CG}, p, True{{}}, v)")}:''')
# px13.in's HMX body, @A/@CF replaced
s = open(P + 'px13.in').read()
hmx = s[s.index('def HMX('):]
hmx = hmx[hmx.index('  match v:'):]
hmx = hmx[:hmx.index('\n\n')]
hmx = hmx.replace('@A', A).replace('@CF', CG).replace('CUTQ(X, W, files, n, B, S, p, False{}, tr, hp, hu, hn, name, off, size, pp)', f'GCUTQ({A}, sd, n, eof, p, False{{}}, files, out, z, W, name, off, size, pp)')
assert 'X,' not in hmx, hmx
emit(hmx)

emit(f'''
# The archive's end
# -----------------

def GERD({WINP}, +t: U32,
    +h1: {{List.drop(&2, U32, {Y}, U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}}, +q: Nat, +h4: {{P1.q4(q) == U32.to_nat(t) : Nat}},
    +hf: {{Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.zeros(512n)))) == False{{}} : Bool}})
    -> {{Ustar.header_at_x(Arr.AR.toArr(tr), t, n) == Ustar.Hdr{{Arr.AR.toArr(tr), SNil{{}}, 0, 0, t, True{{}}}} : Ustar.Hdr}}:''')
L.extend(erd)
emit(f'''
def GENDH(e: Bool, {WINP}, +t: U32, wf: P10.wfit(e, n, t, {Y}),
    +hd: {{List.drop(&2, U32, {Y}, U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}}, +q: Nat, +h4: {{P1.q4(q) == U32.to_nat(t) : Nat}})
    -> {{Ustar.header_at_x({A}, t, n) == Ustar.Hdr{{{A}, SNil{{}}, 0, 0, t, True{{}}}} : Ustar.Hdr}}:
  -Ls = List<&2, U32>
  +Y = {Y}
  +Tt = U32.to_nat(t)
  +lt = P2.DNL(Y, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, Tt))), Nat.is_lt(0n, Pk.lenn(BL.zeros(1024n))), True{{}}, Equal.cong(Ls, Bool, x => Nat.is_lt(0n, Pk.lenn(x)), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {{==}}))
  +hTY = Arr.V.Lt.asym(Tt, Pk.lenn(Y), lt)
  +hL2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.drop(&2, U32, Y, Tt)), Pk.lenn(BL.zeros(512n))), Nat.is_lt(Pk.lenn(BL.zeros(1024n)), Pk.lenn(BL.zeros(512n))), False{{}}, Equal.cong(Ls, Bool, x => Nat.is_lt(Pk.lenn(x), Pk.lenn(BL.zeros(512n))), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {{==}})
  GERD(tr, n, out, b, big, hu, t, hd, q, h4, P10.FIT(e, n, t, Y, Pk.lenn(BL.zeros(512n)), wf, {{==}}, hL2, hTY))

# the archive's end block read: WEnd, the window unchanged
def GHEND({GWP}, {GN}, +t: U32, +H: Nat,
    +hr: {{List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}}, +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}})
    -> {PAD(f"Tar.hd_live(Ustar.Hdr{{{A}, SNil{{}}, 0, 0, t, True{{}}}}, n, {CG}, p, True{{}}, v)")}:
  (Tar.AcWin{{Tar.WEnd{{}}, {A}, {CG}}}, ({{==}}, (b, (G, (H, ({GWR}, (hr, GX6.GPH(1n, 2n, G, H, p, {{==}}, hF))))))))

# the files written are W
def HRV(+files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +h2: {{W1.wcat(List.reverse(&2, Tar.Wf, files), []) == W : List<&2, Tar.Wf>}}) -> {{List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}}:
  Equal.trans(List<&2, Tar.Wf>, List.reverse(&2, Tar.Wf, files), W1.wcat(List.reverse(&2, Tar.Wf, files), []), W, Equal.sym(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), []), List.reverse(&2, Tar.Wf, files), W1.wcat.nil(List.reverse(&2, Tar.Wf, files))), h2)

# The want
# --------
''')

GWAN = GWA.replace("sd, eof, p", "sd, p")
def inst(x, e):
    # the window's pieces at eof e
    return (x.replace('+sd: GM.GsD, +eof: Bool,', '+sd: GM.GsD,').replace('sd, eof, p', 'sd, ' + e + ', p')
             .replace('n, eof, "in"', 'n, ' + e + ', "in"').replace('gnx(eof,', 'gnx(' + e + ',').replace('sd, n, eof, out', 'sd, n, ' + e + ', out').replace('sd, n, eof, p,', 'sd, n, ' + e + ', p,'))

def hd_m(fn, goal, rw2, e):
    emit(inst(f"""def {fn}({GWP},
    +t: U32, +name: String, +data: List<&2, U32>, pk: ghpk({A}, t, n, name, data, sd, eof, p, files, out, z, W))
    -> {PAD(goal('Ustar.header_at_x(' + A + ', t, n)'))}:
  match pk:
    case (+hx, k0):
      match k0:
        case (+hf, k1):
          match k1:
            case (+hz, k2):
              match k2:
                case (+hname, pp):
                  %Equal.sym(Ustar.Hdr, Ustar.header_at_x({A}, t, n), Ustar.Hdr{{{A}, name, BL.len(data), 48, {O}, False{{}}}}, hx) : {PAD(goal('_'))}""", e))
    for l in rw2:
        emit(inst('                  ' + l, e))
    emit(inst(f"""                  GHMX(v, sd, n, eof, p, files, out, z, W, tr, name, {O}, BL.len(data), hname, hz, pp)
""", e))

LIVE = lambda h: f'Tar.hd_live({h}, n, {CG}, p, True{{}}, v)'
FITG = lambda h: f'Tar.hd_fit({h}, t, n, {CG}, p, True{{}}, v)'
emit('# at the input\'s end')
hd_m('GHDE.m', LIVE, [], 'True{}')
emit('# where the window holds 32 KiB past t')
hd_m('GHDF.m', FITG, [f"%Equal.sym(Bool, (U32.is_lt({O}, 4294966784) && U32.is_le({O5}, n)), True{{}}, hf) : {PAD(f'Tar.hd_in(_, U32.is_le(32768, t), {A}, name, BL.len(data), 48, {O}, False{{}}, t, n, {CG}, p, True{{}}, v)')}"], 'False{}')

HK = ("+t: U32, +hd: {List.drop(&2, U32, " + Y + ", U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>},\n"
      "    +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool}")

def hd_case(fn, goal, e, wfp, wfarg, gnarg, post=""):
    emit(inst(f"""def {fn}(R: List<&1, T.Member>, {GWP}, {wfp},
    {HK}{post})
    -> {PAD(goal('Ustar.header_at_x(' + A + ', t, n)'))}:
  match R:
    case Nil{{}}:
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x({A}, t, n), Ustar.Hdr{{{A}, SNil{{}}, 0, 0, t, True{{}}}}, GENDH({e}, tr, n, out, b, big, hu, t, {wfarg}, hd, q, h4)) : {PAD(goal('_'))}
      GHEND({GWA}, {gnarg}, t, H, HRV(files, W, h2), hF)
    case Con{{T.Member{{+name, +data}}, Rt}}:
      {fn}.m(@GWAN@, t, name, data, GHMM(out, z, W, files, n, sd, eof, p, b, G, tr, GX6.GWR(tr, sd, n, eof, out, z, b, G, hu, hb0, hn0, {gnarg}), hu, hn0, big, {e}, t, {wfarg}, name, data, Rt, hd, h2, h3, H, hH, q, h4, hF))
""", e).replace('@GWAN@', GWAN))

emit("# at the input's end (gnx: n is all of Y)")
hd_case('GHDE', LIVE, 'True{}', '+w6: {U32.to_nat(n) == Pk.lenn(' + Y + ') : Nat}', 'w6', 'w6')
emit("# where the window holds 32 KiB past t")
hd_case('GHDF', FITG, 'False{}', GN, 'hr', 'gn', ''', +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == True{} : Bool}''')

REF = f'Tar.refill(p, Tar.WHead{{t}}, t, {A}, {CG}, True{{}}, v)'
emit(inst(f"""# else the window refilled from t
def GHDN(R: List<&1, T.Member>, {GWP}, {GN},
    {HK}, +hr: {{(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == False{{}} : Bool}})
    -> {PAD(REF)}:
  GX4.GHRF(t, {A}, GM.up(sd), n, "in", p, v, files, out, z, W, big, b, G, H, {{==}}, tr, {{==}}, hb0, hn0, gn, (R, (hd, (h2, (h3, (hH, (q, h4)))))), hr, GX6.GPH(0n, 2n, G, H, p, {{==}}, hF), (sd, {{==}}))
""", 'False{}'))

COND = '(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)))'
HKF = ["R", "+hd", "+h2", "+h3", "+hH", "+q", "+h4"]
emit(f"""# Exported: a header want looked at
def GHDX(eof: Bool, room: Bool, {GWP.replace('+eof: Bool, ', '')}, {GN}, +t: U32, +H: Nat,
    +hr: {{{COND} == room : Bool}}, pk: GX1.gwant(Tar.WHead{{t}}, files, {Y}, H, W), +hF: {{Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{{}} : Bool}})
    -> {PAD(f'Tar.hd_go(eof, room, {A}, t, n, {CG}, p, True{{}}, v)')}:
  match eof, room:
    case True{{}}, k:""")
L.extend(destr("pk", HKF, [f"GHDE(R, {GWAN}, gn, t, hd, h2, h3, H, hH, q, h4, hF)"], 6))
emit("    case False{}, True{}:")
L.extend(destr("pk", HKF, [f"GHDF(R, {GWAN}, gn, t, hd, h2, h3, H, hH, q, h4, hF, hr)"], 6))
emit("    case False{}, False{}:")
L.extend(destr("pk", HKF, [f"GHDN(R, {GWAN}, gn, t, hd, h2, h3, H, hH, q, h4, hF, hr)"], 6))
open(P + 'gx7.bend', 'w').write('\n'.join(L).rstrip('\n') + '\n')
