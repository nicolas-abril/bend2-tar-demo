#!/usr/bin/env python3
# writes proof/gx6.bend from px7's APD.k and px11's CUT.k bodies
import re, sys, os
P = os.path.dirname(os.path.abspath(__file__)) + '/'

def body(fn, start):
    s = open(P + fn).read()
    ls = s[s.index('def ' + start + '('):].split('\n')
    i = [j for j, l in enumerate(ls) if l.startswith('  -L = ')][0]
    out = []
    for l in ls[i:]:
        if not l.startswith('  '):
            break
        out.append(l)
    return out

Y_OLD = 'List.drop(&2, U32, X, U32.to_nat(B))'
Y_NEW = 'List.drop(&2, U32, out, U32.to_nat(b))'

def adapt(ls, tail):
    out = []; skip = False
    for l in ls:
        if skip:
            if l.startswith('    '):
                continue
            skip = False
        if l.startswith('  +SLc = '):
            out.append('  +SLc = List.take(&2, U32, List.drop(&2, U32, Y, Tt), Kk)')
            continue
        if l.startswith('  +hw = '):
            out.append('  +hw = Equal.trans(L, List.take(&2, U32, Y, M), List.take(&2, U32, Y, Nn), S1.LA(tr, M, 0n),')
            out.append('    Equal.cong(Nat, L, z => List.take(&2, U32, Y, z), M, Nn, Equal.sym(Nat, Nn, M, eNr)),')
            out.append('    Equal.trans(L, List.take(&2, U32, Y, Nn), S1.LA(tr, Nn, 0n), S1.LA(tr, M, 0n), GZ2.WLA(tr, n, Y, hu), Equal.cong(Nat, L, z => S1.LA(tr, z, 0n), Nn, M, eNr)))')
            skip = True; continue
        if l.startswith('  +eS = '):
            out.append('  +eS = Equal.trans(L, SLc, List.take(&2, U32, BL.app(DR, Z), Kk), List.take(&2, U32, DR, Kk), Equal.cong(L, L, l => List.take(&2, U32, l, Kk), List.drop(&2, U32, Y, Tt), BL.app(DR, Z), h1), RW.TAP(DR, Kk, Z, hDK))')
            out.append('  +er = GZ2.RBW(tr, Y, Tt, Kk, Rm, hw, [], t, {==}, Nt.ltB(Nat.add(Tt, Kk), Nn, Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(Tt, Kk), Nn, hb), Nt.u.val(n)))')
            skip = True; continue
        if l.startswith('  +hFn = '):
            out.append(tail[0]); continue
        if l.startswith('  %Equal.sym(Tar.Rb'):
            out.append(tail[1]); continue
        if l.startswith('  ({==}, ({==}, (pw,'):
            out.append(tail[2]); continue
        l = l.replace(Y_OLD, Y_NEW)
        l = re.sub(r'(?<![.\w])(APL|TDS)\(', r'P7.\1(', l)
        l = re.sub(r'\bRr\b', 'Rm', l)
        out.append(l)
    return out

APD_TAIL = [
  '  +hFn = GPH(1n+P1.dph((left - k : U32), (t + k : U32), n), 5n, G, H, p, hc, hF)',
  '  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, (left - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}, Tar.xr_append(name, _, files), P1.wz(z)}, out, z, W)',
  '  ({==}, ({==}, (b, (G, (H, (GWR(tr, d, n, eof, out, z, b, G, hu, hb0, hn0, gn), ((BL.app(Dp, SLc), (D2, (P, (R, (F0, (h0n, (h1n, (h2n, (h3n, (h4, (hH, (h5n, (q, hq))))))))))))), hFn)))))))',
]
CUT_TAIL = [
  '  +hFn = GPH(1n+P1.dph((size - k : U32), (t + k : U32), n), 6n, G, H, p, P11.DPL5((size - k : U32), (t + k : U32), n), hF)',
  '  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, (size - k : U32), (t + k : U32), next}, Tar.CGz{GM.up(d), n, eof, "in"}, p, True{}, v}, Tar.xr_put(name, _, files), P1.wz(z)}, out, z, W)',
  '  ({==}, ({==}, (b, (G, (H, (GWR(tr, d, n, eof, out, z, b, G, hu, hb0, hn0, gn), ((BB, (D2, (P, (R, (files, ({==}, (h1n, (h2n, (h3n, (h4, (hH, (h5n, (q, hq))))))))))))), hFn)))))))',
]

apd = adapt([l.replace('Dr', 'DR') if False else l for l in body('px7.bend', 'APD.k')], APD_TAIL)
cut = adapt(body('px11.bend', 'CUT.k'), CUT_TAIL)
# px7 names the data's rest Dr; px11 names it D (eS's DR placeholder)
apd = [l.replace('BL.app(DR, Z)', 'BL.app(Dr, Z)').replace('List.take(&2, U32, DR, Kk)', 'List.take(&2, U32, Dr, Kk)').replace('TAP(DR,', 'TAP(Dr,') for l in apd]
cut = [l.replace('BL.app(DR, Z)', 'BL.app(D, Z)').replace('List.take(&2, U32, DR, Kk)', 'List.take(&2, U32, D, Kk)').replace('TAP(DR,', 'TAP(D,') for l in cut]
# the window: hw needs M and eNr before it (px7 has them; px11 had them too)

YN = Y_NEW
WIN = ('+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT,\n'
       '    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ' + YN + ', U32.to_nat(n)) : List<&2, U32>},\n'
       '    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(' + YN + '), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G)')
WA = 'out, z, W, files, n, d, eof, p, v, b, G, tr, hu, hb0, hn0, gn'
SRC = 'Tar.CGz{GM.up(d), n, eof, "in"}'
A = 'Arr.AR.toArr(tr)'
MEM = 'List<&1, T.Member>'

def goal_app(k):
    return f'GX1.ggi(Tar.Go{{Tar.QAppend{{name, {A}, t, {k}}}, Tar.SOArr{{Tar.WData{{name, (left - {k} : U32), (t + {k} : U32), next}}, {SRC}, p, True{{}}, v}}}}, files, out, z, W)'
def goal_put(k):
    return f'GX1.ggi(Tar.Go{{Tar.QPut{{name, {A}, t, {k}}}, Tar.SOArr{{Tar.WData{{name, (size - {k} : U32), (t + {k} : U32), next}}, {SRC}, p, True{{}}, v}}}}, files, out, z, W)'

APD_F = ('+name: String, +left: U32, +t: U32, +next: U32, +k: U32,\n'
         '    +Dp: List<&2, U32>, +Dr: List<&2, U32>, +P: Nat, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>')
APD_H = ('+h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},\n'
         '    +h1: {List.drop(&2, U32, ' + YN + ', U32.to_nat(t)) == BL.app(Dr, @Z) : List<&2, U32>},\n'
         '    +h2: {Pk.lenn(Dr) == U32.to_nat(left) : Nat},\n'
         '    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},\n'
         '    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},\n'
         '    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), 1n+p) == True{} : Bool}')
TKF = ('+ha: {Nat.is_lt(U32.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph((left - k : U32), (t + k : U32), n), 4n) == True{} : Bool}')
CUT_F = ('+name: String, +size: U32, +t: U32, +next: U32, +k: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>')
CUT_H = ('+h1: {List.drop(&2, U32, ' + YN + ', U32.to_nat(t)) == BL.app(D, @Z) : List<&2, U32>}, +h2: {Pk.lenn(D) == U32.to_nat(size) : Nat},\n'
         '    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},\n'
         '    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat},\n'
         '    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), p) == True{} : Bool}')
TKQF = ('+ha: {Nat.is_lt(U32.to_nat(size), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}')
ZA = 'BL.app(BL.zeros(P), T.xarchive(R))'

def rdup(fn, params_r, call):
    # R copied (RDUP): R2 for the files and fuel facts, R3 for the bytes
    return f"""  match r:
    case (R2, _r0):
      match _r0:
        case (R3, _r1):
          match _r1:
            case (R4, _r2):
              match _r2:
                case (+e2, _r3):
                  match _r3:
                    case (+e3, +e4):
                      -M = {MEM}
                      -Ls = List<&2, U32>
                      -Fs = List<&2, Tar.Wf>
                      +hZ = Equal.cong(M, Ls, z => BL.app(BL.zeros(P), T.xarchive(z)), R3, R2, Equal.trans(M, R3, R, R2, e3, Equal.sym(M, R2, R, e2)))
                      +h1z = Equal.trans(Ls, List.drop(&2, U32, {YN}, U32.to_nat(t)), BL.app(@D, BL.app(BL.zeros(P), T.xarchive(R))), BL.app(@D, BL.app(BL.zeros(P), T.xarchive(R3))), h1, Equal.cong(M, Ls, z => BL.app(@D, BL.app(BL.zeros(P), T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
                      +h3b = Equal.trans(Fs, @W3(R2), @W3(R), W, Equal.cong(M, Fs, z => @W3(z), R2, R, e2), h3)
                      +h4b = Equal.trans(Bool, P1.mok(R2), P1.mok(R), True{{}}, Equal.cong(M, Bool, z => P1.mok(z), R2, R, e2), h4)
                      +hHb = Equal.trans(Nat, P1.mn(R2), P1.mn(R), H, Equal.cong(M, Nat, z => P1.mn(z), R2, R, e2), hH)
                      {call}"""

def w3(s, var):
    return s.replace('@W3(R2)', var('R2')).replace('@W3(R)', var('R')).replace('@W3(z)', var('z'))

L = []
def emit(s=''):
    L.extend(s.split('\n'))

emit('''# tar x -z of good input: a member's data appended from a gzip window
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
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ''' + YN + ''', U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(''' + YN + '''), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G))
    -> GX1.gwin(Arr.AR.toArr(tr), GM.up(d), n, eof, "in", out, z, b, G):
  ({==}, (tr, ({==}, (hu, (hb0, (hn0, gn))))))

# The append
# ----------
''')

emit('def GAPD.k(' + WIN + ',\n    ' + APD_F + ', +Z: List<&2, U32>,\n    +hZ: {Z == ' + ZA + ' : List<&2, U32>},\n    ' + APD_H.replace('@Z', 'Z') + ',\n    ' + TKF + ')\n    -> ' + goal_app('k') + ':')
L.extend(apd)
emit('')
W3A = lambda r: f'W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{{Tar.Wf{{name, BL.app(Dp, Dr)}}, W1.wfs({r})}})'
emit('# R copied (it is linear)')
emit('def GAPD.r(' + WIN + ',\n    ' + APD_F.replace('R: List', '-R: List') + ',\n    ' + APD_H.replace('@Z', ZA) + ',\n    ' + TKF + ', r: P6.RDP(R))\n    -> ' + goal_app('k') + ':')
emit(w3(rdup('GAPD.r', '', f'GAPD.k({WA}, name, left, t, next, k, Dp, Dr, P, R2, F0, BL.app(BL.zeros(P), T.xarchive(R3)), hZ, h0, h1z, h2, h3b, h4b, H, hHb, h5, q, hq, hF, ha, hb, hc)').replace('@D', 'Dr'), W3A))
emit('')
emit('# Exported: the append of k bytes (dt_go\'s take, its facts tk)')
emit('def GAPD(' + WIN + ',\n    ' + APD_F + ',\n    ' + APD_H.replace('@Z', ZA) + ',\n    tk: P7.TKP(left, t, n, k))\n    -> ' + goal_app('k') + ':')
emit(f'''  match tk:
    case (+ha, _r0):
      match _r0:
        case (+hb, +hc):
          GAPD.r({WA}, name, left, t, next, k, Dp, Dr, P, R, F0, h0, h1, h2, h3, h4, H, hH, h5, q, hq, hF, ha, hb, hc, P6.RDUP(R))
''')
emit('''# The put
# -------
''')
emit('def GCUT.k(' + WIN + ',\n    ' + CUT_F + ', +Z: List<&2, U32>,\n    +hZ: {Z == ' + ZA + ' : List<&2, U32>},\n    ' + CUT_H.replace('@Z', 'Z') + ',\n    ' + TKQF + ')\n    -> ' + goal_put('k') + ':')
L.extend(cut)
emit('')
W3C = lambda r: f'W1.wcat(List.reverse(&2, Tar.Wf, files), Con{{Tar.Wf{{name, D}}, W1.wfs({r})}})'
emit('# R copied (it is linear)')
emit('def GCUT.r(' + WIN + ',\n    ' + CUT_F.replace('R: List', '-R: List') + ',\n    ' + CUT_H.replace('@Z', ZA) + ',\n    ' + TKQF + ', r: P6.RDP(R))\n    -> ' + goal_put('k') + ':')
emit(w3(rdup('GCUT.r', '', f'GCUT.k({WA}, name, size, t, next, k, D, P, R2, BL.app(BL.zeros(P), T.xarchive(R3)), hZ, h1z, h2, h3b, h4b, H, hHb, h5, q, hq, hF, ha, hb)').replace('@D', 'D'), W3C))
emit('')
K = 'Tar.umin(size, Tar.pick(U32.is_lt((off + 512 : U32), n), (n - (off + 512 : U32) : U32), 0))'
CUTX_H = CUT_H.replace('U32.to_nat(t)) == BL.app(D, @Z)', 'U32.to_nat((off + 512 : U32))) == BL.app(D, ' + ZA + ')').replace(
    '+h5: {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(next) : Nat}',
    '+h5: {U32.to_nat(Tar.next_off(off, size)) == Nat.add(Nat.add(U32.to_nat((off + 512 : U32)), Pk.lenn(D)), P) : Nat}, +q: Nat, +hq: {P1.q4(q) == U32.to_nat(Tar.next_off(off, size)) : Nat}')
emit('def GCUT.a(' + WIN + ',\n    +name: String, +off: U32, +size: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>,\n    ' + CUTX_H + ',\n    tk: Sigma<&1, &1, {Nat.is_lt(U32.to_nat(size), U32.to_nat(' + K + ')) == False{} : Bool}, a => {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat((off + 512 : U32)), U32.to_nat(' + K + '))) == False{} : Bool}>)')
emit('    -> ' + goal_put(K).replace('t, ' + K + '}', '(off + 512 : U32), ' + K + '}').replace('(t + ' + K, '((off + 512 : U32) + ' + K).replace(', next}', ', Tar.next_off(off, size)}') + ':')
emit(f'''  match tk:
    case (+ha, +hb):
      GCUT.r({WA}, name, size, (off + 512 : U32), Tar.next_off(off, size), {K}, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF, ha, hb, P6.RDUP(R))
''')
emit('# Exported: core\'s cut of a member\'s put at off (its data from off + 512)')
emit('def GCUT(' + WIN + ',\n    +name: String, +off: U32, +size: U32, +D: List<&2, U32>, +P: Nat, R: List<&1, T.Member>,\n    ' + CUTX_H + ',\n    +h6: {Nat.is_lt(U32.to_nat(n), U32.to_nat((off + 512 : U32))) == False{} : Bool})')
emit(f'    -> GX1.ggi(Tar.cut(Tar.QPut{{name, {A}, (off + 512 : U32), size}}, off, size, n, {SRC}, p, True{{}}, v), files, out, z, W):')
emit(f'''  GCUT.a({WA}, name, off, size, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF,
    P11.TKQ(U32.is_lt((off + 512 : U32), n), size, (off + 512 : U32), n, {K}, {{==}}, {{==}}, h6))''')
open(P + 'gx6.bend', 'w').write('\n'.join(L).rstrip('\n') + '\n')
