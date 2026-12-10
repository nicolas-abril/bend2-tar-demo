#!/usr/bin/env python3
# writes proof/gx6.bend from px7's APD.k and px11's CUT.k bodies (the
# current machine: U64 bases, sizes and left, a want's pad, the budget
# bud(p, o), gx1's gwin with n <= out_lim and gq's gnxq)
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

Y_OLD = 'List.drop(&2, U32, X, U64.to_nat(B))'
Y_NEW = 'List.drop(&2, U32, out, U64.to_nat(b))'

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
            out.append('  +hTn = GX3.ULE2((t + k : U32), n, Rr.out_lim(), hl, hnt)')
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

SRC = 'Tar.CGz{GM.up(d), n, eof, "in"}'
A = 'Arr.AR.toArr(tr)'
MEM = 'List<&1, T.Member>'
WTUP = 'GWR(tr, d, n, eof, out, z, b, G, hu, hb0, hn0, hl, gn)'

APD_TAIL = [
  '  +hFn = GPH(1n+P1.dph(U64.sub_u32(left, k), (t + k : U32), n), 5n, G, H, P1.bud(p, o), hc, hF)',
  '  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, U64.sub_u32(left, k), (t + k : U32), pad}, ' + SRC + ', p, o, True{}, v}, Tar.xr_append(name, _, files), P1.wz(z)}, out, z, W)',
  '  ({==}, ({==}, (b, (G, (H, (' + WTUP + ', ((BL.app(Dp, SLc), (D2, (R, (F0, (h0n, (h1n, (hP, (hTn, (h2n, (h3n, (h4, (hH, (q, hqn))))))))))))), hFn)))))))',
]
CUT_TAIL = [
  '  +hFn = GP5(1n+P1.dph(U64.sub_u32(size, k), (t + k : U32), n), G, H, P1.bud(p, o), Nt.lt.le(4n, P1.dph(U64.sub_u32(size, k), (t + k : U32), n), 5n, hc, {==}), hF)',
  '  %Equal.sym(Tar.Rb, Tar.rb_go(Kk, Tar.Rb{Arr.AR.toArr(tr), []}, t), Tar.Rb{Arr.AR.toArr(tr), Lk.rev_onto(SLc, [])}, er) : GX1.gxi(Tar.Xt{Tar.SOArr{Tar.WData{name, U64.sub_u32(size, k), (t + k : U32), pad}, ' + SRC + ', p, o, True{}, v}, Tar.xr_put(name, _, files), P1.wz(z)}, out, z, W)',
  '  ({==}, ({==}, (b, (G, (H, (' + WTUP + ', ((BB, (D2, (R, (files, ({==}, (h1n, (hP, (hTn, (h2n, (h3n, (h4, (hH, (q, hqn))))))))))))), hFn)))))))',
]

apd = adapt(body('px7.bend', 'APD.k'), APD_TAIL)
cut = adapt(body('px11.bend', 'CUT.k'), CUT_TAIL)
# px7 names the data's rest Dr; px11 names it D (eS's DR placeholder)
apd = [l.replace('BL.app(DR, Z)', 'BL.app(Dr, Z)').replace('List.take(&2, U32, DR, Kk)', 'List.take(&2, U32, Dr, Kk)').replace('TAP(DR,', 'TAP(Dr,') for l in apd]
cut = [l.replace('BL.app(DR, Z)', 'BL.app(D, Z)').replace('List.take(&2, U32, DR, Kk)', 'List.take(&2, U32, D, Kk)').replace('TAP(DR,', 'TAP(D,') for l in cut]

YN = Y_NEW
WIN = ('+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +d: GM.GsD, +eof: Bool, +p: Nat, +o: U64.U64, +v: Bool, +b: U64.U64, +G: Nat, +tr: Arr.D.BT,\n'
       '    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ' + YN + ', U32.to_nat(n)) : List<&2, U32>},\n'
       '    +hb0: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(' + YN + '), U32.to_nat(n)) == False{} : Bool}, +hl: {U32.is_le(n, Rr.out_lim()) == True{} : Bool}, gn: GQ.gnxq(eof, tr, n, GM.up(d), b, out, z, G)')
WA = 'out, z, W, files, n, d, eof, p, o, v, b, G, tr, hu, hb0, hn0, hl, gn'

def goal_app(k):
    return f'GX1.ggi(Tar.Go{{Tar.QAppend{{name, {A}, t, {k}}}, Tar.SOArr{{Tar.WData{{name, U64.sub_u32(left, {k}), (t + {k} : U32), pad}}, {SRC}, p, o, True{{}}, v}}}}, files, out, z, W)'
def goal_put(k):
    return f'GX1.ggi(Tar.Go{{Tar.QPut{{name, {A}, t, {k}}}, Tar.SOArr{{Tar.WData{{name, U64.sub_u32(size, {k}), (t + {k} : U32), pad}}, {SRC}, p, o, True{{}}, v}}}}, files, out, z, W)'

ZA = 'BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R))'
HPT = '+hP: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool}, +hT: {U32.is_le(t, Rr.out_lim()) == True{} : Bool}'
APD_F = ('+name: String, +left: U64.U64, +t: U32, +pad: U32, +k: U32,\n'
         '    +Dp: List<&2, U32>, +Dr: List<&2, U32>, R: List<&1, T.Member>, +F0: List<&2, Tar.Wf>')
APD_H = ('+h0: {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>},\n'
         '    +h1: {List.drop(&2, U32, ' + YN + ', U32.to_nat(t)) == BL.app(Dr, @Z) : List<&2, U32>},\n'
         '    ' + HPT + ', +h2: {Pk.lenn(Dr) == U64.to_nat(left) : Nat},\n'
         '    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},\n'
         '    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), U32.to_nat(pad)) : Nat},\n'
         '    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), 1n+P1.bud(p, o)) == True{} : Bool}')
TKF = ('+ha: {Nat.is_lt(U64.to_nat(left), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph(U64.sub_u32(left, k), (t + k : U32), n), 4n) == True{} : Bool}')
CUT_F = ('+name: String, +size: U64.U64, +t: U32, +pad: U32, +k: U32, +D: List<&2, U32>, R: List<&1, T.Member>')
CUT_H = ('+h1: {List.drop(&2, U32, ' + YN + ', U32.to_nat(t)) == BL.app(D, @Z) : List<&2, U32>},\n'
         '    ' + HPT + ', +h2: {Pk.lenn(D) == U64.to_nat(size) : Nat},\n'
         '    +h3: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, +h4: {P1.mok(R) == True{} : Bool},\n'
         '    +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +hq: {P1.q4(q) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(D)), U32.to_nat(pad)) : Nat},\n'
         '    +hF: {Nat.is_lt(GX1.gph(G, H, 5n), P1.bud(p, o)) == True{} : Bool}')
TKQF = ('+ha: {Nat.is_lt(U64.to_nat(size), U32.to_nat(k)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(k))) == False{} : Bool}, +hc: {Nat.is_lt(P1.dph(U64.sub_u32(size, k), (t + k : U32), n), 4n) == True{} : Bool}')

def rdup(call, dd):
    # R copied (RDUP): R2 for the files and fuel facts, R3 for the bytes
    zp = 'BL.zeros(U32.to_nat(pad))'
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
                      +hZ = Equal.cong(M, Ls, z => BL.app({zp}, T.xarchive(z)), R3, R2, Equal.trans(M, R3, R, R2, e3, Equal.sym(M, R2, R, e2)))
                      +h1z = Equal.trans(Ls, List.drop(&2, U32, {YN}, U32.to_nat(t)), BL.app({dd}, BL.app({zp}, T.xarchive(R))), BL.app({dd}, BL.app({zp}, T.xarchive(R3))), h1, Equal.cong(M, Ls, z => BL.app({dd}, BL.app({zp}, T.xarchive(z))), R, R3, Equal.sym(M, R3, R, e3)))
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
# on unchanged (GWR), the want's new t + k is in the window, so at most
# out_lim (gx3's ULE2), the phase goes from 5 (appending, a put pending)
# to 1 + px1's dph. Generated by proof/gen_gx6.py.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/head.bend as Hd
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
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
import ./gx3.bend as GX3
import ./gq.bend as GQ
import ./gmir.bend as GM

# the potential: a phase c below k, a unit of fuel spent
def GPH(+c: Nat, +k: Nat, +G: Nat, +H: Nat, +p: Nat, +hc: {Nat.is_lt(c, k) == True{} : Bool}, +h: {Nat.is_lt(GX1.gph(G, H, k), 1n+p) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G, H, c), p) == True{} : Bool}:
  Nt.lt.le(GX1.gph(G, H, k), GX1.gph(G, H, c), p, GX2.ADDLT(c, k, P1.q4(Nat.add(Nat.double(G), H)), hc), h)

# the potential at a phase c <= 5 is at most phase 5's
def GP5(+c: Nat, +G: Nat, +H: Nat, +F: Nat, +hc: {Nat.is_lt(c, 6n) == True{} : Bool}, +h: {Nat.is_lt(GX1.gph(G, H, 5n), F) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G, H, c), F) == True{} : Bool}:
  Nt.ltB(GX1.gph(G, H, c), GX1.gph(G, H, 5n), F, Nt.add.le.l(c, 5n, P1.q4(Nat.add(Nat.double(G), H)), hc), h)

# the window, rebuilt from its pieces (its array toArr(tr), its path "in")
def GWR(+tr: Arr.D.BT, +d: GM.GsD, +n: U32, +eof: Bool, +out: List<&2, U32>, +z: List<&2, U32>, +b: U64.U64, +G: Nat,
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, ''' + YN + ''', U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(''' + YN + '''), U32.to_nat(n)) == False{} : Bool}, +hl: {U32.is_le(n, Rr.out_lim()) == True{} : Bool}, gn: GQ.gnxq(eof, tr, n, GM.up(d), b, out, z, G))
    -> GX1.gwin(Arr.AR.toArr(tr), GM.up(d), n, eof, "in", out, z, b, G):
  ({==}, (tr, ({==}, (hu, (hb0, (hn0, (hl, gn)))))))

# The append
# ----------
''')

emit('def GAPD.k(' + WIN + ',\n    ' + APD_F + ', +Z: List<&2, U32>,\n    +hZ: {Z == ' + ZA + ' : List<&2, U32>},\n    ' + APD_H.replace('@Z', 'Z') + ',\n    ' + TKF + ')\n    -> ' + goal_app('k') + ':')
L.extend(apd)
emit('')
W3A = lambda r: f'W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{{Tar.Wf{{name, BL.app(Dp, Dr)}}, W1.wfs({r})}})'
emit('# R copied (it is linear)')
emit('def GAPD.r(' + WIN + ',\n    ' + APD_F.replace('R: List', '-R: List') + ',\n    ' + APD_H.replace('@Z', ZA) + ',\n    ' + TKF + ', r: P6.RDP(R))\n    -> ' + goal_app('k') + ':')
emit(w3(rdup(f'GAPD.k({WA}, name, left, t, pad, k, Dp, Dr, R2, F0, BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R3)), hZ, h0, h1z, hP, hT, h2, h3b, h4b, H, hHb, q, hq, hF, ha, hb, hc)', 'Dr'), W3A))
emit('')
emit('# Exported: the append of k bytes (dt_go\'s take, its facts tk)')
emit('def GAPD(' + WIN + ',\n    ' + APD_F + ',\n    ' + APD_H.replace('@Z', ZA) + ',\n    tk: P7.TKP(left, t, n, k))\n    -> ' + goal_app('k') + ':')
emit(f'''  match tk:
    case (+ha, _r0):
      match _r0:
        case (+hb, +hc):
          GAPD.r({WA}, name, left, t, pad, k, Dp, Dr, R, F0, h0, h1, hP, hT, h2, h3, h4, H, hH, q, hq, hF, ha, hb, hc, P6.RDUP(R))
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
emit(w3(rdup(f'GCUT.k({WA}, name, size, t, pad, k, D, R2, BL.app(BL.zeros(U32.to_nat(pad)), T.xarchive(R3)), hZ, h1z, hP, hT, h2, h3b, h4b, H, hHb, q, hq, hF, ha, hb, hc)', 'D'), W3C))
emit('')
emit('def GCUT.a(' + WIN + ',\n    ' + CUT_F + ',\n    ' + CUT_H.replace('@Z', ZA) + ',\n    tk: P7.TKP(size, t, n, k))\n    -> ' + goal_put('k') + ':')
emit(f'''  match tk:
    case (+ha, _r0):
      match _r0:
        case (+hb, +hc):
          GCUT.r({WA}, name, size, t, pad, k, D, R, h1, hP, hT, h2, h3, h4, H, hH, q, hq, hF, ha, hb, hc, P6.RDUP(R))
''')
T5 = '(off + 512 : U32)'
PS = 'Ustar.padding(size)'
K = f'U64.clamp(size, Tar.room_at({T5}, n))'
CUTX_H = (CUT_H.replace(HPT + ', ', '').replace('@Z', ZA).replace('U32.to_nat(t)', f'U32.to_nat({T5})').replace('U32.to_nat(pad)', f'U32.to_nat({PS})'))
emit('# Exported: core\'s cut of a member\'s put at off (its data from off + 512,')
emit('# its head in the window: off + 512 <= n)')
emit('def GCUT(' + WIN + ',\n    +name: String, +off: U32, +size: U64.U64, +D: List<&2, U32>, R: List<&1, T.Member>,\n    ' + CUTX_H + ',\n    +h6: {Nat.is_lt(U32.to_nat(n), U32.to_nat(' + T5 + ')) == False{} : Bool})')
emit(f'    -> GX1.ggi(Tar.cut(Tar.QPut{{name, {A}, {T5}, 0}}, off, size, n, {SRC}, p, o, True{{}}, v), files, out, z, W):')
emit(f'''  GCUT.a({WA}, name, size, {T5}, {PS}, {K}, D, R, h1, Hd.PADL(size), GX3.ULE2({T5}, n, Rr.out_lim(), hl, h6), h2, h3, h4, H, hH, q, hq, hF,
    P11.TKQ(U32.is_lt({T5}, n), size, {T5}, n, {K}, {{==}}, {{==}}, h6))''')
open(P + 'gx6.bend', 'w').write('\n'.join(L).rstrip('\n') + '\n')
