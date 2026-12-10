# tar x -z of good input: a header want looked at in a gzip window (GHDX,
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
def GPHM(+G: Nat, +H: Nat, +H1: Nat, +p: Nat, +eH: {1n+H1 == H : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G, H1, 5n), p) == True{} : Bool}:
  +dG = Nat.double(G)
  Equal.trans(Bool, Nat.is_lt(Nat.add(2n, P1.q4(1n+Nat.add(dG, H1))), 1n+p), Nat.is_lt(GX1.gph(G, H, 2n), 1n+p), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(2n, P1.q4(1n+Nat.add(dG, H1))), 1n+p), Nat.is_lt(Nat.add(2n, P1.q4(Nat.add(dG, 1n+H1))), 1n+p), Nat.is_lt(GX1.gph(G, H, 2n), 1n+p),
      Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(2n, P1.q4(x)), 1n+p), 1n+Nat.add(dG, H1), Nat.add(dG, 1n+H1), Equal.sym(Nat, Nat.add(dG, 1n+H1), 1n+Nat.add(dG, H1), Arr.C4.Nat.add_succ(dG, H1))),
      Equal.cong(Nat, Bool, h => Nat.is_lt(GX1.gph(G, h, 2n), 1n+p), 1n+H1, H, eH)), hF)

# a window's bytes are large
def BIGW(+tr: Arr.D.BT, +n: U32, +out: List<&2, U32>, +b: U32, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}) -> {BL.large(BL.unpack(Arr.AR.toArr(tr), n)) == True{} : Bool}:
  Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(tr), n)), BL.large(List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n))), True{},
    Equal.cong(List<&2, U32>, Bool, x => BL.large(x), BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)), hu), LW.LWN(out, U32.to_nat(b), U32.to_nat(n), big))

# n <= |Y| < 2^31: n's offsets do not wrap
def N4(+n: U32, +Y: List<&2, U32>, +lg: {BL.large(Y) == True{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)) == False{} : Bool}) -> {U32.is_lt(n, 4294966784) == True{} : Bool}:
  +lY = BL.len(Y)
  +le = Equal.trans(Bool, U32.is_le(n, lY), Bool.not(Nat.is_lt(U32.to_nat(lY), U32.to_nat(n))), True{}, Arr.BP.U.le(n, lY),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(lY), U32.to_nat(n))), Bool.not(Nat.is_lt(Pk.lenn(Y), U32.to_nat(n))), True{}, Equal.cong(Nat, Bool, x => Bool.not(Nat.is_lt(x, U32.to_nat(n))), U32.to_nat(lY), Pk.lenn(Y), Lk.OUT.n(Y, lg)),
      Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)), False{}, hn0)))
  P12.LEL(n, lY, 4294966784, le, P12.LEL(lY, 2147483648, 4294966784, P9.SZB(Y, lg), {==}))

# n < 2^31
def NB29(+n: U32, +Y: List<&2, U32>, +lg: {BL.large(Y) == True{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), Lk.Bd(29n)) == True{} : Bool}:
  Nt.ltB(U32.to_nat(n), Pk.lenn(Y), Lk.Bd(29n), Nt.nlt.le(U32.to_nat(n), Pk.lenn(Y), hn0), P12.XB29(Y, lg))

# A member's head
# ---------------

# the head's offset field, and what the member brings: its head as read,
# that its head fits the window, its size, its name, its put pending
def ghpk(-a: Array<U32>, +t: U32, +n: U32, +name: String, +data: List<&2, U32>, +sd: GM.GsD, +eof: Bool, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, {Ustar.header_at_x(a, t, n) == Ustar.Hdr{a, name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}} : Ustar.Hdr}, hx =>
  Sigma<&1, &1, {(U32.is_lt((t + Ustar.entry_len(name) - 512 : U32), 4294966784) && U32.is_le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n)) == True{} : Bool}, hf =>
  Sigma<&1, &1, {U32.is_le(BL.len(data), 2147483648) == True{} : Bool}, hz =>
  Sigma<&1, &1, {Tar.name_ok(name) == True{} : Bool}, hm =>
  GX1.gput(a, name, (t + Ustar.entry_len(name) - 512 : U32), BL.len(data), n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, files, out, z, W)>>>>

def GHMM.k(+dd: Nat, +h2d: {Nat.is_lt(2n+dd, 32n) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: GX1.gwin(Arr.AR.toArr(tr), GM.up(sd), n, eof, "in", out, z, b, G),
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, +hnb: {Nat.is_lt(U32.to_nat(n), Lk.Bd(dd)) == True{} : Bool}, +hn4: {U32.is_lt(n, 4294966784) == True{} : Bool},
    +big: {BL.large(out) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, out, U32.to_nat(b))),
    +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>, +xr: List<&2, U32>, +exr: {xr == T.xarchive(Rt) : List<&2, U32>},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), xr) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}) == W : List<&2, Tar.Wf>},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hname: {Tar.name_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hmok: {P1.mok(Rt) == True{} : Bool},
    +H: Nat, +hH: {1n+P1.mn(Rt) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool},
    +hYd: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), Lk.Bd(dd)) == True{} : Bool})
    -> ghpk(Arr.AR.toArr(tr), t, n, name, data, sd, eof, p, files, out, z, W):
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, out, U32.to_nat(b))
  +Tt = U32.to_nat(t)
  +N = U32.to_nat(n)
  +sz = BL.len(data)
  +HB = BL.str_bytes(Ustar.entry_head(name, sz))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +P = U32.to_nat(Ustar.padding(sz))
  +el = Ustar.entry_len(name)
  +E = U32.to_nat(el)
  +LH = Pk.lenn(HB)
  +ld = Pk.lenn(data)
  +Q = BL.app(BL.app(data, PD), xr)
  +lq = Pk.lenn(Q)
  +DY = List.drop(&2, U32, Y, Tt)
  +ldat = P12.LDAT(out, b, t, name, data, xr, big, hd)
  +hdq = Equal.trans(Ls, DY, BL.app(BL.app(HB, BL.app(data, PD)), xr), BL.app(HB, Q), hd, Lk.app.assoc(HB, BL.app(data, PD), xr))
  +eLH = Wx.EHL(name, sz, hc, hb)
  +hL1 = Equal.trans(Bool, Nat.is_lt(LH, 10240n), Nat.is_lt(E, 10240n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 10240n), LH, E, eLH), Wx.XEU(Ustar.needs_pax(name), name, hb))
  +eDQ = Equal.trans(Nat, Pk.lenn(DY), Pk.lenn(BL.app(HB, Q)), Nat.add(LH, lq), Equal.cong(Ls, Nat, z => Pk.lenn(z), DY, BL.app(HB, Q), hdq), Lk.lenn.app(HB, Q))
  +hL2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(DY), LH), Nat.is_lt(Nat.add(LH, lq), LH), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, LH), Pk.lenn(DY), Nat.add(LH, lq), eDQ), Nt.le.flip(LH, Nat.add(LH, lq), Nt.le.addr(LH, lq)))
  +h512 = Wx.XEL(Ustar.needs_pax(name), name, hb)
  +hLp = Nt.lt.le(512n, 0n, LH, {==}, Nt.nlt.le(512n, LH, Equal.trans(Bool, Nat.is_lt(LH, 512n), Nat.is_lt(E, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), LH, E, eLH), h512)))
  +hDp = Nt.lt.le(LH, 0n, Pk.lenn(DY), hLp, Nt.nlt.le(LH, Pk.lenn(DY), hL2))
  +hTY = Arr.V.Lt.asym(Tt, Pk.lenn(Y), P2.DNL(Y, Tt, hDp))
  +hT = Fi.LT0(Y, Tt, hTY)
  +hfit = P10.FIT(e, n, t, Y, LH, wf, hL1, hL2, hTY)
  +m = Nat.sub(N, Nat.add(Tt, LH))
  +hw = Equal.trans(Ls, BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, Y, N), List.take(&2, U32, Y, Nat.add(Tt, Nat.add(LH, m))), hu,
    Equal.cong(Nat, Ls, z => List.take(&2, U32, Y, z), N, Nat.add(Tt, Nat.add(LH, m)), P10.NTL(N, Tt, LH, hfit)))
  +hx = WH.RH(Arr.AR.toArr(tr), n, Y, Tt, m, name, sz, Q, hw, hdq, hT, BIGW(tr, n, out, b, big, hu), t, {==}, q, h4, hc, hb)
  +hTE = Equal.trans(Bool, Nat.is_lt(N, Nat.add(Tt, E)), Nat.is_lt(N, Nat.add(Tt, LH)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, Nat.add(Tt, z)), E, LH, Equal.sym(Nat, LH, E, eLH)), hfit)
  +hB18 = Nt.ltB(Nat.add(Tt, E), N, Lk.Bd(dd), Nt.nlt.le(Nat.add(Tt, E), N, hTE), hnb)
  +eo = P10.OFF5(dd, h2d, t, el, E, {==}, h512, hB18)
  +h6 = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32))), Nat.is_lt(N, Nat.add(Tt, E)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)), Nat.add(Tt, E), eo), hTE)
  +h1 = Equal.trans(Ls, List.drop(&2, U32, Y, U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32))), List.drop(&2, U32, Y, Nat.add(Tt, E)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Nat, Ls, z => List.drop(&2, U32, Y, z), U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)), Nat.add(Tt, E), eo),
    Equal.trans(Ls, List.drop(&2, U32, Y, Nat.add(Tt, E)), List.drop(&2, U32, Y, Nat.add(Tt, LH)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Nat, Ls, z => List.drop(&2, U32, Y, Nat.add(Tt, z)), E, LH, Equal.sym(Nat, LH, E, eLH)),
      Equal.trans(Ls, List.drop(&2, U32, Y, Nat.add(Tt, LH)), List.drop(&2, U32, DY, LH), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.sym(Ls, List.drop(&2, U32, DY, LH), List.drop(&2, U32, Y, Nat.add(Tt, LH)), F1.dd(Y, Tt, LH)),
        Equal.trans(Ls, List.drop(&2, U32, DY, LH), List.drop(&2, U32, BL.app(HB, Q), LH), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Ls, Ls, z => List.drop(&2, U32, z, LH), DY, BL.app(HB, Q), hdq),
          Equal.trans(Ls, List.drop(&2, U32, BL.app(HB, Q), LH), Q, BL.app(data, BL.app(PD, T.xarchive(Rt))), RW.DA(HB, Q),
            Equal.trans(Ls, Q, BL.app(data, BL.app(PD, xr)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Lk.app.assoc(data, PD, xr), Equal.cong(Ls, Ls, z => BL.app(data, BL.app(PD, z)), xr, T.xarchive(Rt), exr)))))))
  +hBs = Nt.ltB(Nat.add(Nat.add(Nat.add(Tt, E), ld), P), Pk.lenn(Y), Lk.Bd(dd), P12.SUMB(Y, t, name, data, xr, hc, hb, hd, hT), hYd)
  +hDd = Nt.ltB(ld, Nat.add(Nat.add(Nat.add(Tt, E), ld), P), Lk.Bd(dd), Nt.le.trans(ld, Nat.add(Nat.add(Tt, E), ld), Nat.add(Nat.add(Nat.add(Tt, E), ld), P), Nt.le.addl(Nat.add(Tt, E), ld), Nt.le.addr(Nat.add(Nat.add(Tt, E), ld), P)), hBs)
  +hsz = Lk.len.vd(data, dd, h2d, hDd)
  +eN = Wx.XNO(dd, h2d, (t + Ustar.entry_len(name) - 512 : U32), Nat.add(Tt, E), eo, sz, ld, hsz, P, {==}, hBs)
  +h5 = Equal.trans(Nat, U32.to_nat(Tar.next_off((t + Ustar.entry_len(name) - 512 : U32), sz)), Nat.add(Nat.add(Nat.add(Tt, E), ld), P), Nat.add(Nat.add(U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)), ld), P), eN,
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, ld), P), Nat.add(Tt, E), U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)), Equal.sym(Nat, U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)), Nat.add(Tt, E), eo)))
  +q2 = Nat.add(Nat.add(q, Wx.qE(Ustar.needs_pax(name), name)), Pk.q4(Nat.add(U32.to_nat(sz), P)))
  +hq2 = Equal.trans(Nat, P1.q4(q2), Nat.add(Nat.add(Nat.add(Tt, E), ld), P), U32.to_nat(Tar.next_off((t + Ustar.entry_len(name) - 512 : U32), sz)), Wx.XQ(q, Tt, h4, name, hb, sz, ld, hsz, P, {==}), Equal.sym(Nat, U32.to_nat(Tar.next_off((t + Ustar.entry_len(name) - 512 : U32), sz)), Nat.add(Nat.add(Nat.add(Tt, E), ld), P), eN))
  +H1 = P1.pr(H)
  +eH = Equal.trans(Nat, 1n+P1.pr(H), 1n+P1.mn(Rt), H, Equal.cong(Nat, Nat, z => 1n+P1.pr(z), H, 1n+P1.mn(Rt), Equal.sym(Nat, 1n+P1.mn(Rt), H, hH)), hH)
  +hH1 = Equal.cong(Nat, Nat, z => P1.pr(z), 1n+P1.mn(Rt), H, hH)
  +h7 = GPHM(G, H, H1, p, eH, hF)
  +lt1 = P12.OLT(dd, h2d, t, el, E, {==}, h512, hB18, N, hTE)
  +ho = P10.LTT((t + Ustar.entry_len(name) - 512 : U32), n, 4294966784, lt1, hn4)
  +hle = Equal.trans(Bool, U32.is_le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n), Bool.not(Nat.is_lt(N, U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32)))), True{}, Arr.BP.U.le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(N, U32.to_nat(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32))), False{}, h6))
  +hf = Arr.BP.and.mk(U32.is_lt((t + Ustar.entry_len(name) - 512 : U32), 4294966784), U32.is_le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n), ho, hle)
  (hx, (hf, (P9.SZB(data, ldat), (hname, (b, (G, (gw, ({==}, (data, (P, (Rt, (h1, (Equal.sym(Nat, U32.to_nat(sz), ld, hsz), (h2, (hmok, (H1, (hH1, (h5, (q2, (hq2, (h6, h7)))))))))))))))))))))

# its facts, with Rt copied (it is linear)
def GHMM.r(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: GX1.gwin(Arr.AR.toArr(tr), GM.up(sd), n, eof, "in", out, z, b, G),
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, +hnb: {Nat.is_lt(U32.to_nat(n), Lk.Bd(29n)) == True{} : Bool}, +hn4: {U32.is_lt(n, 4294966784) == True{} : Bool},
    +big: {BL.large(out) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, out, U32.to_nat(b))),
    +name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>,
    +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}) == W : List<&2, Tar.Wf>},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hname: {Tar.name_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hmok: {P1.mok(Rt) == True{} : Bool},
    +H: Nat, +hH: {1n+P1.mn(Rt) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool},
    +hYd: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), Lk.Bd(29n)) == True{} : Bool}, r: P6.RDP(Rt))
    -> ghpk(Arr.AR.toArr(tr), t, n, name, data, sd, eof, p, files, out, z, W):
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
                      GHMM.k(29n, {==}, out, z, W, files, n, sd, eof, p, b, G, tr, gw, hu, hnb, hn4, big, e, t, wf, name, data, R2, T.xarchive(R3),
                        Equal.cong(List<&1, T.Member>, List<&2, U32>, x => T.xarchive(x), R3, R2, Equal.trans(List<&1, T.Member>, R3, Rt, R2, e3, Equal.sym(List<&1, T.Member>, R2, Rt, e2))),
                        Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)), BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)), BL.app(T.xmember_bytes(name, data), T.xarchive(R3)), hd,
                          Equal.cong(List<&1, T.Member>, List<&2, U32>, x => BL.app(T.xmember_bytes(name, data), T.xarchive(x)), Rt, R3, Equal.sym(List<&1, T.Member>, R3, Rt, e3))),
                        Equal.trans(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(R2)}), W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}), W,
                          Equal.cong(List<&1, T.Member>, List<&2, Tar.Wf>, x => W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(x)}), R2, Rt, e2), h2),
                        hc, hname, hb, Equal.trans(Bool, P1.mok(R2), P1.mok(Rt), True{}, Equal.cong(List<&1, T.Member>, Bool, x => P1.mok(x), R2, Rt, e2), hmok),
                        H, Equal.trans(Nat, 1n+P1.mn(R2), 1n+P1.mn(Rt), H, Equal.cong(List<&1, T.Member>, Nat, x => 1n+P1.mn(x), R2, Rt, e2), hH), q, h4, hF, hYd)

# the head read, its put pending (let-free: bounds over 2^20 among the args)
def GHMM(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +b: U32, +G: Nat, +tr: Arr.D.BT,
    gw: GX1.gwin(Arr.AR.toArr(tr), GM.up(sd), n, eof, "in", out, z, b, G),
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    +big: {BL.large(out) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, out, U32.to_nat(b))), +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>,
    +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == T.xarchive(Con{T.Member{name, data}, Rt}) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(Con{T.Member{name, data}, Rt})) == W : List<&2, Tar.Wf>},
    +h3: {P1.mok(Con{T.Member{name, data}, Rt}) == True{} : Bool}, +H: Nat, +hH: {P1.mn(Con{T.Member{name, data}, Rt}) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat},
    +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool})
    -> ghpk(Arr.AR.toArr(tr), t, n, name, data, sd, eof, p, files, out, z, W):
  GHMM.r(out, z, W, files, n, sd, eof, p, b, G, tr, gw, hu, NB29(n, List.drop(&2, U32, out, U32.to_nat(b)), P12.LGY(out, b, big), hn0), N4(n, List.drop(&2, U32, out, U32.to_nat(b)), P12.LGY(out, b, big), hn0), big, e, t, wf, name, data, Rt, hd, h2,
    P12.MOKc(name, data, Rt, h3), P12.MOKn(name, data, Rt, h3), P12.MOKb(name, data, Rt, h3), P12.MOKm(name, data, Rt, h3),
    H, hH, q, h4, hF, P12.XB29(List.drop(&2, U32, out, U32.to_nat(b)), P12.LGY(out, b, big)), P6.RDUP(Rt))

# the put pending, cut to the window (its own array: gput's window)
def GCUTQ(-a: Array<U32>, +sd: GM.GsD, +n: U32, +eof: Bool, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +name: String, +off: U32, +size: U32, pp: GX1.gput(a, name, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, files, out, z, W))
    -> GX1.ggi(Tar.cut(Tar.QPut{name, a, (off + 512 : U32), size}, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), files, out, z, W):
  match pp:
    case (+b, _r0):
      match _r0:
        case (+G, _r1):
          match _r1:
            case (gw, pq):
              match gw:
                case (+h0, _w0):
                  match _w0:
                    case (+tr, _w1):
                      match _w1:
                        case (+ea, _w2):
                          match _w2:
                            case (+hu, _w3):
                              match _w3:
                                case (+hb0, _w4):
                                  match _w4:
                                    case (+hn0, gn):
                                      match pq:
                                        case (+he, _q0):
                                          match _q0:
                                            case (+D, _q1):
                                              match _q1:
                                                case (+P, _q2):
                                                  match _q2:
                                                    case (R, _q3):
                                                      match _q3:
                                                        case (+h1, _q4):
                                                          match _q4:
                                                            case (+h2, _q5):
                                                              match _q5:
                                                                case (+h3, _q6):
                                                                  match _q6:
                                                                    case (+h4, _q7):
                                                                      match _q7:
                                                                        case (+H, _q8):
                                                                          match _q8:
                                                                            case (+hH, _q9):
                                                                              match _q9:
                                                                                case (+h5, _q10):
                                                                                  match _q10:
                                                                                    case (+q, _q11):
                                                                                      match _q11:
                                                                                        case (+hq, _q12):
                                                                                          match _q12:
                                                                                            case (+h6, +hF):
                                                                                              %ea : GX1.ggi(Tar.cut(Tar.QPut{name, _, (off + 512 : U32), size}, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), files, out, z, W)
                                                                                              GX6.GCUT(out, z, W, files, n, sd, eof, p, v, b, G, tr, hu, hb0, hn0, gn, name, off, size, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, hF, h6)

# walk_next on a member's head: put (cut), or its name said first
def GHMX(v: Bool, +sd: GM.GsD, +n: U32, +eof: Bool, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +tr: Arr.D.BT,
    +name: String, +off: U32, +size: U32, +hname: {Tar.name_ok(name) == True{} : Bool}, +hz: {U32.is_le(size, 2147483648) == True{} : Bool}, pp: GX1.gput(Arr.AR.toArr(tr), name, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, files, out, z, W))
    -> GX1.GAD(Tar.hd_live(Ustar.Hdr{Arr.AR.toArr(tr), name, size, 48, off, False{}}, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), p, files, out, z, W):
  match v:
    case True{}:
      (Tar.AcGo{Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SOIn{Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}, Tar.CGz{GM.up(sd), n, eof, "in"}, p}}},
        (Equal.trans(Tar.Act, Tar.hd_end(False{}, U32.is_le(size, 2147483648), Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, True{}), Tar.hd_end(False{}, True{}, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, True{}), Tar.AcGo{Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SOIn{Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}, Tar.CGz{GM.up(sd), n, eof, "in"}, p}}},
          Equal.cong(Bool, Tar.Act, c => Tar.hd_end(False{}, c, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, True{}), U32.is_le(size, 2147483648), True{}, hz),
          Equal.cong(Tar.Go, Tar.Act, g => Tar.AcGo{Tar.wrap(g, Tar.CGz{GM.up(sd), n, eof, "in"}, p)}, Tar.walk_emit(True{}, True{}, True{}, 0n, Arr.AR.toArr(tr), name, size, off, n), Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}}, W1.EMITv(0n, Arr.AR.toArr(tr), name, size, off, n, hname))),
        ({==}, ({==}, pp))))
    case False{}:
      (Tar.AcGo{Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, False{})},
        (Equal.trans(Tar.Act, Tar.hd_end(False{}, U32.is_le(size, 2147483648), Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, False{}), Tar.hd_end(False{}, True{}, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, False{}), Tar.AcGo{Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, False{})},
          Equal.cong(Bool, Tar.Act, c => Tar.hd_end(False{}, c, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, False{}), U32.is_le(size, 2147483648), True{}, hz),
          Equal.cong(Tar.Go, Tar.Act, g => Tar.AcGo{Tar.wrap(g, Tar.CGz{GM.up(sd), n, eof, "in"}, p)}, Tar.walk_emit(True{}, True{}, False{}, 0n, Arr.AR.toArr(tr), name, size, off, n), Tar.Go{Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, Tar.SXPut{0n, off, size, n, True{}, False{}}}, W1.EMIT(0n, Arr.AR.toArr(tr), name, size, off, n, hname))),
        GCUTQ(Arr.AR.toArr(tr), sd, n, eof, p, False{}, files, out, z, W, name, off, size, pp)))

# The archive's end
# -----------------

def GERD(+tr: Arr.D.BT, +n: U32, +out: List<&2, U32>, +b: U32, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, +t: U32,
    +h1: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat},
    +hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.zeros(512n)))) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(tr), t, n) == Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}} : Ustar.Hdr}:
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, out, U32.to_nat(b))
  +Tt = U32.to_nat(t)
  +N = U32.to_nat(n)
  +Z5 = BL.zeros(512n)
  +m = Nat.sub(N, Nat.add(Tt, Pk.lenn(Z5)))
  +hw = Equal.trans(Ls, BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, Y, N), List.take(&2, U32, Y, Nat.add(Tt, Nat.add(Pk.lenn(Z5), m))), hu,
    Equal.cong(Nat, Ls, z => List.take(&2, U32, Y, z), N, Nat.add(Tt, Nat.add(Pk.lenn(Z5), m)), P10.NTL(N, Tt, Pk.lenn(Z5), hf)))
  +hd = Equal.trans(Ls, List.drop(&2, U32, Y, Tt), BL.zeros(1024n), BL.app(Z5, Z5), h1, P10.ZA(512n, 512n))
  +lt = P2.DNL(Y, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, Tt))), Nat.is_lt(0n, Pk.lenn(BL.zeros(1024n))), True{}, Equal.cong(Ls, Bool, z => Nat.is_lt(0n, Pk.lenn(z)), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), h1), {==}))
  +hT = Fi.LT0(Y, Tt, Arr.V.Lt.asym(Tt, Pk.lenn(Y), lt))
  WH.RE(Arr.AR.toArr(tr), n, Y, Tt, m, Z5, hw, hd, hT, BIGW(tr, n, out, b, big, hu), t, {==}, q, h4)

def GENDH(e: Bool, +tr: Arr.D.BT, +n: U32, +out: List<&2, U32>, +b: U32, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, out, U32.to_nat(b))),
    +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat})
    -> {Ustar.header_at_x(Arr.AR.toArr(tr), t, n) == Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}} : Ustar.Hdr}:
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, out, U32.to_nat(b))
  +Tt = U32.to_nat(t)
  +lt = P2.DNL(Y, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, Tt))), Nat.is_lt(0n, Pk.lenn(BL.zeros(1024n))), True{}, Equal.cong(Ls, Bool, x => Nat.is_lt(0n, Pk.lenn(x)), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {==}))
  +hTY = Arr.V.Lt.asym(Tt, Pk.lenn(Y), lt)
  +hL2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.drop(&2, U32, Y, Tt)), Pk.lenn(BL.zeros(512n))), Nat.is_lt(Pk.lenn(BL.zeros(1024n)), Pk.lenn(BL.zeros(512n))), False{}, Equal.cong(Ls, Bool, x => Nat.is_lt(Pk.lenn(x), Pk.lenn(BL.zeros(512n))), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {==})
  GERD(tr, n, out, b, big, hu, t, hd, q, h4, P10.FIT(e, n, t, Y, Pk.lenn(BL.zeros(512n)), wf, {==}, hL2, hTY))

# the archive's end block read: WEnd, the window unchanged
def GHEND(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +eof: Bool, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G), +t: U32, +H: Nat,
    +hr: {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.hd_live(Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), p, files, out, z, W):
  (Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, eof, "in"}}, ({==}, (b, (G, (H, (GX6.GWR(tr, sd, n, eof, out, z, b, G, hu, hb0, hn0, gn), (hr, GX6.GPH(1n, 2n, G, H, p, {==}, hF))))))))

# the files written are W
def HRV(+files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), []) == W : List<&2, Tar.Wf>}) -> {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}:
  Equal.trans(List<&2, Tar.Wf>, List.reverse(&2, Tar.Wf, files), W1.wcat(List.reverse(&2, Tar.Wf, files), []), W, Equal.sym(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), []), List.reverse(&2, Tar.Wf, files), W1.wcat.nil(List.reverse(&2, Tar.Wf, files))), h2)

# The want
# --------

# at the input's end
def GHDE.m(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    +t: U32, +name: String, +data: List<&2, U32>, pk: ghpk(Arr.AR.toArr(tr), t, n, name, data, sd, True{}, p, files, out, z, W))
    -> GX1.GAD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), n, Tar.CGz{GM.up(sd), n, True{}, "in"}, p, True{}, v), p, files, out, z, W):
  match pk:
    case (+hx, k0):
      match k0:
        case (+hf, k1):
          match k1:
            case (+hz, k2):
              match k2:
                case (+hname, pp):
                  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}}, hx) : GX1.GAD(Tar.hd_live(_, n, Tar.CGz{GM.up(sd), n, True{}, "in"}, p, True{}, v), p, files, out, z, W)
                  GHMX(v, sd, n, True{}, p, files, out, z, W, tr, name, (t + Ustar.entry_len(name) - 512 : U32), BL.len(data), hname, hz, pp)

# where the window holds 32 KiB past t
def GHDF.m(+out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    +t: U32, +name: String, +data: List<&2, U32>, pk: ghpk(Arr.AR.toArr(tr), t, n, name, data, sd, False{}, p, files, out, z, W))
    -> GX1.GAD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), t, n, Tar.CGz{GM.up(sd), n, False{}, "in"}, p, True{}, v), p, files, out, z, W):
  match pk:
    case (+hx, k0):
      match k0:
        case (+hf, k1):
          match k1:
            case (+hz, k2):
              match k2:
                case (+hname, pp):
                  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}}, hx) : GX1.GAD(Tar.hd_fit(_, t, n, Tar.CGz{GM.up(sd), n, False{}, "in"}, p, True{}, v), p, files, out, z, W)
                  %Equal.sym(Bool, (U32.is_lt((t + Ustar.entry_len(name) - 512 : U32), 4294966784) && U32.is_le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n)), True{}, hf) : GX1.GAD(Tar.hd_in(_, U32.is_le(32768, t), Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}, t, n, Tar.CGz{GM.up(sd), n, False{}, "in"}, p, True{}, v), p, files, out, z, W)
                  GHMX(v, sd, n, False{}, p, files, out, z, W, tr, name, (t + Ustar.entry_len(name) - 512 : U32), BL.len(data), hname, hz, pp)

# at the input's end (gnx: n is all of Y)
def GHDE(R: List<&1, T.Member>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, +w6: {U32.to_nat(n) == Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))) : Nat},
    +t: U32, +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>},
    +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), n, Tar.CGz{GM.up(sd), n, True{}, "in"}, p, True{}, v), p, files, out, z, W):
  match R:
    case Nil{}:
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, GENDH(True{}, tr, n, out, b, big, hu, t, w6, hd, q, h4)) : GX1.GAD(Tar.hd_live(_, n, Tar.CGz{GM.up(sd), n, True{}, "in"}, p, True{}, v), p, files, out, z, W)
      GHEND(out, z, W, files, n, sd, True{}, p, v, b, G, tr, big, hu, hb0, hn0, w6, t, H, HRV(files, W, h2), hF)
    case Con{T.Member{+name, +data}, Rt}:
      GHDE.m(out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, t, name, data, GHMM(out, z, W, files, n, sd, True{}, p, b, G, tr, GX6.GWR(tr, sd, n, True{}, out, z, b, G, hu, hb0, hn0, w6), hu, hn0, big, True{}, t, w6, name, data, Rt, hd, h2, h3, H, hH, q, h4, hF))

# where the window holds 32 KiB past t
def GHDF(R: List<&1, T.Member>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(False{}, tr, GM.up(sd), n, b, out, z, G),
    +t: U32, +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>},
    +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool}, +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == True{} : Bool})
    -> GX1.GAD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), t, n, Tar.CGz{GM.up(sd), n, False{}, "in"}, p, True{}, v), p, files, out, z, W):
  match R:
    case Nil{}:
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, GENDH(False{}, tr, n, out, b, big, hu, t, hr, hd, q, h4)) : GX1.GAD(Tar.hd_fit(_, t, n, Tar.CGz{GM.up(sd), n, False{}, "in"}, p, True{}, v), p, files, out, z, W)
      GHEND(out, z, W, files, n, sd, False{}, p, v, b, G, tr, big, hu, hb0, hn0, gn, t, H, HRV(files, W, h2), hF)
    case Con{T.Member{+name, +data}, Rt}:
      GHDF.m(out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, t, name, data, GHMM(out, z, W, files, n, sd, False{}, p, b, G, tr, GX6.GWR(tr, sd, n, False{}, out, z, b, G, hu, hb0, hn0, gn), hu, hn0, big, False{}, t, hr, name, data, Rt, hd, h2, h3, H, hH, q, h4, hF))

# else the window refilled from t
def GHDN(R: List<&1, T.Member>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(False{}, tr, GM.up(sd), n, b, out, z, G),
    +t: U32, +hd: {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>},
    +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool}, +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == False{} : Bool})
    -> GX1.GAD(Tar.refill(p, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CGz{GM.up(sd), n, False{}, "in"}, True{}, v), p, files, out, z, W):
  GX4.GHRF(t, Arr.AR.toArr(tr), GM.up(sd), n, "in", p, v, files, out, z, W, big, b, G, H, {==}, tr, {==}, hb0, hn0, gn, (R, (hd, (h2, (h3, (hH, (q, h4)))))), hr, GX6.GPH(0n, 2n, G, H, p, {==}, hF), (sd, {==}))

# Exported: a header want looked at
def GHDX(eof: Bool, room: Bool, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +sd: GM.GsD, +p: Nat, +v: Bool, +b: U32, +G: Nat, +tr: Arr.D.BT, +big: {BL.large(out) == True{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(tr), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +hb0: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn0: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, gn: GX1.gnx(eof, tr, GM.up(sd), n, b, out, z, G), +t: U32, +H: Nat,
    +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == room : Bool}, pk: GX1.gwant(Tar.WHead{t}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 2n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.hd_go(eof, room, Arr.AR.toArr(tr), t, n, Tar.CGz{GM.up(sd), n, eof, "in"}, p, True{}, v), p, files, out, z, W):
  match eof, room:
    case True{}, k:
      match pk:
        case (R, _r0):
          match _r0:
            case (+hd, _r1):
              match _r1:
                case (+h2, _r2):
                  match _r2:
                    case (+h3, _r3):
                      match _r3:
                        case (+hH, _r4):
                          match _r4:
                            case (+q, +h4):
                              GHDE(R, out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, gn, t, hd, h2, h3, H, hH, q, h4, hF)
    case False{}, True{}:
      match pk:
        case (R, _r0):
          match _r0:
            case (+hd, _r1):
              match _r1:
                case (+h2, _r2):
                  match _r2:
                    case (+h3, _r3):
                      match _r3:
                        case (+hH, _r4):
                          match _r4:
                            case (+q, +h4):
                              GHDF(R, out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, gn, t, hd, h2, h3, H, hH, q, h4, hF, hr)
    case False{}, False{}:
      match pk:
        case (R, _r0):
          match _r0:
            case (+hd, _r1):
              match _r1:
                case (+h2, _r2):
                  match _r2:
                    case (+h3, _r3):
                      match _r3:
                        case (+hH, _r4):
                          match _r4:
                            case (+q, +h4):
                              GHDN(R, out, z, W, files, n, sd, p, v, b, G, tr, big, hu, hb0, hn0, gn, t, hd, h2, h3, H, hH, q, h4, hF, hr)
