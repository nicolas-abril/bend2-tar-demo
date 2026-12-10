# The plain round trip: a header want looked at in a file window (HDX, over
# hd_go): at the input's end the head is read (hd_live), where the window
# holds 32 KiB past t it is read and fits (hd_fit), else the window is
# refilled from t (px4's HRF2). A head read is the archive's end (WEnd) or
# a member's (px12's HMM), which walk_next puts (px11's CUT) or names first
# (its put pending). Generated from proof/px13.in by proof/tpl.py.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ./wk1.bend as W1
import ./px1.bend as P1
import ./px2.bend as P2
import ./px4.bend as P4
import ./px6.bend as P6
import ./px8.bend as P8
import ./px10.bend as P10
import ./px11.bend as P11
import ./px12.bend as P12

# A member's head
# ---------------

# its facts, with Rt copied (it is linear)
def HMM.r(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +tr: Arr.D.BT, pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X),
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +hnb: {Nat.is_lt(U32.to_nat(n), Lk.Bd(18n)) == True{} : Bool}, +hbig: {BL.large(X) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, X, U32.to_nat(B))),
    +name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>,
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}) == W : List<&2, Tar.Wf>},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hname: {Tar.name_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hmok: {P1.mok(Rt) == True{} : Bool},
    +H: Nat, +hH: {1n+P1.mn(Rt) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool},
    +hYd: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), Lk.Bd(29n)) == True{} : Bool}, r: P6.RDP(Rt))
    -> P12.hpk(Arr.AR.toArr(tr), t, n, name, data, B, S, p, files, X, W):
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
                      P12.HMM.k(29n, {==}, X, W, files, n, B, S, p, tr, pw, hp, hu, hn, hnb, hbig, e, t, wf, name, data, R2, T.xarchive(R3),
                        Equal.cong(List<&1, T.Member>, List<&2, U32>, z => T.xarchive(z), R3, R2, Equal.trans(List<&1, T.Member>, R3, Rt, R2, e3, Equal.sym(List<&1, T.Member>, R2, Rt, e2))),
                        Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)), BL.app(T.xmember_bytes(name, data), T.xarchive(Rt)), BL.app(T.xmember_bytes(name, data), T.xarchive(R3)), hd,
                          Equal.cong(List<&1, T.Member>, List<&2, U32>, z => BL.app(T.xmember_bytes(name, data), T.xarchive(z)), Rt, R3, Equal.sym(List<&1, T.Member>, R3, Rt, e3))),
                        Equal.trans(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(R2)}), W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}), W,
                          Equal.cong(List<&1, T.Member>, List<&2, Tar.Wf>, z => W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(z)}), R2, Rt, e2), h2),
                        hc, hname, hb, Equal.trans(Bool, P1.mok(R2), P1.mok(Rt), True{}, Equal.cong(List<&1, T.Member>, Bool, z => P1.mok(z), R2, Rt, e2), hmok),
                        H, Equal.trans(Nat, 1n+P1.mn(R2), 1n+P1.mn(Rt), H, Equal.cong(List<&1, T.Member>, Nat, z => 1n+P1.mn(z), R2, Rt, e2), hH), q, h4, hF, hYd)

# the head read, its put pending (let-free: bounds over 2^20 among the args)
def HMM(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +tr: Arr.D.BT, pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X),
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +hbig: {BL.large(X) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, X, U32.to_nat(B))), +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>,
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(Con{T.Member{name, data}, Rt}) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(Con{T.Member{name, data}, Rt})) == W : List<&2, Tar.Wf>},
    +h3: {P1.mok(Con{T.Member{name, data}, Rt}) == True{} : Bool}, +H: Nat, +hH: {P1.mn(Con{T.Member{name, data}, Rt}) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat},
    +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool})
    -> P12.hpk(Arr.AR.toArr(tr), t, n, name, data, B, S, p, files, X, W):
  HMM.r(X, W, files, n, B, S, p, tr, pw, hp, hu, hn, P8.NBD(n, hn), hbig, e, t, wf, name, data, Rt, hd, h2,
    P12.MOKc(name, data, Rt, h3), P12.MOKn(name, data, Rt, h3), P12.MOKb(name, data, Rt, h3), P12.MOKm(name, data, Rt, h3),
    H, hH, q, h4, hF, P12.XB29(List.drop(&2, U32, X, U32.to_nat(B)), P12.LGY(X, B, hbig)), P6.RDUP(Rt))

# the put pending, cut to the window
def CUTQ(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +v: Bool, +tr: Arr.D.BT,
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +name: String, +off: U32, +size: U32, pp: P1.pput(Arr.AR.toArr(tr), name, off, size, n, Tar.CFile{n, B, S, "in"}, p, files, X, W))
    -> P1.pgi(Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), files, X, W):
  match pp:
    case (pw, a0):
      match a0:
        case (+he, a1):
          match a1:
            case (+D, a2):
              match a2:
                case (+P, a3):
                  match a3:
                    case (R, a4):
                      match a4:
                        case (+h1, a5):
                          match a5:
                            case (+h2, a6):
                              match a6:
                                case (+h3, a7):
                                  match a7:
                                    case (+h4, a8):
                                      match a8:
                                        case (+H, a9):
                                          match a9:
                                            case (+hH, a10):
                                              match a10:
                                                case (+h5, a11):
                                                  match a11:
                                                    case (+q, a12):
                                                      match a12:
                                                        case (+hq, a13):
                                                          match a13:
                                                            case (+h6, +h7):
                                                              P11.CUT(X, W, files, n, B, S, p, v, tr, pw, hp, hu, hn, name, off, size, D, P, R, h1, h2, h3, h4, H, hH, h5, q, hq, h6, h7)

# walk_next on a member's head: put (cut), or its name said first
def HMX(v: Bool, +X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +tr: Arr.D.BT,
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +name: String, +off: U32, +size: U32, +hname: {Tar.name_ok(name) == True{} : Bool}, +hz: {U32.is_le(size, 2147483648) == True{} : Bool}, pp: P1.pput(Arr.AR.toArr(tr), name, off, size, n, Tar.CFile{n, B, S, "in"}, p, files, X, W))
    -> P4.PAD(Tar.hd_live(Ustar.Hdr{Arr.AR.toArr(tr), name, size, 48, off, False{}}, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  match v:
    case True{}:
      (Tar.AcGo{Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SOIn{Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}, Tar.CFile{n, B, S, "in"}, p}}},
        (Equal.trans(Tar.Act, Tar.hd_end(False{}, U32.is_le(size, 2147483648), Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, True{}), Tar.hd_end(False{}, True{}, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, True{}), Tar.AcGo{Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SOIn{Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}, Tar.CFile{n, B, S, "in"}, p}}},
          Equal.cong(Bool, Tar.Act, c => Tar.hd_end(False{}, c, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, True{}), U32.is_le(size, 2147483648), True{}, hz),
          Equal.cong(Tar.Go, Tar.Act, g => Tar.AcGo{Tar.wrap(g, Tar.CFile{n, B, S, "in"}, p)}, Tar.walk_emit(True{}, True{}, True{}, 0n, Arr.AR.toArr(tr), name, size, off, n), Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{0n, Arr.AR.toArr(tr), name, off, size, n, True{}, True{}}}, W1.EMITv(0n, Arr.AR.toArr(tr), name, size, off, n, hname))),
        ({==}, ({==}, pp))))
    case False{}:
      (Tar.AcGo{Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CFile{n, B, S, "in"}, p, True{}, False{})},
        (Equal.trans(Tar.Act, Tar.hd_end(False{}, U32.is_le(size, 2147483648), Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, False{}), Tar.hd_end(False{}, True{}, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, False{}), Tar.AcGo{Tar.cut(Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, off, size, n, Tar.CFile{n, B, S, "in"}, p, True{}, False{})},
          Equal.cong(Bool, Tar.Act, c => Tar.hd_end(False{}, c, Arr.AR.toArr(tr), name, size, 48, off, n, Tar.CFile{n, B, S, "in"}, p, True{}, False{}), U32.is_le(size, 2147483648), True{}, hz),
          Equal.cong(Tar.Go, Tar.Act, g => Tar.AcGo{Tar.wrap(g, Tar.CFile{n, B, S, "in"}, p)}, Tar.walk_emit(True{}, True{}, False{}, 0n, Arr.AR.toArr(tr), name, size, off, n), Tar.Go{Tar.QPut{name, Arr.AR.toArr(tr), (off + 512 : U32), size}, Tar.SXPut{0n, off, size, n, True{}, False{}}}, W1.EMIT(0n, Arr.AR.toArr(tr), name, size, off, n, hname))),
        CUTQ(X, W, files, n, B, S, p, False{}, tr, hp, hu, hn, name, off, size, pp)))

# The archive's end
# -----------------

def ENDH(e: Bool, +X: List<&2, U32>, +B: U32, +tr: Arr.D.BT, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +n: U32, +t: U32, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hbig: {BL.large(X) == True{} : Bool}, wf: P10.wfit(e, n, t, List.drop(&2, U32, X, U32.to_nat(B))),
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == BL.zeros(1024n) : List<&2, U32>}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat})
    -> {Ustar.header_at_x(Arr.AR.toArr(tr), t, n) == Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}} : Ustar.Hdr}:
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, X, U32.to_nat(B))
  +Tt = U32.to_nat(t)
  +lt = P2.DNL(Y, Tt, Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(List.drop(&2, U32, Y, Tt))), Nat.is_lt(0n, Pk.lenn(BL.zeros(1024n))), True{}, Equal.cong(Ls, Bool, z => Nat.is_lt(0n, Pk.lenn(z)), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {==}))
  +hTY = Arr.V.Lt.asym(Tt, Pk.lenn(Y), lt)
  +hL2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.drop(&2, U32, Y, Tt)), Pk.lenn(BL.zeros(512n))), Nat.is_lt(Pk.lenn(BL.zeros(1024n)), Pk.lenn(BL.zeros(512n))), False{}, Equal.cong(Ls, Bool, z => Nat.is_lt(Pk.lenn(z), Pk.lenn(BL.zeros(512n))), List.drop(&2, U32, Y, Tt), BL.zeros(1024n), hd), {==})
  P10.ERD(X, B, tr, hp, n, t, hn, hu, hbig, hd, q, h4, P10.FIT(e, n, t, Y, Pk.lenn(BL.zeros(512n)), wf, {==}, hL2, hTY))

def HEND(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +v: Bool, +tr: Arr.D.BT, pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X), +t: U32,
    +hr: {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}, +hp0: {Nat.is_lt(0n, p) == True{} : Bool})
    -> P4.PAD(Tar.hd_live(Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  (Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}}, ({==}, (pw, (hr, hp0))))

# the files written are W
def HRV(+files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), []) == W : List<&2, Tar.Wf>}) -> {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}:
  Equal.trans(List<&2, Tar.Wf>, List.reverse(&2, Tar.Wf, files), W1.wcat(List.reverse(&2, Tar.Wf, files), []), W, Equal.sym(List<&2, Tar.Wf>, W1.wcat(List.reverse(&2, Tar.Wf, files), []), List.reverse(&2, Tar.Wf, files), W1.wcat.nil(List.reverse(&2, Tar.Wf, files))), h2)

# The want
# --------

# at the input's end
def HDE.m(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +v: Bool, +tr: Arr.D.BT,
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +t: U32, +name: String, +data: List<&2, U32>, pk: P12.hpk(Arr.AR.toArr(tr), t, n, name, data, B, S, p, files, X, W))
    -> P4.PAD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  match pk:
    case (+hx, k0):
      match k0:
        case (+hf, k1):
          match k1:
            case (+hz, k2):
              match k2:
                case (+hname, pp):
                  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}}, hx) : P4.PAD(Tar.hd_live(_, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W)
                  HMX(v, X, W, files, n, B, S, p, tr, hp, hu, hn, name, (t + Ustar.entry_len(name) - 512 : U32), BL.len(data), hname, hz, pp)

def HDE(R: List<&1, T.Member>, +X: List<&2, U32>, +n: U32, +B: U32, +S: U32, +tr: Arr.D.BT, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +w5: {U32.is_le((S - B : U32), n) == True{} : Bool}, +w6: {U32.to_nat(n) == Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))) : Nat}, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +v: Bool, +t: U32, +hbig: {BL.large(X) == True{} : Bool}, +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool})
    -> P4.PAD(Tar.hd_live(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  match R:
    case Nil{}:
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, ENDH(True{}, X, B, tr, hp, n, t, hn, hu, hbig, w6, hd, q, h4)) : P4.PAD(Tar.hd_live(_, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W)
      HEND(X, W, files, n, B, S, p, v, tr, P8.PWB(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, True{}, w5, w6), t, HRV(files, W, h2), P10.POS(P1.q4(Nat.add(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H)), p, hF))
    case Con{T.Member{+name, +data}, Rt}:
      HDE.m(X, W, files, n, B, S, p, v, tr, hp, hu, hn, t, name, data, HMM(X, W, files, n, B, S, p, tr, P8.PWB(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, True{}, w5, w6), hp, hu, hn, hbig, True{}, t, w6, name, data, Rt, hd, h2, h3, H, hH, q, h4, hF))

# where the window holds 32 KiB past t
def HDF.m(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U32, +S: U32, +p: Nat, +v: Bool, +tr: Arr.D.BT,
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +t: U32, +name: String, +data: List<&2, U32>, pk: P12.hpk(Arr.AR.toArr(tr), t, n, name, data, B, S, p, files, X, W))
    -> P4.PAD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  match pk:
    case (+hx, k0):
      match k0:
        case (+hf, k1):
          match k1:
            case (+hz, k2):
              match k2:
                case (+hname, pp):
                  %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}}, hx) : P4.PAD(Tar.hd_fit(_, t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W)
                  %Equal.sym(Bool, (U32.is_lt((t + Ustar.entry_len(name) - 512 : U32), 4294966784) && U32.is_le(((t + Ustar.entry_len(name) - 512 : U32) + 512 : U32), n)), True{}, hf) : P4.PAD(Tar.hd_in(_, U32.is_le(32768, t), Arr.AR.toArr(tr), name, BL.len(data), 48, (t + Ustar.entry_len(name) - 512 : U32), False{}, t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W)
                  HMX(v, X, W, files, n, B, S, p, tr, hp, hu, hn, name, (t + Ustar.entry_len(name) - 512 : U32), BL.len(data), hname, hz, pp)

def HDF(R: List<&1, T.Member>, +X: List<&2, U32>, +n: U32, +B: U32, +S: U32, +tr: Arr.D.BT, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +w5: {U32.is_le((S - B : U32), n) == False{} : Bool}, w6: P1.wmd(False{}, n, U32.to_nat(n), Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +v: Bool, +t: U32, +hbig: {BL.large(X) == True{} : Bool},
    +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == True{} : Bool}, +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool})
    -> P4.PAD(Tar.hd_fit(Ustar.header_at_x(Arr.AR.toArr(tr), t, n), t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
  match R:
    case Nil{}:
      %Equal.sym(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(tr), t, n), Ustar.Hdr{Arr.AR.toArr(tr), SNil{}, 0, 0, t, True{}}, ENDH(False{}, X, B, tr, hp, n, t, hn, hu, hbig, hr, hd, q, h4)) : P4.PAD(Tar.hd_fit(_, t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W)
      HEND(X, W, files, n, B, S, p, v, tr, P8.PWB(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, False{}, w5, w6), t, HRV(files, W, h2), P10.POS(P1.q4(Nat.add(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H)), p, hF))
    case Con{T.Member{+name, +data}, Rt}:
      HDF.m(X, W, files, n, B, S, p, v, tr, hp, hu, hn, t, name, data, HMM(X, W, files, n, B, S, p, tr, P8.PWB(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, False{}, w5, w6), hp, hu, hn, hbig, False{}, t, hr, name, data, Rt, hd, h2, h3, H, hH, q, h4, hF))

# else the window refilled from t
def HDN.n(+X: List<&2, U32>, +n: U32, +B: U32, +S: U32, +tr: Arr.D.BT, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +v: Bool, +t: U32, -R: List<&1, T.Member>, +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, np: Sigma<&1, &1, Nat, T1 => {U32.to_nat(t) == 1n+T1 : Nat}>, wq: Sigma<&1, &1, Nat, q => {P1.q4(q) == U32.to_nat(Tar.wcap()) : Nat}>, r: P6.RDP(R))
    -> P4.PAD(Tar.refill(p, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), p, files, X, W):
  match np:
    case (+T1, +ht):
      match wq:
        case (+qw, +hqw):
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
                              P4.HRF2(X, W, files, S, B, n, t, T1, p, v, tr, R2, R, e2,
                                Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(T.xarchive(R))), Nat.is_lt(0n, Pk.lenn(T.xarchive(R3))), True{}, Equal.cong(List<&1, T.Member>, Bool, z => Nat.is_lt(0n, Pk.lenn(T.xarchive(z))), R, R3, Equal.sym(List<&1, T.Member>, R3, R, e3)), P2.XAL(R3)),
                                qw, hqw, H, hH, hp, hS1, hS2, hB, hX, ht, hd, h2, h3, hF)

def HDN.m(+X: List<&2, U32>, +n: U32, +B: U32, +S: U32, +tr: Arr.D.BT, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +v: Bool, +t: U32, +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == False{} : Bool}, R: List<&1, T.Member>, +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, +h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 1n), 1n+p) == True{} : Bool}, w6: P1.wmd(False{}, n, U32.to_nat(n), Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))),
    wq: Sigma<&1, &1, Nat, q => {P1.q4(q) == U32.to_nat(Tar.wcap()) : Nat}>)
    -> P4.PAD(Tar.refill(p, Tar.WHead{t}, t, Arr.AR.toArr(tr), Tar.CFile{n, B, S, "in"}, True{}, v), p, files, X, W):
  match w6:
    case (+q6, w0):
      match w0:
        case (+e6, w1):
          match w1:
            case (+h32, +hb6):
              HDN.n(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, files, W, p, v, t, R, hd, h2, h3, H, hH, q, h4, hF, P4.TPOS(n, t, h32, hr), wq, P6.RDUP(R))

# a header want looked at
def HDX(eof: Bool, room: Bool, +X: List<&2, U32>, +n: U32, +B: U32, +S: U32, +tr: Arr.D.BT, +hS1: {S == BL.len(X) : U32}, +hS2: {U32.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +w5: {U32.is_le((S - B : U32), n) == eof : Bool}, w6: P1.wmd(eof, n, U32.to_nat(n), Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))), +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +v: Bool, +t: U32, +hbig: {BL.large(X) == True{} : Bool},
    +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == room : Bool}, pk: P1.pwant(Tar.WHead{t}, files, List.drop(&2, U32, X, U32.to_nat(B)), n, 1n+p, W))
    -> P4.PAD(Tar.hd_go(eof, room, Arr.AR.toArr(tr), t, n, Tar.CFile{n, B, S, "in"}, p, True{}, v), p, files, X, W):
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
                        case (+H, _r4):
                          match _r4:
                            case (+hH, _r5):
                              match _r5:
                                case (+q, _r6):
                                  match _r6:
                                    case (+h4, +hF):
                                      HDE(R, X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, w5, w6, files, W, p, v, t, hbig, hd, h2, h3, H, hH, q, h4, hF)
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
                        case (+H, _r4):
                          match _r4:
                            case (+hH, _r5):
                              match _r5:
                                case (+q, _r6):
                                  match _r6:
                                    case (+h4, +hF):
                                      HDF(R, X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, w5, w6, files, W, p, v, t, hbig, hr, hd, h2, h3, H, hH, q, h4, hF)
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
                        case (+H, _r4):
                          match _r4:
                            case (+hH, _r5):
                              match _r5:
                                case (+q, _r6):
                                  match _r6:
                                    case (+h4, +hF):
                                      HDN.m(X, n, B, S, tr, hS1, hS2, hB, hX, hn, hp, hu, files, W, p, v, t, hr, R, hd, h2, h3, H, hH, q, h4, hF, w6, P1.WC4())
