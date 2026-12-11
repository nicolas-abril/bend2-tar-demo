# The plain round trip, a member's head in the window (the WHead want,
# R = a member then Rt): ustar reads it (WH.RH: the window holds it whole,
# px10's FIT), its size is its data's length (|data| <= |Y| < 2^64: SZY),
# and its put is pending (pput) with the data from off + 512, the fuel one
# member lower (PHM); walk_next then puts it (px11's CUT) or says its name
# first.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./fi.bend as Fi
import ./fs1.bend as F1
import ./gl.bend as GL
import ./rw.bend as RW
import ./wh.bend as WH
import ./wk1.bend as W1
import ./wkx.bend as Wx
import ./px1.bend as P1
import ./px2.bend as P2
import ./px7.bend as P7
import ./px10.bend as P10
import ../../bend2-libs/ustar/proof/hx.bend as HXL

# Numbers
# -------

# n <= w < c: n < c (c kept abstract)
def LEL(+n: U32, +w: U32, +c: U32, +h1: {U32.is_le(n, w) == True{} : Bool}, +h2: {U32.is_lt(w, c) == True{} : Bool}) -> {U32.is_lt(n, c) == True{} : Bool}:
  +N = U32.to_nat(n)
  +Wn = U32.to_nat(w)
  +nw = W1.not.t(Nat.is_lt(Wn, N), Equal.trans(Bool, Bool.not(Nat.is_lt(Wn, N)), U32.is_le(n, w), True{}, Equal.sym(Bool, U32.is_le(n, w), Bool.not(Nat.is_lt(Wn, N)), Arr.BP.U.le(n, w)), h1))
  Equal.trans(Bool, U32.is_lt(n, c), Nat.is_lt(N, U32.to_nat(c)), True{}, Arr.AR.u32.lt(n, c), Nt.ltB(N, Wn, U32.to_nat(c), Nt.nlt.le(N, Wn, nw), P2.UNT(w, c, True{}, h2)))

# the head's offset field: (t + el) - 512 is TE - 512
def OFS(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: U32, +el: U32, +E: Nat, +he: {U32.to_nat(el) == E : Nat}, +h512: {Nat.is_lt(E, 512n) == False{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(t), E), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat(((t + el : U32) - 512 : U32)) == Nat.sub(Nat.add(U32.to_nat(t), E), 512n) : Nat}:
  +Tt = U32.to_nat(t)
  +TE = Nat.add(Tt, E)
  +u1 = Lk.uadd(d, h2, t, el, Tt, E, {==}, he, hB)
  +ge = Nt.le.flip(512n, TE, Nt.le.trans(512n, E, TE, Nt.nlt.le(512n, E, h512), Nt.le.addl(Tt, E)))
  Equal.trans(Nat, U32.to_nat(((t + el : U32) - 512 : U32)), Nat.sub(U32.to_nat((t + el : U32)), U32.to_nat(512)), Nat.sub(TE, 512n),
    Arr.BP.U.sub((t + el : U32), 512, Equal.trans(Bool, Nat.is_lt(U32.to_nat((t + el : U32)), U32.to_nat(512)), Nat.is_lt(TE, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat((t + el : U32)), TE, u1), ge)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), U32.to_nat((t + el : U32)), TE, u1))

# ... below n when TE <= n
def OLT(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: U32, +el: U32, +E: Nat, +he: {U32.to_nat(el) == E : Nat}, +h512: {Nat.is_lt(E, 512n) == False{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(t), E), Lk.Bd(d)) == True{} : Bool},
    +N: Nat, +hN: {Nat.is_lt(N, Nat.add(U32.to_nat(t), E)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(((t + el : U32) - 512 : U32)), N) == True{} : Bool}:
  +TE = Nat.add(U32.to_nat(t), E)
  +x = Nat.sub(TE, 512n)
  +ge = Nt.le.flip(512n, TE, Nt.le.trans(512n, E, TE, Nt.nlt.le(512n, E, h512), Nt.le.addl(U32.to_nat(t), E)))
  +eb = Equal.trans(Nat, Nat.add(x, 512n), Nat.add(512n, x), TE, Arr.C4.Nat.add_comm(x, 512n), Arr.V.Sub.back(TE, 512n, ge))
  +l1 = Equal.trans(Bool, Nat.is_lt(x, TE), Nat.is_lt(Nat.add(x, 0n), Nat.add(x, 512n)), True{},
    Equal.trans(Bool, Nat.is_lt(x, TE), Nat.is_lt(x, Nat.add(x, 512n)), Nat.is_lt(Nat.add(x, 0n), Nat.add(x, 512n)), Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), TE, Nat.add(x, 512n), Equal.sym(Nat, Nat.add(x, 512n), TE, eb)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(x, 512n)), x, Nat.add(x, 0n), Equal.sym(Nat, Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x)))),
    Nt.lt.addl(x, 0n, 512n, {==}))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(((t + el : U32) - 512 : U32)), N), Nat.is_lt(x, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), U32.to_nat(((t + el : U32) - 512 : U32)), x, OFS(d, h2, t, el, E, he, h512, hB)),
    Nt.lt.le(TE, x, N, l1, Nt.nlt.le(TE, N, hN)))

# a member lower: the fuel past phase 4
def PHM(+D: Nat, +H: Nat, +p: Nat, +h: {Nat.is_lt(P1.ph(D, 1n+H, 1n), 1n+p) == True{} : Bool}) -> {Nat.is_lt(P1.ph(D, H, 4n), p) == True{} : Bool}:
  +x = Nat.add(D, H)
  +Qx = P1.q4(x)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(P1.q4(1n+x), 1n), 1n+p), Nat.is_lt(Nat.add(P1.q4(Nat.add(D, 1n+H)), 1n), 1n+p), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P1.q4(z), 1n), 1n+p), 1n+x, Nat.add(D, 1n+H), Equal.sym(Nat, Nat.add(D, 1n+H), 1n+x, Arr.C4.Nat.add_succ(D, H))), h)
  +e2 = Equal.trans(Nat, Nat.add(Qx, 4n), Nat.add(4n, Qx), 3n+Nat.add(Qx, 1n), Arr.C4.Nat.add_comm(Qx, 4n), Equal.cong(Nat, Nat, z => 3n+z, 1n+Qx, Nat.add(Qx, 1n), Equal.sym(Nat, Nat.add(Qx, 1n), 1n+Qx, Arr.C4.Nat.add_comm(Qx, 1n))))
  Nt.lt.sub(Nat.add(Qx, 4n), 3n+Nat.add(Qx, 1n), p, e2, h1)

# Lengths
# -------

# the member's bytes end within Y
def SUMB(+Y: List<&2, U32>, +t: U32, +name: String, +data: List<&2, U32>, +xr: List<&2, U32>, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool},
    +hd: {List.drop(&2, U32, Y, U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), xr) : List<&2, U32>},
    +hT: {Pk.lenn(List.take(&2, U32, Y, U32.to_nat(t))) == U32.to_nat(t) : Nat})
    -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(U32.to_nat(t), U32.to_nat(Ustar.entry_len(name, T.size_of(data)))), Pk.lenn(data)), U32.to_nat(Ustar.padding(T.size_of(data)))), 1n+Pk.lenn(Y)) == True{} : Bool}:
  -Ls = List<&2, U32>
  +pre = List.take(&2, U32, Y, U32.to_nat(t))
  +xm = T.xmember_bytes(name, data)
  +E = U32.to_nat(Ustar.entry_len(name, T.size_of(data)))
  +P = U32.to_nat(Ustar.padding(T.size_of(data)))
  +eY = Equal.trans(Ls, BL.app(BL.app(pre, xm), xr), BL.app(pre, BL.app(xm, xr)), Y, Lk.app.assoc(pre, xm, xr),
    Equal.trans(Ls, BL.app(pre, BL.app(xm, xr)), BL.app(pre, List.drop(&2, U32, Y, U32.to_nat(t))), Y, Equal.cong(Ls, Ls, z => BL.app(pre, z), BL.app(xm, xr), List.drop(&2, U32, Y, U32.to_nat(t)), Equal.sym(Ls, List.drop(&2, U32, Y, U32.to_nat(t)), BL.app(xm, xr), hd)), P7.TDS(Y, U32.to_nat(t))))
  +eL = Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(pre, xm)), Pk.lenn(xr)), Pk.lenn(BL.app(BL.app(pre, xm), xr)), Pk.lenn(Y), Equal.sym(Nat, Pk.lenn(BL.app(BL.app(pre, xm), xr)), Nat.add(Pk.lenn(BL.app(pre, xm)), Pk.lenn(xr)), Lk.lenn.app(BL.app(pre, xm), xr)), Equal.cong(Ls, Nat, z => Pk.lenn(z), BL.app(BL.app(pre, xm), xr), Y, eY))
  +le = Nt.le.rwb(Pk.lenn(BL.app(pre, xm)), Nat.add(Pk.lenn(BL.app(pre, xm)), Pk.lenn(xr)), Pk.lenn(Y), eL, Nt.le.addr(Pk.lenn(BL.app(pre, xm)), Pk.lenn(xr)))
  +eP = Equal.trans(Nat, Pk.lenn(BL.app(pre, xm)), Nat.add(Nat.add(Nat.add(Pk.lenn(pre), E), Pk.lenn(data)), Pk.lenn(BL.zeros(P))), Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), P), Wx.XLP(pre, name, data, hc, hb),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Pk.lenn(pre), E), Pk.lenn(data)), Pk.lenn(BL.zeros(P))), Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), Pk.lenn(BL.zeros(P))), Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), P),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.add(z, E), Pk.lenn(data)), Pk.lenn(BL.zeros(P))), Pk.lenn(pre), U32.to_nat(t), hT),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), z), Pk.lenn(BL.zeros(P)), P, Lk.lenn.zeros(P))))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), P), 1n+Pk.lenn(Y)), Nat.is_lt(Pk.lenn(BL.app(pre, xm)), 1n+Pk.lenn(Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Pk.lenn(Y)), Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), P), Pk.lenn(BL.app(pre, xm)), Equal.sym(Nat, Pk.lenn(BL.app(pre, xm)), Nat.add(Nat.add(Nat.add(U32.to_nat(t), E), Pk.lenn(data)), P), eP)), le)

# the member's size is its length (|data| <= |Y| = to_nat(S) < 2^64)
def SZY(+data: List<&2, U32>, +Y: List<&2, U32>, +S: U64.U64, +hd: {Nat.is_lt(Pk.lenn(data), 1n+Pk.lenn(Y)) == True{} : Bool}, +hY: {U64.to_nat(S) == Pk.lenn(Y) : Nat})
    -> {U64.to_nat(T.size_of(data)) == Pk.lenn(data) : Nat}:
  +Bg = U64.up(64n, 1n)
  +hYB = Nt.lt.rw(Pk.lenn(Y), U64.to_nat(S), Bg, Equal.sym(Nat, U64.to_nat(S), Pk.lenn(Y), hY), UP.VAL(S))
  +hbB = Nt.lelt(Pk.lenn(data), Pk.lenn(Y), Bg, hd, hYB)
  +eL = GL.LL(data)
  +N = List.length(&2, U32, data)
  +hlB = Nt.lt.rw(N, Pk.lenn(data), Bg, Equal.sym(Nat, Pk.lenn(data), N, eL), hbB)
  Equal.trans(Nat, U64.to_nat(T.size_of(data)), U64.to_nat(U64.from_nat(N)), Pk.lenn(data), Equal.cong(U64.U64, Nat, z => U64.to_nat(z), T.size_of(data), U64.from_nat(N), {==}),
    Equal.trans(Nat, U64.to_nat(U64.from_nat(N)), N, Pk.lenn(data), UP.FROMNAT(N, hlB), Equal.sym(Nat, Pk.lenn(data), N, eL)))

# The head read
# -------------

# the head's offset field, and what the member brings: its head as read,
# that its head fits the window, its size, its name, its put pending
def hpk(-a: Array<U32>, +t: U32, +n: U32, +name: String, +data: List<&2, U32>, +B: U64.U64, +S: U64.U64, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, {Ustar.header_at_x(a, t, n) == Ustar.Hdr{a, name, T.size_of(data), 48, (t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32), False{}} : Ustar.Hdr}, hx =>
  Sigma<&1, &1, {(U32.is_lt((t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32), 4294966784) && U32.is_le(((t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32) + 512 : U32), n)) == True{} : Bool}, hf =>
  Sigma<&1, &1, {Tar.name_ok(name) == True{} : Bool}, hm =>
  Sigma<&1, &1, {U32.is_lt(65536, Ustar.slen(name, 0)) == False{} : Bool}, hl =>
  P1.pput(a, name, (t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32), T.size_of(data), n, Tar.CFile{n, B, S, "in"}, F, files, X, W)>>>>

# a name of at most 4096 bytes passes hd_name's check (65536)
def SL64(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.is_lt(65536, Ustar.slen(name, 0)) == False{} : Bool}:
  +s = Ustar.slen(name, 0)
  +T = U32.to_nat(65536)
  +L = String.length(name)
  +h2 = Nt.lt.sub(4097n, U32.to_nat(4097), T, {==}, P2.UNT(4097, 65536, True{}, {==}))
  +h4 = Arr.V.Lt.asym(L, T, Arr.BP.lt.trans(L, 4097n, T, hb, h2))
  +h5 = Equal.trans(Bool, Nat.is_lt(T, U32.to_nat(s)), Nat.is_lt(T, L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(T, z), U32.to_nat(s), L, HXL.NLN(name, hb)), h4)
  Equal.trans(Bool, U32.is_lt(65536, s), Nat.is_lt(T, U32.to_nat(s)), False{}, Arr.AR.u32.lt(65536, s), h5)

# Bool.and's sides, the right one erased
def AL(p: Bool, -q: Bool, +h: {Bool.and(p, q) == True{} : Bool}) -> {p == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def AR(p: Bool, -q: Bool, +h: {Bool.and(p, q) == True{} : Bool}) -> {q == True{} : Bool}:
  match p:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({q == True{} : Bool}, h)

# mok of a member then Rt: its facts
def MOKc(+name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>, +hm: {Bool.and(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))))) == True{} : Bool}) -> {T.nchars_ok(name) == True{} : Bool}:
  AL(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)))), hm)

def MOKn(+name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>, +hm: {Bool.and(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))))) == True{} : Bool}) -> {Tar.name_ok(name) == True{} : Bool}:
  AL(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)), AR(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))), AR(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)))), hm)))

def MOKb(+name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>, +hm: {Bool.and(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))))) == True{} : Bool}) -> {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}:
  AL(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt), AR(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)), AR(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))), AR(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)))), hm))))

def MOKm(+name: String, +data: List<&2, U32>, -Rt: List<&1, T.Member>, +hm: {Bool.and(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))))) == True{} : Bool}) -> {P1.mok(Rt) == True{} : Bool}:
  AR(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt), AR(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)), AR(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt))), AR(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), P1.mok(Rt)))), hm))))

def HMM.k(+X: List<&2, U32>, +W: List<&2, Tar.Wf>, +files: List<&2, Tar.Wf>, +n: U32, +B: U64.U64, +S: U64.U64, +p: Nat, +o: U64.U64, +tr: Arr.D.BT, pw: P1.pwin(Arr.AR.toArr(tr), n, B, S, "in", X),
    +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, +hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool},
    +hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool},
    +hnb: {Nat.is_lt(U32.to_nat(n), Lk.Bd(18n)) == True{} : Bool}, e: Bool, +t: U32, wf: P10.wfit(e, n, t, List.drop(&2, U32, X, U64.to_nat(B))),
    +name: String, +data: List<&2, U32>, Rt: List<&1, T.Member>, +xr: List<&2, U32>, +exr: {xr == T.xarchive(Rt) : List<&2, U32>},
    +hd: {List.drop(&2, U32, List.drop(&2, U32, X, U64.to_nat(B)), U32.to_nat(t)) == BL.app(T.xmember_bytes(name, data), xr) : List<&2, U32>},
    +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, data}, W1.wfs(Rt)}) == W : List<&2, Tar.Wf>},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hname: {Tar.name_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hmok: {P1.mok(Rt) == True{} : Bool},
    +H: Nat, +hH: {1n+P1.mn(Rt) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, +hF: {Nat.is_lt(P1.ph(Pk.lenn(List.drop(&2, U32, X, U64.to_nat(B))), H, 1n), 1n+P1.bud(p, o)) == True{} : Bool})
    -> hpk(Arr.AR.toArr(tr), t, n, name, data, B, S, P1.bud(p, o), files, X, W):
  -Ls = List<&2, U32>
  +Y = List.drop(&2, U32, X, U64.to_nat(B))
  +Tt = U32.to_nat(t)
  +N = U32.to_nat(n)
  +sz = T.size_of(data)
  +HB = BL.str_bytes(Ustar.entry_head(name, sz))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +P = U32.to_nat(Ustar.padding(sz))
  +el = Ustar.entry_len(name, sz)
  +E = U32.to_nat(el)
  +LH = Pk.lenn(HB)
  +ld = Pk.lenn(data)
  +Q = BL.app(BL.app(data, PD), xr)
  +lq = Pk.lenn(Q)
  +DY = List.drop(&2, U32, Y, Tt)
  +OF = (t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32)
  +hdq = Equal.trans(Ls, DY, BL.app(BL.app(HB, BL.app(data, PD)), xr), BL.app(HB, Q), hd, Lk.app.assoc(HB, BL.app(data, PD), xr))
  +eLH = Wx.EHL(name, sz, hc, hb)
  +hL1 = Equal.trans(Bool, Nat.is_lt(LH, 10240n), Nat.is_lt(E, 10240n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 10240n), LH, E, eLH), Wx.XEU(Ustar.needs_x(name, sz), name, sz, hb))
  +eDQ = Equal.trans(Nat, Pk.lenn(DY), Pk.lenn(BL.app(HB, Q)), Nat.add(LH, lq), Equal.cong(Ls, Nat, z => Pk.lenn(z), DY, BL.app(HB, Q), hdq), Lk.lenn.app(HB, Q))
  +hL2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(DY), LH), Nat.is_lt(Nat.add(LH, lq), LH), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, LH), Pk.lenn(DY), Nat.add(LH, lq), eDQ), Nt.le.flip(LH, Nat.add(LH, lq), Nt.le.addr(LH, lq)))
  +h512 = Wx.XEL(Ustar.needs_x(name, sz), name, sz, hb)
  +hLp = Nt.lt.le(512n, 0n, LH, {==}, Nt.nlt.le(512n, LH, Equal.trans(Bool, Nat.is_lt(LH, 512n), Nat.is_lt(E, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), LH, E, eLH), h512)))
  +hDp = Nt.lt.le(LH, 0n, Pk.lenn(DY), hLp, Nt.nlt.le(LH, Pk.lenn(DY), hL2))
  +hTY = Arr.V.Lt.asym(Tt, Pk.lenn(Y), P2.DNL(Y, Tt, hDp))
  +hT = Fi.LT0(Y, Tt, hTY)
  +hfit = P10.FIT(e, n, t, Y, LH, wf, hL1, hL2, hTY)
  +m = Nat.sub(N, Nat.add(Tt, LH))
  +hw = Equal.trans(Ls, BL.unpack(Arr.AR.toArr(tr), n), List.take(&2, U32, Y, N), List.take(&2, U32, Y, Nat.add(Tt, Nat.add(LH, m))), P10.UNP(tr, hp, n, Y, hn, hu),
    Equal.cong(Nat, Ls, z => List.take(&2, U32, Y, z), N, Nat.add(Tt, Nat.add(LH, m)), P10.NTL(N, Tt, LH, hfit)))
  +hx = WH.RH(Arr.AR.toArr(tr), n, Y, Tt, m, name, sz, Q, hw, hdq, hT, P10.BIG(Y, tr, hp, n, hn, hu), t, {==}, q, h4, hc, hb)
  +hTE = Equal.trans(Bool, Nat.is_lt(N, Nat.add(Tt, E)), Nat.is_lt(N, Nat.add(Tt, LH)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, Nat.add(Tt, z)), E, LH, Equal.sym(Nat, LH, E, eLH)), hfit)
  +hB18 = Nt.ltB(Nat.add(Tt, E), N, Lk.Bd(18n), Nt.nlt.le(Nat.add(Tt, E), N, hTE), hnb)
  +eo = P10.OFF5(18n, {==}, t, el, E, {==}, h512, hB18)
  +h6 = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat((OF + 512 : U32))), Nat.is_lt(N, Nat.add(Tt, E)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat((OF + 512 : U32)), Nat.add(Tt, E), eo), hTE)
  +h1 = Equal.trans(Ls, List.drop(&2, U32, Y, U32.to_nat((OF + 512 : U32))), List.drop(&2, U32, Y, Nat.add(Tt, E)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Nat, Ls, z => List.drop(&2, U32, Y, z), U32.to_nat((OF + 512 : U32)), Nat.add(Tt, E), eo),
    Equal.trans(Ls, List.drop(&2, U32, Y, Nat.add(Tt, E)), List.drop(&2, U32, Y, Nat.add(Tt, LH)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Nat, Ls, z => List.drop(&2, U32, Y, Nat.add(Tt, z)), E, LH, Equal.sym(Nat, LH, E, eLH)),
      Equal.trans(Ls, List.drop(&2, U32, Y, Nat.add(Tt, LH)), List.drop(&2, U32, DY, LH), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.sym(Ls, List.drop(&2, U32, DY, LH), List.drop(&2, U32, Y, Nat.add(Tt, LH)), F1.dd(Y, Tt, LH)),
        Equal.trans(Ls, List.drop(&2, U32, DY, LH), List.drop(&2, U32, BL.app(HB, Q), LH), BL.app(data, BL.app(PD, T.xarchive(Rt))), Equal.cong(Ls, Ls, z => List.drop(&2, U32, z, LH), DY, BL.app(HB, Q), hdq),
          Equal.trans(Ls, List.drop(&2, U32, BL.app(HB, Q), LH), Q, BL.app(data, BL.app(PD, T.xarchive(Rt))), RW.DA(HB, Q),
            Equal.trans(Ls, Q, BL.app(data, BL.app(PD, xr)), BL.app(data, BL.app(PD, T.xarchive(Rt))), Lk.app.assoc(data, PD, xr), Equal.cong(Ls, Ls, z => BL.app(data, BL.app(PD, z)), xr, T.xarchive(Rt), exr)))))))
  +SUM = Nat.add(Nat.add(Nat.add(Tt, E), ld), P)
  +hSY = SUMB(Y, t, name, data, xr, hc, hb, hd, hT)
  +hDY = Nt.le.trans(ld, SUM, Pk.lenn(Y), Nt.le.trans(ld, Nat.add(Nat.add(Tt, E), ld), SUM, Nt.le.addl(Nat.add(Tt, E), ld), Nt.le.addr(Nat.add(Nat.add(Tt, E), ld), P)), hSY)
  +hsz = SZY(data, Y, U64.sub(S, B), hDY, P2.SUBD(X, S, B, hS, hB))
  +q2 = Nat.add(Nat.add(q, Wx.qE(Ustar.needs_x(name, sz), name, sz)), Pk.q4(Nat.add(U64.to_nat(sz), P)))
  +hq2 = Equal.trans(Nat, P1.q4(q2), Nat.add(Nat.add(Nat.add(Tt, E), ld), P), Nat.add(Nat.add(U32.to_nat((OF + 512 : U32)), ld), P), Wx.XQ(q, Tt, h4, name, hb, sz, ld, hsz, P, {==}),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, ld), P), Nat.add(Tt, E), U32.to_nat((OF + 512 : U32)), Equal.sym(Nat, U32.to_nat((OF + 512 : U32)), Nat.add(Tt, E), eo)))
  +H1 = P1.pr(H)
  +eH = Equal.trans(Nat, 1n+P1.pr(H), 1n+P1.mn(Rt), H, Equal.cong(Nat, Nat, z => 1n+P1.pr(z), H, 1n+P1.mn(Rt), Equal.sym(Nat, 1n+P1.mn(Rt), H, hH)), hH)
  +hH1 = Equal.cong(Nat, Nat, z => P1.pr(z), 1n+P1.mn(Rt), H, hH)
  +h7 = PHM(Pk.lenn(Y), H1, P1.bud(p, o), Equal.trans(Bool, Nat.is_lt(P1.ph(Pk.lenn(Y), 1n+H1, 1n), 1n+P1.bud(p, o)), Nat.is_lt(P1.ph(Pk.lenn(Y), H, 1n), 1n+P1.bud(p, o)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P1.ph(Pk.lenn(Y), z, 1n), 1n+P1.bud(p, o)), 1n+H1, H, eH), hF))
  +lt1 = OLT(18n, {==}, t, el, E, {==}, h512, hB18, N, hTE)
  +ho = P10.LTT(OF, n, 4294966784, lt1, LEL(n, Tar.wcap(), 4294966784, hn, {==}))
  +hle = Equal.trans(Bool, U32.is_le((OF + 512 : U32), n), Bool.not(Nat.is_lt(N, U32.to_nat((OF + 512 : U32)))), True{}, Arr.BP.U.le((OF + 512 : U32), n), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(N, U32.to_nat((OF + 512 : U32))), False{}, h6))
  +hf = Arr.BP.and.mk(U32.is_lt(OF, 4294966784), U32.is_le((OF + 512 : U32), n), ho, hle)
  (hx, (hf, (hname, (SL64(name, hb), (pw, ({==}, (data, (Rt, (h1, (Equal.sym(Nat, U64.to_nat(sz), ld, hsz), (h2, (hmok, (H1, (hH1, (q2, (hq2, (h6, h7)))))))))))))))))
