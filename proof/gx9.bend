# tar x -z of good input: a look at a gzip window (GWSTEP, over win_go):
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
def GNS(+eof: Bool, -s: Rr.Gs, +d: GM.GsD, +es: {GM.up(d) == s : Rr.Gs}, +tr: Arr.D.BT, +n: U32, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat,
    gn: GX1.gnx(eof, tr, s, n, b, out, z, G)) -> GX1.gnx(eof, tr, GM.up(d), n, b, out, z, G):
  match eof:
    case True{}:
      gn
    case False{}:
      GX4.GDS(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), tr, n, b, out, z, G, gn)

# a header want
def GWS.hd(+t: U32, -a: Array<U32>, -s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>,
    h: GX1.gwi(Tar.WHead{t}, a, Tar.CGz{s, n, eof, path}, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WHead{t}, a, p, True{}, v), p, files, out, z, W):
  match ms:
    case (+d, +es):
      match h:
        case (+b, _r0):
          match _r0:
            case (+G, _r1):
              match _r1:
                case (+H, _r2):
                  match _r2:
                    case (gw, r3):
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
                                              match r3:
                                                case (k, +hF):
                                                  %ea : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WHead{t}, _, p, True{}, v), p, files, out, z, W)
                                                  %es : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{_, n, eof, path}), Tar.WHead{t}, Arr.AR.toArr(tr), p, True{}, v), p, files, out, z, W)
                                                  %Equal.sym(String, path, "in", h0) : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{GM.up(d), n, eof, _}), Tar.WHead{t}, Arr.AR.toArr(tr), p, True{}, v), p, files, out, z, W)
                                                  GX7.GHDX(eof, (U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))), out, z, W, files, n, d, p, v, b, G, tr, big, hu, hb0, hn0, GNS(eof, s, d, es, tr, n, b, out, z, G, gn), t, H, {==}, k, hF)

# a data want
def GWS.dt(+name: String, +left: U32, +t: U32, +next: U32, -a: Array<U32>, -s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>,
    h: GX1.gwi(Tar.WData{name, left, t, next}, a, Tar.CGz{s, n, eof, path}, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WData{name, left, t, next}, a, p, True{}, v), p, files, out, z, W):
  match ms:
    case (+d, +es):
      match h:
        case (+b, _r0):
          match _r0:
            case (+G, _r1):
              match _r1:
                case (+H, _r2):
                  match _r2:
                    case (gw, r3):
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
                                              match r3:
                                                case (k, +hF):
                                                  %ea : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WData{name, left, t, next}, _, p, True{}, v), p, files, out, z, W)
                                                  %es : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{_, n, eof, path}), Tar.WData{name, left, t, next}, Arr.AR.toArr(tr), p, True{}, v), p, files, out, z, W)
                                                  %Equal.sym(String, path, "in", h0) : GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{GM.up(d), n, eof, _}), Tar.WData{name, left, t, next}, Arr.AR.toArr(tr), p, True{}, v), p, files, out, z, W)
                                                  GX8.GDTX(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0), eof, out, z, W, files, n, d, p, v, b, G, tr, big, hu, hb0, hn0, GNS(eof, s, d, es, tr, n, b, out, z, G, gn), name, left, t, next, H, k, {==}, {==}, hF)

# a gzip window looked at
def GWS(w: Tar.Want, -a: Array<U32>, s: Rr.Gs, +n: U32, +eof: Bool, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    h: GX1.gwi(w, a, Tar.CGz{s, n, eof, path}, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), w, a, p, True{}, v), p, files, out, z, W):
  match w:
    case Tar.WHead{+t}:
      GWS.hd(t, a, s, n, eof, path, p, v, files, out, z, W, big, GM.MGS(s), h)
    case Tar.WData{+name, +left, +t, +next}:
      GWS.dt(name, left, t, next, a, s, n, eof, path, p, v, files, out, z, W, big, GM.MGS(s), h)
    case Tar.WEnd{}:
      GX4.GEND(eof, a, s, n, path, p, v, files, out, z, W, big, h)

# Exported: a window looked at, a unit of fuel spent
def GWSTEP(w: Tar.Want, -a: Array<U32>, src: Tar.Src, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    h: GX1.gwi(w, a, src, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(src), w, a, p, True{}, v), p, files, out, z, W):
  match src:
    case Tar.CFile{n, B, S, path}:
      Empty.absurd(GX1.GAD(Tar.win_go(Tar.src_win(Tar.CFile{n, B, S, path}), w, a, p, True{}, v), p, files, out, z, W), h)
    case Tar.CMem{n}:
      Empty.absurd(GX1.GAD(Tar.win_go(Tar.src_win(Tar.CMem{n}), w, a, p, True{}, v), p, files, out, z, W), h)
    case Tar.CGz{s, +n, +eof, +path}:
      GWS(w, a, s, n, eof, path, p, v, files, out, z, W, big, h)
