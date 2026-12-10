# tar x -z of good input: the archive's end in a gzip window (WEnd). At
# the input's end the walk finishes (the want says the files are W); else
# end_src refills at n (gb1's CEND: n is at or above the cap) and the walk
# is at the source's next request (gx3's RFG).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../core.bend as Tar
import ./gb1.bend as GB1
import ./gz1.bend as G1
import ./gx1.bend as GX1
import ./gmir.bend as GM
import ./gx3.bend as GX3

# gd at the next request, over an equal source state
def GDS(-s1: Rr.Gs, -s2: Rr.Gs, +es: {s1 == s2 : Rr.Gs}, +t: Arr.D.BT, +n: U32, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat,
    h: G1.gd(Rr.gs_next(Arr.AR.toArr(t), s1, G1.dmax(n)), (b + G1.dmax(n) : U32), out, z, G)) -> G1.gd(Rr.gs_next(Arr.AR.toArr(t), s2, G1.dmax(n)), (b + G1.dmax(n) : U32), out, z, G):
  %es : G1.gd(Rr.gs_next(Arr.AR.toArr(t), _, G1.dmax(n)), (b + G1.dmax(n) : U32), out, z, G)
  h

def GEND.g(-a: Array<U32>, -s: Rr.Gs, +n: U32, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    +b: U32, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +t: Arr.D.BT, +ea: {Arr.AR.toArr(t) == a : Array<U32>}, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: G1.gd(Rr.gs_next(Arr.AR.toArr(t), s, G1.dmax(n)), (b + G1.dmax(n) : U32), out, z, G), k: GX1.gwant(Tar.WEnd{}, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W),
    +hF: {Nat.is_lt(GX1.gph(G, H, 1n), 1n+p) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>)
    -> GX1.GAD(Tar.end_go(False{}, a, Tar.CGz{s, n, False{}, path}, p, True{}, v), p, files, out, z, W):
  match ms:
    case (+d, +es):
      %ea : GX1.GAD(Tar.end_go(False{}, _, Tar.CGz{s, n, False{}, path}, p, True{}, v), p, files, out, z, W)
      %es : GX1.GAD(Tar.end_go(False{}, Arr.AR.toArr(t), Tar.CGz{_, n, False{}, path}, p, True{}, v), p, files, out, z, W)
      GX3.RFG(GM.WEndD{}, t, n, d, path, n, p, True{}, v, p, files, out, z, W, big, b, G, H, h0, hb, hn, GDS(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), t, n, b, out, z, G, gn), k, {==}, GB1.CEND(n, 32768, U32.is_lt(32768, n), {==}), hF)

# Exported: the archive's end looked at in a gzip window
def GEND(eof: Bool, -a: Array<U32>, s: Rr.Gs, +n: U32, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    h: GX1.gwi(Tar.WEnd{}, a, Tar.CGz{s, n, eof, path}, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WEnd{}, a, p, True{}, v), p, files, out, z, W):
  match eof:
    case True{}:
      match h:
        case (+b, h1):
          match h1:
            case (+G, h2):
              match h2:
                case (+H, h3):
                  match h3:
                    case (gw, h4):
                      match h4:
                        case (k, +hF):
                          (Tar.AcGo{Tar.finish()}, ({==}, ({==}, k)))
    case False{}:
      match h:
        case (+b, h1):
          match h1:
            case (+G, h2):
              match h2:
                case (+H, h3):
                  match h3:
                    case (gw, h4):
                      match gw:
                        case (+h0, g1):
                          match g1:
                            case (+t, g2):
                              match g2:
                                case (+ea, g3):
                                  match g3:
                                    case (+hu, g4):
                                      match g4:
                                        case (+hb, g5):
                                          match g5:
                                            case (+hn, gn):
                                              match h4:
                                                case (k, +hF):
                                                  GEND.g(a, s, n, path, p, v, files, out, z, W, big, b, G, H, h0, t, ea, hb, hn, gn, k, hF, GM.MGS(s))
