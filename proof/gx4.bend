# tar x -z of good input: the archive's end in a gzip window (WEnd). At
# the input's end the walk finishes (the want says the files are W); else
# end_src refills at n (gb1's CEND: n is at or above the cap) and the walk
# is at the source's next request (gx3's RFG). Also the other refills
# (RFW): data past the window (gb1's CDU), a head too near its end (CHG).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ./fi.bend as Fi
import ./gb1.bend as GB1
import ./gz1.bend as G1
import ./px1.bend as P1
import ./gx1.bend as GX1
import ./gq.bend as GQ
import ./gmir.bend as GM
import ./gx3.bend as GX3

# gq at the next request, over an equal source state
def GDS(-s1: Rr.Gs, -s2: Rr.Gs, +es: {s1 == s2 : Rr.Gs}, +t: Arr.D.BT, +n: U32, +b: U64.U64, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat,
    h: GQ.gnxq(False{}, t, n, s1, b, out, z, G)) -> GQ.gnxq(False{}, t, n, s2, b, out, z, G):
  %es : GQ.gnxq(False{}, t, n, _, b, out, z, G)
  h

def GEND.g(-a: Array<U32>, -s: Rr.Gs, +n: U32, +path: String, +p: Nat, +o: U64.U64, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +t: Arr.D.BT, +ea: {Arr.AR.toArr(t) == a : Array<U32>}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: GQ.gnxq(False{}, t, n, s, b, out, z, G), k: GX1.gwant(Tar.WEnd{}, files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    +hF: {Nat.is_lt(GX1.gph(G, H, 1n), 1n+P1.bud(p, o)) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>)
    -> GX1.GAD(Tar.end_go(False{}, a, Tar.CGz{s, n, False{}, path}, p, o, True{}, v), P1.bud(p, o), files, out, z, W):
  match ms:
    case (+d, +es):
      %ea : GX1.GAD(Tar.end_go(False{}, _, Tar.CGz{s, n, False{}, path}, p, o, True{}, v), P1.bud(p, o), files, out, z, W)
      %es : GX1.GAD(Tar.end_go(False{}, Arr.AR.toArr(t), Tar.CGz{_, n, False{}, path}, p, o, True{}, v), P1.bud(p, o), files, out, z, W)
      GX3.RFG(GM.WEndD{}, t, n, d, path, n, p, o, True{}, v, P1.bud(p, o), files, out, z, W, b, G, H, h0, hb, hn, GDS(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), t, n, b, out, z, G, gn), k, {==}, GB1.CEND(n, 32768, U32.is_lt(32768, n), {==}), hF)

# Exported: the archive's end looked at in a gzip window
def GEND(eof: Bool, -a: Array<U32>, s: Rr.Gs, +n: U32, +path: String, +p: Nat, +o: U64.U64, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    h: GX1.gwi(Tar.WEnd{}, a, Tar.CGz{s, n, eof, path}, 1n+P1.bud(p, o), files, out, z, W))
    -> GX1.GAD(Tar.win_go(Tar.src_win(Tar.CGz{s, n, eof, path}), Tar.WEnd{}, a, p, o, True{}, v), P1.bud(p, o), files, out, z, W):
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
                                            case (+hn, g6):
                                              match g6:
                                                case (+hl, gn):
                                                  match h4:
                                                    case (k, +hF):
                                                      GEND.g(a, s, n, path, p, o, v, files, out, z, W, b, G, H, h0, t, ea, hb, hn, gn, k, hF, GM.MGS(s))

# A window refilled (any want)
# ----------------------------

# Exported: a CGz window (not at the input's end) refilled at s0, from
# gwi's pieces (the source's state as Data: ms)
def RFW(+wd: GM.WantD, -a: Array<U32>, -s: Rr.Gs, +n: U32, +path: String, +s0: U32, +p: Nat, +o: U64.U64, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +tr: Arr.D.BT, +ea: {Arr.AR.toArr(tr) == a : Array<U32>}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: GQ.gnxq(False{}, tr, n, s, b, out, z, G), k: GX1.gwant(GM.uw(wd), files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    g: GX3.gge(wd, s0), +hs: {U32.is_lt(s0, GX3.hcap(n)) == False{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 0n), P1.bud(p, o)) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>)
    -> GX1.GAD(Tar.refill(p, o, GM.uw(wd), s0, a, Tar.CGz{s, n, False{}, path}, True{}, v), P1.bud(p, o), files, out, z, W):
  match ms:
    case (+d, +es):
      %ea : GX1.GAD(Tar.refill(p, o, GM.uw(wd), s0, _, Tar.CGz{s, n, False{}, path}, True{}, v), P1.bud(p, o), files, out, z, W)
      %es : GX1.GAD(Tar.refill(p, o, GM.uw(wd), s0, Arr.AR.toArr(tr), Tar.CGz{_, n, False{}, path}, True{}, v), P1.bud(p, o), files, out, z, W)
      GX3.RFG(wd, tr, n, d, path, s0, p, o, True{}, v, P1.bud(p, o), files, out, z, W, b, G, H, h0, hb, hn, GDS(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), tr, n, b, out, z, G, gn), k, g, hs, hF)

# Exported: a data want with none of its bytes in the window (dt_go's
# refill: gb1's CDU), refilled at t
def GDRF(+name: String, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -s: Rr.Gs, +n: U32, +path: String, +p: Nat, +o: U64.U64, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +tr: Arr.D.BT, +ea: {Arr.AR.toArr(tr) == a : Array<U32>}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: GQ.gnxq(False{}, tr, n, s, b, out, z, G), k: GX1.gwant(Tar.WData{name, left, t, pad}, files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    +hd: {U64.is_zero(left) == False{} : Bool}, +hz: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == True{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 0n), P1.bud(p, o)) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>)
    -> GX1.GAD(Tar.refill(p, o, Tar.WData{name, left, t, pad}, t, a, Tar.CGz{s, n, False{}, path}, True{}, v), P1.bud(p, o), files, out, z, W):
  RFW(GM.WDataD{name, left, t, pad}, a, s, n, path, t, p, o, v, files, out, z, W, b, G, H, h0, tr, ea, hb, hn, gn, k, Fi.lerefl(U32.to_nat(t)), GB1.CDU(left, n, t, 32768, hd, hz), hF, ms)

# Exported: a head with no 32 KiB of room after it (hd_go's refill: gb1's
# CHG), refilled at t
def GHRF(+t: U32, -a: Array<U32>, -s: Rr.Gs, +n: U32, +path: String, +p: Nat, +o: U64.U64, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U64.U64, +G: Nat, +H: Nat, +h0: {path == "in" : String}, +tr: Arr.D.BT, +ea: {Arr.AR.toArr(tr) == a : Array<U32>}, +hb: {Nat.is_lt(Pk.lenn(out), U64.to_nat(b)) == False{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U64.to_nat(b))), U32.to_nat(n)) == False{} : Bool},
    gn: GQ.gnxq(False{}, tr, n, s, b, out, z, G), k: GX1.gwant(Tar.WHead{t}, files, List.drop(&2, U32, out, U64.to_nat(b)), H, W),
    +hr: {(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))) == False{} : Bool}, +hF: {Nat.is_lt(GX1.gph(G, H, 0n), P1.bud(p, o)) == True{} : Bool}, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>)
    -> GX1.GAD(Tar.refill(p, o, Tar.WHead{t}, t, a, Tar.CGz{s, n, False{}, path}, True{}, v), P1.bud(p, o), files, out, z, W):
  RFW(GM.WHeadD{t}, a, s, n, path, t, p, o, v, files, out, z, W, b, G, H, h0, tr, ea, hb, hn, gn, k, Fi.lerefl(U32.to_nat(t)), GB1.CHG(t, n, 32768, U32.is_lt(32768, n), {==}, hr), hF, ms)
