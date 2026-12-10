# tar x -z of good input: one step of the gzip source (rd_step) keeps
# gx1's invariant (RDS). A window shown (GWin) is a window of gx1's gwin,
# its bytes out's from the base on (gz1's GW, gz2's WIN), its want as
# before; a fill (GFill) or a yield (GYield), answered from the world, is
# the drive's (gz1's GF, GY); damage (GBad) cannot occur (gz1's GBD, gz3).
# Each step spends a unit of the drive's fuel G: the potential's 8 pays
# for the window's phase (below 8).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../core.bend as Tar
import ./sk1.bend as S1
import ./lw.bend as LW
import ./px1.bend as P1
import ./px2.bend as P2
import ./px12.bend as P12
import ./gz1.bend as G1
import ./gz2.bend as GZ2
import ./gz3.bend as GZ3
import ./gx1.bend as GX1
import ./gmir.bend as GM

# Numbers
# -------

def ACL(B: Nat, +x: Nat, +y: Nat, +h: {Nat.add(B, x) == Nat.add(B, y) : Nat}) -> {x == y : Nat}:
  match B:
    case 0n:
      h
    case 1n+B1:
      ACL(B1, x, y, Equal.cong(Nat, Nat, z => P1.pr(z), 1n+Nat.add(B1, x), 1n+Nat.add(B1, y), h))

# a list with k elements in its first k has at least k
def TKN(Y: List<&2, U32>, k: Nat, +h: {Pk.lenn(List.take(&2, U32, Y, k)) == k : Nat}) -> {Nat.is_lt(Pk.lenn(Y), k) == False{} : Bool}:
  match Y:
    case Nil{}:
      match k:
        case 0n:
          {==}
        case 1n+k1:
          Nt.clash0({Nat.is_lt(0n, 1n+k1) == False{} : Bool}, k1, h)
    case Con{+y, yt}:
      match k:
        case 0n:
          {==}
        case 1n+k1:
          TKN(yt, k1, Equal.cong(Nat, Nat, z => P1.pr(z), 1n+Pk.lenn(List.take(&2, U32, yt, k1)), 1n+k1, h))

def ADDLT(c: Nat, k: Nat, +D: Nat, +h: {Nat.is_lt(c, k) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, D), Nat.add(k, D)) == True{} : Bool}:
  match c:
    case 0n:
      match k:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(D, D) == True{} : Bool}, h)
        case 1n+k1:
          Nt.le.addl(k1, D)
    case 1n+c1:
      match k:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(1n+Nat.add(c1, D), D) == True{} : Bool}, h)
        case 1n+k1:
          ADDLT(c1, k1, D, h)

# the potential paid: 8 + D below 1 + p, a phase c below 8: c + D below p
def GPL(+c: Nat, +D: Nat, +p: Nat, +hc: {Nat.is_lt(c, 8n) == True{} : Bool}, +h: {Nat.is_lt(8n+D, 1n+p) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, D), p) == True{} : Bool}:
  Nt.lt.le(8n+D, Nat.add(c, D), p, ADDLT(c, 8n, D, hc), h)

# a source step paid: G = 1 + G1
def GP1(+G: Nat, +G1: Nat, +H: Nat, +c: Nat, +p: Nat, +eG: {G == 1n+G1 : Nat}, +hc: {Nat.is_lt(c, 8n) == True{} : Bool}, +h: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool}) -> {Nat.is_lt(GX1.gph(G1, H, c), p) == True{} : Bool}:
  GPL(c, Nat.double(P1.q4(Nat.add(G1, H))), p, hc, Equal.trans(Bool, Nat.is_lt(GX1.gph(1n+G1, H, 0n), 1n+p), Nat.is_lt(GX1.gph(G, H, 0n), 1n+p), True{}, Equal.cong(Nat, Bool, g => Nat.is_lt(GX1.gph(g, H, 0n), 1n+p), 1n+G1, G, Equal.sym(Nat, G, 1n+G1, eG)), h))

def D27(b1: Bool, b2: Bool) -> {Nat.is_lt(1n+P1.dph2(b1, b2), 8n) == True{} : Bool}:
  match b1:
    case True{}:
      {==}
    case False{}:
      match b2:
        case True{}:
          {==}
        case False{}:
          {==}

# a window's phase is below 8
def GW8(w: Tar.Want, +n: U32) -> {Nat.is_lt(GX1.gwp(w, n), 8n) == True{} : Bool}:
  match w:
    case Tar.WHead{+t}:
      {==}
    case Tar.WData{+name, +left, +t, +next}:
      D27(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0))
    case Tar.WEnd{}:
      {==}

# The window's bytes
# ------------------

# a window holds n bytes of Y: n <= |Y|
def NLY(+t: Arr.D.BT, +n: U32, +Y: List<&2, U32>, +hu: {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, Y, U32.to_nat(n)) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(Y), U32.to_nat(n)) == False{} : Bool}:
  -L = List<&2, U32>
  +N = U32.to_nat(n)
  +e1 = Equal.trans(L, List.take(&2, U32, Y, N), BL.unpack(Arr.AR.toArr(t), n), S1.LA(t, N, 0n), Equal.sym(L, BL.unpack(Arr.AR.toArr(t), n), List.take(&2, U32, Y, N), hu),
    Equal.trans(L, BL.unpack(Arr.AR.toArr(t), n), G1.wbs(t, n), S1.LA(t, N, 0n), GZ2.UNW(t, n), GZ2.WBL(t, n)))
  TKN(Y, N, Equal.trans(Nat, Pk.lenn(List.take(&2, U32, Y, N)), Pk.lenn(S1.LA(t, N, 0n)), N, Equal.cong(L, Nat, z => Pk.lenn(z), List.take(&2, U32, Y, N), S1.LA(t, N, 0n), e1), GZ2.LLA(t, N, 0n)))

# the last window ends out: n is all of Y
def EOFN(+t: Arr.D.BT, +n: U32, +b: U32, +out: List<&2, U32>, +big: {BL.large(out) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    +he: {U32.is_eq((b + BL.len(G1.wbs(t, n)) : U32), BL.len(out)) == True{} : Bool})
    -> {U32.to_nat(n) == Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))) : Nat}:
  -L = List<&2, U32>
  +B = U32.to_nat(b)
  +N = U32.to_nat(n)
  +Y = List.drop(&2, U32, out, B)
  +Lw = BL.len(G1.wbs(t, n))
  +ew = Equal.trans(L, G1.wbs(t, n), BL.unpack(Arr.AR.toArr(t), n), List.take(&2, U32, Y, N), Equal.sym(L, BL.unpack(Arr.AR.toArr(t), n), G1.wbs(t, n), GZ2.UNW(t, n)), hu)
  +bw = Equal.trans(Bool, BL.large(G1.wbs(t, n)), BL.large(List.take(&2, U32, Y, N)), True{}, Equal.cong(L, Bool, z => BL.large(z), G1.wbs(t, n), List.take(&2, U32, Y, N), ew), LW.LWN(out, B, N, big))
  +eLw = Equal.trans(Nat, U32.to_nat(Lw), Pk.lenn(G1.wbs(t, n)), N, Lk.OUT.n(G1.wbs(t, n), bw),
    Equal.trans(Nat, Pk.lenn(G1.wbs(t, n)), Pk.lenn(S1.LA(t, N, 0n)), N, Equal.cong(L, Nat, z => Pk.lenn(z), G1.wbs(t, n), S1.LA(t, N, 0n), GZ2.WBL(t, n)), GZ2.LLA(t, N, 0n)))
  +eO = P2.LDT(out, B, hb)
  +hn = NLY(t, n, Y, hu)
  +le1 = Nt.le.rwb(Nat.add(B, N), Nat.add(B, Pk.lenn(Y)), Pk.lenn(out), Equal.sym(Nat, Pk.lenn(out), Nat.add(B, Pk.lenn(Y)), eO), Nt.add.le.r(B, N, Pk.lenn(Y), Nt.nlt.le(N, Pk.lenn(Y), hn)))
  +hs = Nt.le.lt(Nat.add(B, N), Pk.lenn(out), Lk.Bd(29n), le1, P12.XB29(out, big))
  +eS = Lk.uadd(29n, {==}, b, Lw, B, N, {==}, eLw, hs)
  +eU = Nt.ueq((b + Lw : U32), BL.len(out), he)
  +e2 = Equal.trans(Nat, Nat.add(B, N), U32.to_nat((b + Lw : U32)), Nat.add(B, Pk.lenn(Y)), Equal.sym(Nat, U32.to_nat((b + Lw : U32)), Nat.add(B, N), eS),
    Equal.trans(Nat, U32.to_nat((b + Lw : U32)), U32.to_nat(BL.len(out)), Nat.add(B, Pk.lenn(Y)), Equal.cong(U32, Nat, x => U32.to_nat(x), (b + Lw : U32), BL.len(out), eU),
      Equal.trans(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Nat.add(B, Pk.lenn(Y)), Lk.OUT.n(out, big), eO)))
  ACL(B, N, Pk.lenn(Y), e2)

# after the window, as gx1 states it
def ENX(+eof: Bool, +t: Arr.D.BT, -s: Rr.Gs, +n: U32, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, +big: {BL.large(out) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    +hu: {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>},
    gn: G1.gnx(eof, t, n, s, b, out, z, G)) -> GX1.gnx(eof, t, s, n, b, out, z, G):
  match eof:
    case True{}:
      EOFN(t, n, b, out, big, hb, hu, gn)
    case False{}:
      gn

# The source's step
# -----------------

def GWT(-w1: Tar.Want, -w2: Tar.Want, +e: {w1 == w2 : Tar.Want}, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>, k: GX1.gwant(w1, files, Y, H, W)) -> GX1.gwant(w2, files, Y, H, W):
  %e : GX1.gwant(_, files, Y, H, W)
  k

def GDA(-a1: Array<U32>, -a2: Array<U32>, +e: {a1 == a2 : Array<U32>}, +n: U32, -eof: Bool, -s1: Rr.Gs, -s2: Rr.Gs, +es: {s1 == s2 : Rr.Gs}, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, h: G1.gd(Rr.GWin{a1, n, eof, s1}, b, out, z, G)) -> G1.gd(Rr.GWin{a2, n, eof, s2}, b, out, z, G):
  %e : G1.gd(Rr.GWin{_, n, eof, s2}, b, out, z, G)
  %es : G1.gd(Rr.GWin{a1, n, eof, _}, b, out, z, G)
  h

# a window shown, its drive step done (the source's state as Data: d)
def RDW.g(+wd: GM.WantD, +t: Arr.D.BT, +n: U32, +eof: Bool, +d: GM.GsD, +path: String, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    +h0: {path == "in" : String}, +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    r: G1.gd1(G, g => G1.gwv(eof, t, n, GM.up(d), b, out, z, g)), k: GX1.gwant(GM.uw(wd), files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.AcWin{GM.uw(wd), Arr.AR.toArr(t), Tar.CGz{GM.up(d), n, eof, path}}, p, files, out, z, W):
  match r:
    case (+G2, r1):
      match r1:
        case (+eG, r2):
          match r2:
            case (+hw, gn):
              +hu = GZ2.WIN(t, n, b, out, big, hw)
              (Tar.AcWin{GM.uw(wd), Arr.AR.toArr(t), Tar.CGz{GM.up(d), n, eof, path}}, ({==}, (b, (G2, (H, ((h0, (t, ({==}, (hu, (hb, (NLY(t, n, List.drop(&2, U32, out, U32.to_nat(b)), hu), ENX(eof, t, GM.up(d), n, b, out, z, G2, big, hb, hu, gn))))))), (k, GP1(G, G2, H, GX1.gwp(GM.uw(wd), n), p, eG, GW8(GM.uw(wd), n), hF))))))))

def RDW.k(-w: Tar.Want, -a: Array<U32>, +n: U32, +eof: Bool, -s: Rr.Gs, +path: String, +p: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    +h0: {path == "in" : String}, +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    m: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>, mw: Sigma<&2, &2, GM.WantD, d => {GM.uw(d) == w : Tar.Want}>, hd: G1.gd(Rr.GWin{a, n, eof, s}, b, out, z, G), k: GX1.gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.AcWin{w, a, Tar.CGz{s, n, eof, path}}, p, files, out, z, W):
  match m:
    case (+t, +ea):
      match ms:
        case (+d, +es):
          match mw:
            case (+wd, +ew):
              %ew : GX1.GAD(Tar.AcWin{_, a, Tar.CGz{s, n, eof, path}}, p, files, out, z, W)
              %ea : GX1.GAD(Tar.AcWin{GM.uw(wd), _, Tar.CGz{s, n, eof, path}}, p, files, out, z, W)
              %es : GX1.GAD(Tar.AcWin{GM.uw(wd), Arr.AR.toArr(t), Tar.CGz{_, n, eof, path}}, p, files, out, z, W)
              RDW.g(wd, t, n, eof, d, path, p, files, out, z, W, big, h0, b, G, H, hb, G1.GW(G, t, n, eof, GM.up(d), b, out, z, GDA(a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, ea), n, eof, s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), b, out, z, G, hd)), GWT(w, GM.uw(wd), Equal.sym(Tar.Want, GM.uw(wd), w, ew), files, List.drop(&2, U32, out, U32.to_nat(b)), H, W, k), hF)

def RDW(w: Tar.Want, a: Array<U32>, +n: U32, +eof: Bool, s: Rr.Gs, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    h: GX1.grd(w, Rr.GWin{a, n, eof, s}, path, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GWin{a, n, eof, s}, path, True{}, v), p, files, out, z, W):
  match h:
    case (+h0, h1):
      match h1:
        case (+b, h2):
          match h2:
            case (+G, h3):
              match h3:
                case (+H, h4):
                  match h4:
                    case (+hb, h5):
                      match h5:
                        case (hd, h6):
                          match h6:
                            case (+hi, h7):
                              match h7:
                                case (k, +hF):
                                  RDW.k(w, a, n, eof, s, path, p, files, out, z, W, big, h0, b, G, H, hb, S1.MIR(a), GM.MGS(s), GM.MW(w), hd, k, hF)

# a fill asked, answered from the world's file "in" (z); the array and the
# source's state as Data (t, d)
def RDF.g(w: Tar.Want, +t: Arr.D.BT, +off: U32, +start: U32, +k: U32, +d: GM.GsD, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    r: G1.gd1(G, g => G1.gd(Rr.gs_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, GM.up(d)), b, out, z, g)),
    kw: GX1.gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, GM.up(d)}, "in", True{}, v), p, files, out, z, W):
  match r:
    case (+G2, r1):
      match r1:
        case (+eG, gd2):
          (Tar.rd_step(p, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, GM.up(d)}, "in", True{}, v), ({==}, ({==}, ({==}, ({==}, (b, (G2, (H, (hb, (gd2, (GZ3.ISFD(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(off)), U32.to_nat(k)), Arr.AR.toArr(t), start), start, k, GM.up(d)), (kw, GP1(G, G2, H, 0n, p, eG, {==}, hF)))))))))))))

def GDF(-a1: Array<U32>, -a2: Array<U32>, +e: {a1 == a2 : Array<U32>}, +off: U32, +start: U32, +k: U32, -s1: Rr.Gs, -s2: Rr.Gs, +es: {s1 == s2 : Rr.Gs}, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, h: G1.gd(Rr.GFill{a1, off, start, k, s1}, b, out, z, G)) -> G1.gd(Rr.GFill{a2, off, start, k, s2}, b, out, z, G):
  %e : G1.gd(Rr.GFill{_, off, start, k, s2}, b, out, z, G)
  %es : G1.gd(Rr.GFill{a1, off, start, k, _}, b, out, z, G)
  h

def RDF.k(w: Tar.Want, -a: Array<U32>, +off: U32, +start: U32, +k: U32, -s: Rr.Gs, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    m: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>, hd: G1.gd(Rr.GFill{a, off, start, k, s}, b, out, z, G),
    kw: GX1.gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GFill{a, off, start, k, s}, "in", True{}, v), p, files, out, z, W):
  match m:
    case (+t, +ea):
      match ms:
        case (+d, +es):
          %ea : GX1.GAD(Tar.rd_step(p, w, Rr.GFill{_, off, start, k, s}, "in", True{}, v), p, files, out, z, W)
          %es : GX1.GAD(Tar.rd_step(p, w, Rr.GFill{Arr.AR.toArr(t), off, start, k, _}, "in", True{}, v), p, files, out, z, W)
          RDF.g(w, t, off, start, k, d, p, v, files, out, z, W, b, G, H, hb, G1.GF(G, Arr.AR.toArr(t), off, start, k, GM.up(d), b, out, z, GDF(a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, ea), off, start, k, s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), b, out, z, G, hd)), kw, hF)

def RDF(w: Tar.Want, a: Array<U32>, +off: U32, +start: U32, +k: U32, s: Rr.Gs, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    h: GX1.grd(w, Rr.GFill{a, off, start, k, s}, path, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GFill{a, off, start, k, s}, path, True{}, v), p, files, out, z, W):
  match h:
    case (+h0, h1):
      match h1:
        case (+b, h2):
          match h2:
            case (+G, h3):
              match h3:
                case (+H, h4):
                  match h4:
                    case (+hb, h5):
                      match h5:
                        case (hd, h6):
                          match h6:
                            case (+hi, h7):
                              match h7:
                                case (kw, +hF):
                                  %Equal.sym(String, path, "in", h0) : GX1.GAD(Tar.rd_step(p, w, Rr.GFill{a, off, start, k, s}, _, True{}, v), p, files, out, z, W)
                                  RDF.k(w, a, off, start, k, s, p, v, files, out, z, W, b, G, H, hb, S1.MIR(a), GM.MGS(s), hd, kw, hF)

# a yield, answered
def RDY.g(w: Tar.Want, +d: GM.GsD, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +h0: {path == "in" : String}, +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    r: G1.gd1(G, g => G1.gd(Rr.gs_go(GM.up(d)), b, out, z, g)), kw: GX1.gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GYield{GM.up(d)}, path, True{}, v), p, files, out, z, W):
  match r:
    case (+G2, r1):
      match r1:
        case (+eG, gd2):
          (Tar.rd_step(p, w, Rr.GYield{GM.up(d)}, path, True{}, v), ({==}, ({==}, ({==}, (h0, (b, (G2, (H, (hb, (gd2, (GZ3.ISG(GM.up(d)), (kw, GP1(G, G2, H, 0n, p, eG, {==}, hF)))))))))))))

def GDY(-s1: Rr.Gs, -s2: Rr.Gs, +es: {s1 == s2 : Rr.Gs}, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat, h: G1.gd(Rr.GYield{s1}, b, out, z, G)) -> G1.gd(Rr.GYield{s2}, b, out, z, G):
  %es : G1.gd(Rr.GYield{_}, b, out, z, G)
  h

def RDY.k(w: Tar.Want, -s: Rr.Gs, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    +h0: {path == "in" : String}, +b: U32, +G: Nat, +H: Nat, +hb: {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool},
    ms: Sigma<&2, &2, GM.GsD, d => {GM.up(d) == s : Rr.Gs}>, hd: G1.gd(Rr.GYield{s}, b, out, z, G), kw: GX1.gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), +hF: {Nat.is_lt(GX1.gph(G, H, 0n), 1n+p) == True{} : Bool})
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GYield{s}, path, True{}, v), p, files, out, z, W):
  match ms:
    case (+d, +es):
      %es : GX1.GAD(Tar.rd_step(p, w, Rr.GYield{_}, path, True{}, v), p, files, out, z, W)
      RDY.g(w, d, path, p, v, files, out, z, W, h0, b, G, H, hb, G1.GY(G, GM.up(d), b, out, z, GDY(s, GM.up(d), Equal.sym(Rr.Gs, GM.up(d), s, es), b, out, z, G, hd)), kw, hF)

def RDY(w: Tar.Want, s: Rr.Gs, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    h: GX1.grd(w, Rr.GYield{s}, path, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GYield{s}, path, True{}, v), p, files, out, z, W):
  match h:
    case (+h0, h1):
      match h1:
        case (+b, h2):
          match h2:
            case (+G, h3):
              match h3:
                case (+H, h4):
                  match h4:
                    case (+hb, h5):
                      match h5:
                        case (hd, h6):
                          match h6:
                            case (+hi, h7):
                              match h7:
                                case (kw, +hF):
                                  RDY.k(w, s, path, p, v, files, out, z, W, h0, b, G, H, hb, GM.MGS(s), hd, kw, hF)

# damage: never, the drive reads out
def RDB(w: Tar.Want, st: Rr.Rs, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>,
    h: GX1.grd(w, Rr.GBad{st}, path, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.rd_step(p, w, Rr.GBad{st}, path, True{}, v), p, files, out, z, W):
  match h:
    case (+h0, h1):
      match h1:
        case (+b, h2):
          match h2:
            case (+G, h3):
              match h3:
                case (+H, h4):
                  match h4:
                    case (+hb, h5):
                      match h5:
                        case (hd, h6):
                          match h6:
                            case (+hi, h7):
                              G1.GBD(GX1.GAD(Tar.rd_step(p, w, Rr.GBad{st}, path, True{}, v), p, files, out, z, W), G, st, b, out, z, hi, hd)

# Exported: the source's step
def RDS(w: Tar.Want, q: Rr.Gq, +path: String, +p: Nat, +v: Bool, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>, +big: {BL.large(out) == True{} : Bool},
    h: GX1.grd(w, q, path, 1n+p, files, out, z, W))
    -> GX1.GAD(Tar.rd_step(p, w, q, path, True{}, v), p, files, out, z, W):
  match q:
    case Rr.GWin{a, +n, +eof, s}:
      RDW(w, a, n, eof, s, path, p, v, files, out, z, W, big, h)
    case Rr.GFill{a, +off, +start, +k, s}:
      RDF(w, a, off, start, k, s, path, p, v, files, out, z, W, h)
    case Rr.GYield{s}:
      RDY(w, s, path, p, v, files, out, z, W, h)
    case Rr.GBad{st}:
      RDB(w, st, path, p, v, files, out, z, W, h)
