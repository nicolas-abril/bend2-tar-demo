# tar x -z of a good gzip file z (the world [in: z]) decompressing to the
# archive out gives the files W back: the invariant of the streaming walk
# over the gzip source (px1.bend's, mirrored for CGz windows).
#
# The drive (gz1.bend's gd) runs in lockstep with the source: at each
# request q tar holds, gd(q, b, out, z, G) says the drive from q, its next
# window at out's byte b, reads out at fuel G; G is the walk's potential.
# A window (gwin) of a CGz{s, n, eof, "in"} source at base b: its array is
# toArr(t) for some tree t, its n bytes are out's from b on (Y = drop(out,
# b), unpack(toArr t, n) == take(Y, n)), b <= |out|, n <= |Y|; at the end
# (eof) n is all of Y, else gd holds at the source's next request (gs_next
# dropping all it may, dmax(n)) at base b + dmax(n), fuel G.
# A want (gwant), offsets in the window, H the members not yet written:
# as px1's pwant without the window's n and the fuel (the gzip window does
# not end at a known offset: a want may lie past it).
# Fuel: a phase + 4 (2 G + H) is below the walk's fuel. Phases: at the
# source's request 0, at a window: the end 1, a head 2, data 1 + px1's dph
# (done 3, at the window's end 4, appending 5), a put pending 5. Every
# look at a window, or step of the source, lowers it (a drive step pays 8
# for a phase below 8, a member 4 for its head's 2 to its data's 5).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../core.bend as Tar
import ./wk1.bend as W1
import ./px1.bend as P1
import ./gz1.bend as G1

# the potential: c + 4 (2 G + H)
def gph(+G: Nat, +H: Nat, +c: Nat) -> Nat:
  Nat.add(c, P1.q4(Nat.add(Nat.double(G), H)))

# a window's phase
def gwp(w: Tar.Want, +n: U32) -> Nat:
  match w:
    case Tar.WHead{t}:
      2n
    case Tar.WData{name, left, t, next}:
      1n+P1.dph(left, t, n)
    case Tar.WEnd{}:
      1n

# The window
# ----------

# after the window: the input's end, or the drive at the next request
def gnx(eof: Bool, +t: Arr.D.BT, s: Rr.Gs, +n: U32, +b: U32, +out: List<&2, U32>, +z: List<&2, U32>, +G: Nat) -> Type:
  match eof:
    case True{}:
      {U32.to_nat(n) == Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))) : Nat}
    case False{}:
      G1.gd(Rr.gs_next(Arr.AR.toArr(t), s, G1.dmax(n)), (b + G1.dmax(n) : U32), out, z, G)

def gwin(-a: Array<U32>, s: Rr.Gs, +n: U32, eof: Bool, +path: String, +out: List<&2, U32>, +z: List<&2, U32>, +b: U32, +G: Nat) -> Type:
  Sigma<&1, &1, {path == "in" : String}, h0 => Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, {Arr.AR.toArr(t) == a : Array<U32>}, ea => Sigma<&1, &1, {BL.unpack(Arr.AR.toArr(t), n) == List.take(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}, hu => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, hb => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(List.drop(&2, U32, out, U32.to_nat(b))), U32.to_nat(n)) == False{} : Bool}, hn => gnx(eof, t, s, n, b, out, z, G)>>>>>>

# The want
# --------

def gwant(w: Tar.Want, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +H: Nat, +W: List<&2, Tar.Wf>) -> Type:
  match w:
    case Tar.WHead{t}:
      Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, {List.drop(&2, U32, Y, U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, h1 => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, h2 => Sigma<&1, &1, {P1.mok(R) == True{} : Bool}, h3 => Sigma<&1, &1, {P1.mn(R) == H : Nat}, hH => Sigma<&1, &1, Nat, q => {P1.q4(q) == U32.to_nat(t) : Nat}>>>>>>
    case Tar.WData{name, left, t, next}:
      Sigma<&1, &1, List<&2, U32>, Dp => Sigma<&1, &1, List<&2, U32>, Dr => Sigma<&1, &1, Nat, P => Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, List<&2, Tar.Wf>, F0 => Sigma<&1, &1, {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, h0 => Sigma<&1, &1, {List.drop(&2, U32, Y, U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, h1 => Sigma<&1, &1, {Pk.lenn(Dr) == U32.to_nat(left) : Nat}, h2 => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, h3 => Sigma<&1, &1, {P1.mok(R) == True{} : Bool}, h4 => Sigma<&1, &1, {P1.mn(R) == H : Nat}, hH => Sigma<&1, &1, {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, h5 => Sigma<&1, &1, Nat, q => {P1.q4(q) == U32.to_nat(next) : Nat}>>>>>>>>>>>>>
    case Tar.WEnd{}:
      {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}

# a window and its want, at fuel F
def gwi(w: Tar.Want, -a: Array<U32>, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match src:
    case Tar.CFile{n, B, S, path}:
      Empty
    case Tar.CMem{n}:
      Empty
    case Tar.CGz{s, n, eof, path}:
      Sigma<&1, &1, U32, b => Sigma<&1, &1, Nat, G => Sigma<&1, &1, Nat, H => Sigma<&1, &1, gwin(a, s, n, eof, path, out, z, b, G), h => Sigma<&1, &1, gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), k => {Nat.is_lt(gph(G, H, gwp(w, n)), F) == True{} : Bool}>>>>>

# the source's request q and the want (its offsets from the next window's
# base b), at fuel F
def grd(w: Tar.Want, q: Rr.Gq, +path: String, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, {path == "in" : String}, h0 => Sigma<&1, &1, U32, b => Sigma<&1, &1, Nat, G => Sigma<&1, &1, Nat, H => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(out), U32.to_nat(b)) == False{} : Bool}, hb => Sigma<&1, &1, G1.gd(q, b, out, z, G), hd => Sigma<&1, &1, {G1.isd(q) == False{} : Bool}, hi => Sigma<&1, &1, gwant(w, files, List.drop(&2, U32, out, U32.to_nat(b)), H, W), k => {Nat.is_lt(gph(G, H, 0n), F) == True{} : Bool}>>>>>>>>

# a member's put, pending (its message said): px1's pput in a gzip window
def gput(-a: Array<U32>, +name: String, +off: U32, +size: U32, +n: U32, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match src:
    case Tar.CFile{n2, B, S, path}:
      Empty
    case Tar.CMem{n2}:
      Empty
    case Tar.CGz{s, n2, eof, path}:
      Sigma<&1, &1, U32, b => Sigma<&1, &1, Nat, G => Sigma<&1, &1, gwin(a, s, n2, eof, path, out, z, b, G), h => Sigma<&1, &1, {n2 == n : U32}, he => Sigma<&1, &1, List<&2, U32>, D => Sigma<&1, &1, Nat, P => Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, {List.drop(&2, U32, List.drop(&2, U32, out, U32.to_nat(b)), U32.to_nat((off + 512 : U32))) == BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, h1 => Sigma<&1, &1, {Pk.lenn(D) == U32.to_nat(size) : Nat}, h2 => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, h3 => Sigma<&1, &1, {P1.mok(R) == True{} : Bool}, h4 => Sigma<&1, &1, Nat, H => Sigma<&1, &1, {P1.mn(R) == H : Nat}, hH => Sigma<&1, &1, {U32.to_nat(Tar.next_off(off, size)) == Nat.add(Nat.add(U32.to_nat((off + 512 : U32)), Pk.lenn(D)), P) : Nat}, h5 => Sigma<&1, &1, Nat, q => Sigma<&1, &1, {P1.q4(q) == U32.to_nat(Tar.next_off(off, size)) : Nat}, h6 => Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat((off + 512 : U32))) == False{} : Bool}, h7 => {Nat.is_lt(gph(G, H, 5n), F) == True{} : Bool}>>>>>>>>>>>>>>>>>

# The run
# -------

def gin(inner: Tar.St, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match inner:
    case Tar.SXSay{p, a, name, off, size, n, x, v}:
      Sigma<&1, &1, {x == True{} : Bool}, hx => gput(a, name, off, size, n, src, F, files, out, z, W)>
    case _:
      Empty

def grun(st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match st:
    case Tar.SOArr{w, src, f, x, v}:
      match ans:
        case Tar.AArr{a}:
          Sigma<&1, &1, {x == True{} : Bool}, hx => gwi(w, a, src, f, files, out, z, W)>
        case _:
          Empty
    case Tar.SOIn{inner, src, f}:
      match ans:
        case Tar.AGo{}:
          gin(inner, src, f, files, out, z, W)
        case _:
          Empty
    case Tar.SOFeed{w, s, start, k, path, f, x, v}:
      match ans:
        case Tar.AArr{a}:
          Sigma<&1, &1, {x == True{} : Bool}, hx => grd(w, Rr.gs_fed(a, start, k, s), path, f, files, out, z, W)>
        case _:
          Empty
    case Tar.SOYield{w, s, path, f, x, v}:
      match ans:
        case Tar.ANum{k}:
          Sigma<&1, &1, {x == True{} : Bool}, hx => grd(w, Rr.gs_go(s), path, f, files, out, z, W)>
        case _:
          Empty
    case _:
      Empty

def gs(stop: Bool, st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match stop:
    case True{}:
      P1.pstop(st, files, W)
    case False{}:
      grun(st, ans, files, out, z, W)

def gxi(t: Tar.Xt, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}, w}:
      Sigma<&1, &1, {w == P1.wz(z) : List<&2, Tar.Wf>}, h => gs(stop, st, ans, files, out, z, W)>

# a request answered from the world, the files so far
def ggi(g: Tar.Go, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  gxi(Tar.xt_turn_w(g, files, P1.wz(z)), out, z, W)

# what the walk does next, at fuel F
def gay(act: Tar.Act, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match act:
    case Tar.AcGo{g}:
      ggi(g, files, out, z, W)
    case Tar.AcWin{w, a, src}:
      gwi(w, a, src, F, files, out, z, W)
    case Tar.AcRd{w, q, path}:
      grd(w, q, path, F, files, out, z, W)

# as its value, equation and fact
def GAD(e: Tar.Act, +F: Nat, +files: List<&2, Tar.Wf>, +out: List<&2, U32>, +z: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  Sigma<&1, &1, Tar.Act, y => Sigma<&1, &1, {e == y : Tar.Act}, h => gay(y, F, files, out, z, W)>>
