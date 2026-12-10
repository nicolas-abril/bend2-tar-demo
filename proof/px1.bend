# tar x of a plain archive X (the world [in: X]) gives the files W back:
# the invariant of the streaming walk (px2.bend walks a window, px3.bend
# steps the run, px4.bend starts it and concludes XPW).
#
# A window (pwin): the array a of a CFile{n, B, S, "in"} source is a
# perfect tree holding X's bytes from B (Y = drop(X, B)), n of them, n =
# at most wcap, S = |X|; at the input's end (eof) n is all of Y, else
# n = wcap (4q) and Y is longer; n <= wcap always. A want (pwant), offsets in the window:
# - WHead{t}: Y from t is the archive of the members R not yet written,
#   the files written so far then R's are W, t = 4q;
# - WData{name, left, t, next}: Y from t is the member's data not yet
#   written (Dr, left bytes), its padding, then R's archive; the latest
#   file is the member's first bytes (Dp), next (= t + left + padding) the
#   next header's offset, 4q;
# - WEnd: the files written are W.
# Fuel: each look at the window spends a unit; the want's potential
# (4 (|Y| + |R|) + a phase) is below the fuel, and every look lowers it.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./wk1.bend as W1
import ./rf.bend as RF

def wz(+X: List<&2, U32>) -> List<&2, Tar.Wf>:
  [Tar.Wf{"in", X}]

# members not yet written
def mn(ms: List<&1, T.Member>) -> Nat:
  match ms:
    case Nil{}:
      0n
    case Con{m, t}:
      1n+mn(t)

def mok(ms: List<&1, T.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{T.Member{+name, +data}, t}:
      Bool.and(T.nchars_ok(name), Bool.and(BL.bytes_ok(data), Bool.and(Tar.name_ok(name), Bool.and(Nat.is_lt(String.length(name), 4097n), mok(t)))))

def q4(n: Nat) -> Nat:
  Nat.double(Nat.double(n))

# the potential: 4 (D + H) + c
def ph(+D: Nat, +H: Nat, +c: Nat) -> Nat:
  Nat.add(q4(Nat.add(D, H)), c)

# a data want's phase: done 2, appending 4, at the window's end 3
def dph2(done: Bool, none: Bool) -> Nat:
  match done, none:
    case True{}, k:
      2n
    case False{}, False{}:
      4n
    case False{}, True{}:
      3n

def dph(+left: U32, +t: U32, +n: U32) -> Nat:
  dph2(U32.is_eq(left, 0), U32.is_eq(Tar.umin(left, Tar.pick(U32.is_lt(t, n), (n - t : U32), 0)), 0))

# The window
# ----------

def wmd(e: Bool, +n: U32, +N: Nat, +D: Nat) -> Type:
  match e:
    case True{}:
      {N == D : Nat}
    case False{}:
      Sigma<&1, &1, Nat, q => Sigma<&1, &1, {q4(q) == U32.to_nat(n) : Nat}, h => Sigma<&1, &1, {U32.is_lt(32768, n) == True{} : Bool}, hb => {Nat.is_lt(N, D) == True{} : Bool}>>>

def pwin(-a: Array<U32>, +n: U32, +B: U32, +S: U32, +path: String, +X: List<&2, U32>) -> Type:
  Sigma<&1, &1, {path == "in" : String}, h0 => Sigma<&1, &1, {S == BL.len(X) : U32}, h1 => Sigma<&1, &1, {U32.to_nat(S) == Pk.lenn(X) : Nat}, h2 => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(X), U32.to_nat(B)) == False{} : Bool}, h3 => Sigma<&1, &1, {BL.bytes_ok(X) == True{} : Bool}, hx => Sigma<&1, &1, Bool, e => Sigma<&1, &1, {U32.is_le((S - B : U32), n) == e : Bool}, h5 => Sigma<&1, &1, wmd(e, n, U32.to_nat(n), Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B)))), h6 => Sigma<&1, &1, {U32.is_le(n, Tar.wcap()) == True{} : Bool}, hn => RF.Wn(a, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat(n))>>>>>>>>>

# The want
# --------

def pwant(w: Tar.Want, +files: List<&2, Tar.Wf>, +Y: List<&2, U32>, +n: U32, +F: Nat, +W: List<&2, Tar.Wf>) -> Type:
  match w:
    case Tar.WHead{t}:
      Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, {List.drop(&2, U32, Y, U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, h1 => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, h2 => Sigma<&1, &1, {mok(R) == True{} : Bool}, h3 => Sigma<&1, &1, Nat, H => Sigma<&1, &1, {mn(R) == H : Nat}, hH => Sigma<&1, &1, Nat, q => Sigma<&1, &1, {q4(q) == U32.to_nat(t) : Nat}, h4 => {Nat.is_lt(ph(Pk.lenn(Y), H, 1n), F) == True{} : Bool}>>>>>>>>
    case Tar.WData{name, left, t, next}:
      Sigma<&1, &1, List<&2, U32>, Dp => Sigma<&1, &1, List<&2, U32>, Dr => Sigma<&1, &1, Nat, P => Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, List<&2, Tar.Wf>, F0 => Sigma<&1, &1, {files == Con{Tar.Wf{name, Dp}, F0} : List<&2, Tar.Wf>}, h0 => Sigma<&1, &1, {List.drop(&2, U32, Y, U32.to_nat(t)) == BL.app(Dr, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, h1 => Sigma<&1, &1, {Pk.lenn(Dr) == U32.to_nat(left) : Nat}, h2 => Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, h2n => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, F0), Con{Tar.Wf{name, BL.app(Dp, Dr)}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, h3 => Sigma<&1, &1, {mok(R) == True{} : Bool}, h4 => Sigma<&1, &1, Nat, H => Sigma<&1, &1, {mn(R) == H : Nat}, hH => Sigma<&1, &1, {U32.to_nat(next) == Nat.add(Nat.add(U32.to_nat(t), Pk.lenn(Dr)), P) : Nat}, h5 => Sigma<&1, &1, Nat, q => Sigma<&1, &1, {q4(q) == U32.to_nat(next) : Nat}, h6 => {Nat.is_lt(ph(Pk.lenn(Y), H, dph(left, t, n)), F) == True{} : Bool}>>>>>>>>>>>>>>>>
    case Tar.WEnd{}:
      Sigma<&1, &1, {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}, h => {Nat.is_lt(0n, F) == True{} : Bool}>

# a window and its want
def pwi(w: Tar.Want, -a: Array<U32>, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match src:
    case Tar.CFile{n, B, S, path}:
      Sigma<&1, &1, pwin(a, n, B, S, path, X), h => pwant(w, files, List.drop(&2, U32, X, U32.to_nat(B)), n, F, W)>
    case Tar.CMem{n}:
      Empty
    case Tar.CGz{s, n, eof, path}:
      Empty

# a member's put, pending (its message said): the member's data D from
# off + 512 in the window, then its padding and R's archive
def pput(-a: Array<U32>, +name: String, +off: U32, +size: U32, +n: U32, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match src:
    case Tar.CFile{n2, B, S, path}:
      Sigma<&1, &1, pwin(a, n2, B, S, path, X), h => Sigma<&1, &1, {n2 == n : U32}, he => Sigma<&1, &1, List<&2, U32>, D => Sigma<&1, &1, Nat, P => Sigma<&1, &1, List<&1, T.Member>, R => Sigma<&1, &1, {List.drop(&2, U32, List.drop(&2, U32, X, U32.to_nat(B)), U32.to_nat((off + 512 : U32))) == BL.app(D, BL.app(BL.zeros(P), T.xarchive(R))) : List<&2, U32>}, h1 => Sigma<&1, &1, {Pk.lenn(D) == U32.to_nat(size) : Nat}, h2 => Sigma<&1, &1, {W1.wcat(List.reverse(&2, Tar.Wf, files), Con{Tar.Wf{name, D}, W1.wfs(R)}) == W : List<&2, Tar.Wf>}, h3 => Sigma<&1, &1, {mok(R) == True{} : Bool}, h4 => Sigma<&1, &1, Nat, H => Sigma<&1, &1, {mn(R) == H : Nat}, hH => Sigma<&1, &1, {U32.to_nat(Tar.next_off(off, size)) == Nat.add(Nat.add(U32.to_nat((off + 512 : U32)), Pk.lenn(D)), P) : Nat}, h5 => Sigma<&1, &1, Nat, q => Sigma<&1, &1, {q4(q) == U32.to_nat(Tar.next_off(off, size)) : Nat}, h6 => Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat((off + 512 : U32))) == False{} : Bool}, h7 => {Nat.is_lt(ph(Pk.lenn(List.drop(&2, U32, X, U32.to_nat(B))), H, 4n), F) == True{} : Bool}>>>>>>>>>>>>>>>
    case Tar.CMem{n2}:
      Empty
    case Tar.CGz{s, n2, eof, path}:
      Empty

# The run
# -------

def pin(inner: Tar.St, src: Tar.Src, +F: Nat, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match inner:
    case Tar.SXSay{p, a, name, off, size, n, x, v}:
      Sigma<&1, &1, {x == True{} : Bool}, hx => pput(a, name, off, size, n, src, F, files, X, W)>
    case _:
      Empty

def prun(st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match st:
    case Tar.SOArr{w, src, f, x, v}:
      match ans:
        case Tar.AArr{a}:
          Sigma<&1, &1, {x == True{} : Bool}, hx => pwi(w, a, src, f, files, X, W)>
        case _:
          Empty
    case Tar.SOIn{inner, src, f}:
      match ans:
        case Tar.AGo{}:
          pin(inner, src, f, files, X, W)
        case _:
          Empty
    case _:
      Empty

def pstop(st: Tar.St, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>) -> Type:
  match st:
    case Tar.SEnd{}:
      {List.reverse(&2, Tar.Wf, files) == W : List<&2, Tar.Wf>}
    case _:
      Empty

def ps(stop: Bool, st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match stop:
    case True{}:
      pstop(st, files, W)
    case False{}:
      prun(st, ans, files, X, W)

def pxi(t: Tar.Xt, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match t:
    case Tar.Xt{st, Tar.Xr{ans, files, stop}, w}:
      Sigma<&1, &1, {w == wz(X) : List<&2, Tar.Wf>}, h => ps(stop, st, ans, files, X, W)>

# a request answered from the world, the files so far
def pgi(g: Tar.Go, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  pxi(Tar.xt_turn_w(g, files, wz(X)), X, W)

# what the walk does next
def pai(act: Tar.Act, +files: List<&2, Tar.Wf>, +X: List<&2, U32>, +W: List<&2, Tar.Wf>) -> Type:
  match act:
    case Tar.AcGo{g}:
      pgi(g, files, X, W)
    case Tar.AcWin{w, a, src}:
      Empty
    case Tar.AcRd{w, q, path}:
      Empty

# Numbers
# -------

# a U32's two low bits
def lb0(x: U32) -> Bool:
  match x:
    case U32{WCon{b, r}}:
      b

def lb1(x: U32) -> Bool:
  match x:
    case U32{WCon{b0, WCon{b, r}}}:
      b

# a U32 whose two low bits are clear is 4q
def AL4(p: U32, +h: {U32.and(p, 3) == 0 : U32}) -> Sigma<&1, &1, Nat, q => {q4(q) == U32.to_nat(p) : Nat}>:
  match p:
    case U32{WCon{False{}, WCon{False{}, rest}}}:
      (Word.to_nat(30n, rest), {==})
    case U32{WCon{True{}, WCon{b, rest}}}:
      Arr.C1.Bool.clash.tf(Sigma<&1, &1, Nat, q => {q4(q) == U32.to_nat(U32{WCon{True{}, WCon{b, rest}}}) : Nat}>, Equal.cong(U32, Bool, x => lb0(x), U32.and(U32{WCon{True{}, WCon{b, rest}}}, 3), 0, h))
    case U32{WCon{False{}, WCon{True{}, rest}}}:
      Arr.C1.Bool.clash.tf(Sigma<&1, &1, Nat, q => {q4(q) == U32.to_nat(U32{WCon{False{}, WCon{True{}, rest}}}) : Nat}>, Equal.cong(U32, Bool, x => lb1(x), U32.and(U32{WCon{False{}, WCon{True{}, rest}}}, 3), 0, h))

# the window's capacity is 4q
def WC4() -> Sigma<&1, &1, Nat, q => {q4(q) == U32.to_nat(Tar.wcap()) : Nat}>:
  AL4(Tar.wcap(), {==})

def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# 4a = 4b + T: T is 4q
def QSUB(b: Nat, a: Nat, +T: Nat, +h: {q4(a) == Nat.add(q4(b), T) : Nat}) -> Sigma<&1, &1, Nat, q => {q4(q) == T : Nat}>:
  match b:
    case 0n:
      (a, h)
    case 1n+b1:
      match a:
        case 0n:
          Arr.C1.Bool.clash.ft(Sigma<&1, &1, Nat, q => {q4(q) == T : Nat}>, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 4n+Nat.add(q4(b1), T), 0n, Equal.sym(Nat, 0n, 4n+Nat.add(q4(b1), T), h)))
        case 1n+a1:
          QSUB(b1, a1, T, Equal.cong(Nat, Nat, z => pr(pr(pr(pr(z)))), 4n+q4(a1), 4n+Nat.add(q4(b1), T), h))
