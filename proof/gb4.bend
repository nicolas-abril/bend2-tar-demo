# tar x on gzip'd input (tar_gz_bad): the run's first two steps (the
# size, the first window) bring it to gb2's invariant with no drive steps
# and no requests (START), and a run that finished would leave
# gzip-frame's drive at RDone at some fuel, against the library's
# source_rejected on damaged input (NOFIN). With gb3's IXD over the 2^55
# steps and sf's TOTAL (the run stops), tar x dies (GZM). The magic test
# is taken as its hypothesis hm (the first window's magic, or z).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../core.bend as Tar
import ./fu.bend as Fu
import ./ap.bend as AP
import ./sf.bend as Sf
import ./gb1.bend as G1
import ./gb2.bend as G2
import ./gb3.bend as G3

# The input's size
# ----------------

def ULG(xs: List<&2, U32>, +n: U32) -> {Tar.under(xs, n) == BL.large_go(xs, n) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Bool, Bool, b => (U32.is_lt(n, 1073741824) && b), Tar.under(t, (n + 1 : U32)), BL.large_go(t, (n + 1 : U32)), ULG(t, (n + 1 : U32)))

def LLN(xs: List<&2, U32>, +a: U32) -> {Tar.llen(xs, a) == BL.len_go(xs, a) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      LLN(t, (a + 1 : U32))

# a file of at most 2^30 bytes: its size is its length
def FSL(+z: List<&2, U32>, +h: {BL.large(z) == True{} : Bool}) -> {Tar.fsize(z) == BL.len(z) : U32}:
  %Equal.sym(Bool, Tar.under(z, 0), True{}, Equal.trans(Bool, Tar.under(z, 0), BL.large_go(z, 0), True{}, ULG(z, 0), h)) : {Tar.pick(_, Tar.llen(z, 0), 4294967295) == BL.len(z) : U32}
  LLN(z, 0)

def PKE(c: Bool, +a: U32, +b: U32) -> {Tar.pick(c, a, b) == Dr.pick(c, a, b) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the first window's bytes, as the drive's
def KD(+z: List<&2, U32>, +h: {BL.large(z) == True{} : Bool}) -> {Tar.umin(Tar.fsize(z), Tar.wcap()) == Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)) : U32}:
  %Equal.sym(U32, Tar.fsize(z), BL.len(z), FSL(z, h)) : {Tar.umin(_, Tar.wcap()) == Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)) : U32}
  PKE(U32.is_lt(BL.len(z), 1048560), BL.len(z), 1048560)

# The start
# ---------

def mg(r: Array<U32> & Bool) -> Bool:
  match r:
    case (a, m):
      m

# the drive's start is tar's first source request, no steps taken
def E0(+z: List<&2, U32>, +t: Arr.D.BT, +K: U32, +S: U32, +rest: List<&2, U32>, +ht: {Arr.AR.toArr(t) == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)) : U32}, +hS: {S == BL.len(z) : U32}) -> {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576, 18n), rest, 0, []} : Dr.Ds}:
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), ht) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(_, K, S, 1048576, 18n), rest, 0, []} : Dr.Ds}
  %Equal.sym(U32, K, Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)), hK) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(_)), Array.new(U32, 18n, 0), 0), _, S, 1048576, 18n), rest, 0, []} : Dr.Ds}
  %Equal.sym(U32, S, BL.len(z), hS) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)))), Array.new(U32, 18n, 0), 0), Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)), _, 1048576, 18n), rest, 0, []} : Dr.Ds}
  {==}

# gzip'd: the walk starts at the source's first request
def STB(c: Bool, +hc: {c == True{} : Bool}, +t: Arr.D.BT, +z: List<&2, U32>, +K: U32, +S: U32, +ht: {Arr.AR.toArr(t) == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)) : U32}, +hS: {S == BL.len(z) : U32}) -> G3.XD(Tar.xt_turn_w(Tar.x_gz(c, Arr.AR.toArr(t), True{}, False{}, "in", S, K, Tar.xfuel_at(S)), [], G2.wz(z)), z, Array.new(U32, 18n, 0)):
  match c:
    case True{}:
      G3.TGD(Tar.pl_go(Tar.xfuel_at(S), Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576, 18n), "in"}, True{}, False{}), [], z, Array.new(U32, 18n, 0), G2.PLD(Tar.xfuel_at(S), Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576, 18n), "in"}, z, Array.new(U32, 18n, 0), (Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576, 18n), "in"}, ({==}, ({==}, ([], ({==}, (0n, (0, ([], +rest => E0(z, t, K, S, rest, ht, hK, hS))))))))), True{}, False{}))
    case False{}:
      Arr.C1.Bool.clash.ft(G3.XD(Tar.xt_turn_w(Tar.x_gz(False{}, Arr.AR.toArr(t), True{}, False{}, "in", S, K, Tar.xfuel_at(S)), [], G2.wz(z)), z, Array.new(U32, 18n, 0)), hc)

# the magic test of toArr(t), through ISM
def MGT(+gz: Bool, +t: Arr.D.BT, +h: {Bool.or(gz, mg(Gzip.is_gzip(Arr.AR.toArr(t)))) == True{} : Bool}) -> {Bool.or(gz, U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(gz, U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), Bool.or(gz, mg(Gzip.is_gzip(Arr.AR.toArr(t)))), True{}, Equal.cong(Array<U32> & Bool, Bool, r => Bool.or(gz, mg(r)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), Gzip.is_gzip(Arr.AR.toArr(t)), Equal.sym(Array<U32> & Bool, Gzip.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), AP.ISM(t))), h)

def STA(+gz: Bool, +z: List<&2, U32>, +K: U32, +S: U32, -a1: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a1 : Array<U32>}>, +hm: {Bool.or(gz, mg(Gzip.is_gzip(a1))) == True{} : Bool}, +hb: {a1 == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == Dr.pick(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), BL.len(z), (1048576 - 16 : U32)) : U32}, +hS: {S == BL.len(z) : U32}) -> G3.XD(Tar.xt_turn_w(Tar.x_first(Gzip.is_gzip(a1), gz, True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0)):
  match r:
    case (+t, +e):
      %e : G3.XD(Tar.xt_turn_w(Tar.x_first(Gzip.is_gzip(_), gz, True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0))
      %Equal.sym(Array<U32> & Bool, Gzip.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), AP.ISM(t)) : G3.XD(Tar.xt_turn_w(Tar.x_first(_, gz, True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0))
      STB(Bool.or(gz, U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), MGT(gz, t, Equal.trans(Bool, Bool.or(gz, mg(Gzip.is_gzip(Arr.AR.toArr(t)))), Bool.or(gz, mg(Gzip.is_gzip(a1))), True{}, Equal.cong(Array<U32>, Bool, y => Bool.or(gz, mg(Gzip.is_gzip(y))), Arr.AR.toArr(t), a1, e), hm)), t, z, K, S, Equal.trans(Array<U32>, Arr.AR.toArr(t), a1, Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), e, hb), hK, hS)

# The end
# -------

def OR2(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def INP(+z: List<&2, U32>) -> {Dr.inputs_ok(z, 18n, 1048576, 18n) == True{} : Bool}:
  OR2(Bool.and(U32.is_lt(BL.len(z), (1048576 - 16 : U32)), Bool.and(Nat.is_lt(18n, 29n), U32.is_le((BL.len(z) + 16 : U32), U32.shln(4, 18n)))), Bool.and(Nat.is_eq(18n, 18n), Bool.and(Nat.is_lt(9n, 18n), Bool.and(Nat.is_lt(18n, 28n), U32.is_eq(1048576, U32.shln(4, 18n))))), {==})

# X <= m + X
def FLE(+m: Nat, +X: Nat) -> {Nat.is_le(X, Nat.add(m, X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(X, Nat.add(m, X)), Bool.not(Nat.is_lt(Nat.add(m, X), X)), True{}, Arr.V.Le.lt(X, Nat.add(m, X)), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(Nat.add(m, X), X), False{}, Nt.le.flip(X, Nat.add(m, X), Nt.le.addl(m, X))))
