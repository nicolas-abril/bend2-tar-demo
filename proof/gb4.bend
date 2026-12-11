# tar x on gzip'd input (tar_gz_bad): the run's first two steps (the
# size, the first window) bring it to gb2's invariant with no drive steps
# and no requests (STA), and a run that finished would leave gzip-frame's
# drive at RDone at some fuel, against the library's law source_rejected
# on damaged input (NOFIN). The input's size is its length below 2^64
# (FSN), so tar's first window and size are the drive's (KD). The magic
# test is taken as its hypothesis hm (the first window's magic, or z).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../core.bend as Tar
import ./ap.bend as AP
import ./gb1.bend as G1
import ./gb2.bend as G2
import ./gb3.bend as G3
import ./px16.bend as P16
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/deflate/SPEC.bend as Sp

# The input's size
# ----------------

def LL(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), LL(t))

# a count that ends below 2^64 = B is exact
def LEX(xs: List<&2, U32>, +acc: U64.U64, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(Nat.add(U64.to_nat(acc), Pk.lenn(xs)), B) == True{} : Bool}) -> {U64.to_nat(Tar.len64(xs, acc)) == Nat.add(U64.to_nat(acc), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U64.to_nat(acc), 0n), U64.to_nat(acc), Arr.C4.Nat.add_zero(U64.to_nat(acc)))
    case Con{hd, +t}:
      +A = U64.to_nat(acc)
      +L = Pk.lenn(t)
      +le = Nt.le.rwb(Nat.add(A, 1n), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), Arr.C4.Nat.add_assoc(A, 1n, L), Nt.le.addr(Nat.add(A, 1n), L))
      +h1 = Nt.le.lt(Nat.add(A, 1n), Nat.add(A, 1n+L), B, le, h)
      +c0 = P16.CFg(acc, B, eB, h1)
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), False{}, c0) : {U64.to_nat(Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1))))) == Nat.add(A, 1n+L) : Nat}
      +a1 = U64.add(acc, U64.from_u32(1))
      +ea = Equal.cong(Nat, Nat, z => Nat.add(z, L), U64.to_nat(a1), Nat.add(A, 1n), UP.ADDNC(acc, U64.from_u32(1), c0))
      +e = Equal.trans(Nat, Nat.add(U64.to_nat(a1), L), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), ea, Arr.C4.Nat.add_assoc(A, 1n, L))
      +ih = LEX(t, a1, B, eB, Nt.lt.rw(Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), B, e, h))
      Equal.trans(Nat, U64.to_nat(Tar.len64(t, a1)), Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), ih, e)

# an input below 2^64 = B bytes: its size is its length
def FSN(+z: List<&2, U32>, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), B) == True{} : Bool}) -> {Tar.fsize(z) == U64.from_nat(List.length(&2, U32, z)) : U64.U64}:
  +e1 = Equal.trans(Nat, U64.to_nat(Tar.fsize(z)), Pk.lenn(z), List.length(&2, U32, z), LEX(z, U64.zero(), B, eB, hz), LL(z))
  Equal.trans(U64.U64, Tar.fsize(z), U64.from_nat(U64.to_nat(Tar.fsize(z))), U64.from_nat(List.length(&2, U32, z)), Equal.sym(U64.U64, U64.from_nat(U64.to_nat(Tar.fsize(z))), Tar.fsize(z), UP.FROMTO(Tar.fsize(z))),
    Equal.cong(Nat, U64.U64, y => U64.from_nat(y), U64.to_nat(Tar.fsize(z)), List.length(&2, U32, z), e1))

# the first window's byte count, as the drive's
def KD(+z: List<&2, U32>, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), B) == True{} : Bool}) -> {U64.clamp(Tar.fsize(z), Tar.wcap()) == U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)) : U32}:
  Equal.cong(U64.U64, U32, y => U64.clamp(y, (1048576 - 16 : U32)), Tar.fsize(z), U64.from_nat(List.length(&2, U32, z)), FSN(z, B, eB, hz))

# The start
# ---------

def mg(r: Array<U32> & Bool) -> Bool:
  match r:
    case (a, m):
      m

# the drive's start is tar's first source request, no steps taken
def E0(+z: List<&2, U32>, +t: Arr.D.BT, +K: U32, +S: U64.U64, +rest: List<&2, U32>, +ht: {Arr.AR.toArr(t) == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)) : U32}, +hS: {S == U64.from_nat(List.length(&2, U32, z)) : U64.U64}) -> {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576), rest, U64.zero(), []} : Dr.Ds}:
  %Equal.sym(Array<U32>, Arr.AR.toArr(t), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), ht) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(_, K, S, 1048576), rest, U64.zero(), []} : Dr.Ds}
  %Equal.sym(U32, K, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)), hK) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(_)), Array.new(U32, 18n, 0), 0), _, S, 1048576), rest, U64.zero(), []} : Dr.Ds}
  %Equal.sym(U64.U64, S, U64.from_nat(List.length(&2, U32, z)), hS) : {G2.d0(z, Array.new(U32, 18n, 0), rest) == Dr.DQ{Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)))), Array.new(U32, 18n, 0), 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)), _, 1048576), rest, U64.zero(), []} : Dr.Ds}
  {==}

# gzip'd: the walk starts at the source's first request
def STB(c: Bool, +hc: {c == True{} : Bool}, +t: Arr.D.BT, +z: List<&2, U32>, +K: U32, +S: U64.U64, +ht: {Arr.AR.toArr(t) == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)) : U32}, +hS: {S == U64.from_nat(List.length(&2, U32, z)) : U64.U64}) -> G3.XD(Tar.xt_turn_w(Tar.x_gz(c, Arr.AR.toArr(t), True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0)):
  match c:
    case True{}:
      G3.TGD(Tar.pl_go(Tar.xinner(S), S, Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576), "in"}, True{}, False{}), [], z, Array.new(U32, 18n, 0), G2.PLD(Tar.xinner(S), S, Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576), "in"}, z, Array.new(U32, 18n, 0), (Tar.AcRd{Tar.WHead{0}, Rr.gs_start(Arr.AR.toArr(t), K, S, 1048576), "in"}, ({==}, ({==}, ([], ({==}, (0n, (U64.zero(), ([], +rest => E0(z, t, K, S, rest, ht, hK, hS))))))))), True{}, False{}))
    case False{}:
      Arr.C1.Bool.clash.ft(G3.XD(Tar.xt_turn_w(Tar.x_gz(False{}, Arr.AR.toArr(t), True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0)), hc)

# the magic test of toArr(t), through ISM
def MGT(+gz: Bool, +t: Arr.D.BT, +h: {Bool.or(gz, mg(Gzip.is_gzip(Arr.AR.toArr(t)))) == True{} : Bool}) -> {Bool.or(gz, U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(gz, U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), Bool.or(gz, mg(Gzip.is_gzip(Arr.AR.toArr(t)))), True{}, Equal.cong(Array<U32> & Bool, Bool, r => Bool.or(gz, mg(r)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), Gzip.is_gzip(Arr.AR.toArr(t)), Equal.sym(Array<U32> & Bool, Gzip.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), AP.ISM(t))), h)

def STA(+gz: Bool, +z: List<&2, U32>, +K: U32, +S: U64.U64, -a1: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a1 : Array<U32>}>, +hm: {Bool.or(gz, mg(Gzip.is_gzip(a1))) == True{} : Bool}, +hb: {a1 == Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0) : Array<U32>}, +hK: {K == U64.clamp(U64.from_nat(List.length(&2, U32, z)), (1048576 - 16 : U32)) : U32}, +hS: {S == U64.from_nat(List.length(&2, U32, z)) : U64.U64}) -> G3.XD(Tar.xt_turn_w(Tar.x_first(Gzip.is_gzip(a1), gz, True{}, False{}, "in", S, K), [], G2.wz(z)), z, Array.new(U32, 18n, 0)):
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

# tar's input windows: 2^18 words, 1 MiB (inputs_ok's second case)
def INP(+z: List<&2, U32>) -> {Dr.inputs_ok(z, 18n, 1048576, 18n) == True{} : Bool}:
  OR2(Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((1048576 - 16 : U32))), Bool.and(Nat.is_lt(18n, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, 18n))))), Bool.and(Nat.is_eq(18n, 18n), Bool.and(Nat.is_lt(9n, 18n), Bool.and(Nat.is_lt(18n, 28n), U32.is_eq(1048576, U32.shln(4, 18n))))), {==})

# X <= m + X
def FLE(+m: Nat, +X: Nat) -> {Nat.is_le(X, Nat.add(m, X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(X, Nat.add(m, X)), Bool.not(Nat.is_lt(Nat.add(m, X), X)), True{}, Arr.V.Le.lt(X, Nat.add(m, X)), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(Nat.add(m, X), X), False{}, Nt.le.flip(X, Nat.add(m, X), Nt.le.addl(m, X))))

# Dr.run's start is d0's (any d: no literal array is ever expanded)
def HAD(+z: List<&2, U32>, +d: Nat, +f: Nat, +ss: List<&2, U32>) -> {Dr.run(f, z, ss, d, 1048576, 18n) == Dr.drive(f, G2.d0(z, Array.new(U32, d, 0), ss), z, Rr.out_lim()) : Dr.Dv}:
  {==}

def HAT(+z: List<&2, U32>, -a0: Array<U32>) -> Type:
  @+f: Nat -> @+ss: List<&2, U32> -> {Dr.run(f, z, ss, 18n, 1048576, 18n) == Dr.drive(f, G2.d0(z, a0, ss), z, Rr.out_lim()) : Dr.Dv}

# the drive of damaged input, at the fuel m + 4|z| + P, is bad (the
# library's law source_rejected)
def NB(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +L: List<&2, U32>, +hL: {Dr.all_ge(L, 32768) == True{} : Bool}, +m: Nat, +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}) -> {Dr.bad(Dr.run(Nat.add(m, Nat.add(Nat.mul(4n, Pk.lenn(z)), P)), z, G1.ap(L, []), 18n, 1048576, 18n)) == True{} : Bool}:
  GzL.source_rejected(z, out, v, isb, hz, ho, G1.ap(L, []), G1.AGA(L, [], hL, {==}), 18n, 1048576, 18n, INP(z), P, hp, Nat.add(m, Nat.add(Nat.mul(4n, Pk.lenn(z)), P)), FLE(m, Nat.add(Nat.mul(4n, Pk.lenn(z)), P)))

# a drive bad at m + X that stops at RDone in m steps: absurd
def NF(+z: List<&2, U32>, a0: Array<U32>, ha: HAT(z, a0), +ss: List<&2, U32>, +m: Nat, +X: Nat, -A: List<&2, Dr.Wv>, e: {G1.dst(m, G2.d0(z, a0, ss), z, Rr.out_lim()) == Dr.DEnd{A, Rr.RDone{}} : Dr.Ds}, hb: {Dr.bad(Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n)) == True{} : Bool}) -> Empty:
  +hr : {Dr.bad(Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n)) == Dr.bad(Dr.drive(Nat.add(m, X), G2.d0(z, a0, ss), z, Rr.out_lim())) : Bool} = Equal.cong(Dr.Dv, Bool, y => Dr.bad(y), Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n), Dr.drive(Nat.add(m, X), G2.d0(z, a0, ss), z, Rr.out_lim()), ha(Nat.add(m, X), ss))
  +hd : {Dr.bad(Dr.drive(Nat.add(m, X), G2.d0(z, a0, ss), z, Rr.out_lim())) == False{} : Bool} = Equal.cong(Dr.Dv, Bool, y => Dr.bad(y), Dr.drive(Nat.add(m, X), G2.d0(z, a0, ss), z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, A), Rr.RDone{}}, G1.DEN(m, G2.d0(z, a0, ss), z, Rr.out_lim(), X, A, Rr.RDone{}, e))
  Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, Dr.bad(Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n)), False{}, Equal.sym(Bool, Dr.bad(Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n)), True{}, hb), Equal.trans(Bool, Dr.bad(Dr.run(Nat.add(m, X), z, ss, 18n, 1048576, 18n)), Dr.bad(Dr.drive(Nat.add(m, X), G2.d0(z, a0, ss), z, Rr.out_lim())), False{}, hr, hd)))

# damaged input: the drive does not stop at RDone
def NOFIN(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, a0: Array<U32>, ha: HAT(z, a0), +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}, d: G2.DN(z, a0)) -> Empty:
  match d:
    case (+L, r1):
      match r1:
        case (+hL, r2):
          match r2:
            case (+m, r3):
              match r3:
                case (+A, e):
                  NF(z, a0, ha, G1.ap(L, []), m, Nat.add(Nat.mul(4n, Pk.lenn(z)), P), A, e, NB(z, out, v, isb, hz, ho, L, hL, m, P, hp))
