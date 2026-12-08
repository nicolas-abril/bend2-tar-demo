# tar's extract depth: run_extract packs its n input bytes (n =
# Tar.llen(z, 0)) at depth_for(n / 4 + 4); D4.* are the input-side size
# facts there for z + 20 <= Bd(K) bytes (gralha-gzip-frame's law size),
# D4.m the room gralha-gzip-frame's law verified_at asks for, and ll.bl
# Tar.llen as BL.len.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../core.bend as Tar

# Quarters at depth_for(n / 4 + 4)
# ----------------------------------

def q4.l4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l4(x)

def q4.g4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 8n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g4(x)

def IN4.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 4 : U32)) == Nat.add(Pk.q4(N), 4n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T4 = U32.to_nat(4)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = Lk.ge.add2(N, 20n, Pk.q4(N), T4, Lk.q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T4), Nat.add(N, 20n), U, h1, Lk.bdu(Nat.add(N, 20n), K, hK, hB))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T4), U), Nat.is_lt(Nat.add(Pk.q4(N), T4), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T4), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 4)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T4), Nat.add(Pk.q4(N), 4n), Arr.BP.U.add(U32.shrn(n, 2n), 4, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def IN4.G(+N: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n)) == False{} : Bool}:
  Lk.dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n), Lk.ge.trans(Lk.Bd(K), Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n))), Arr.BP.lt.succ.flip(Nat.add(N, 20n), Lk.Bd(K), hB), q4.l4(N)))

def IN4.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 4 : U32))) == False{} : Bool}:
  Lk.DFB.le(((n >> 2n) + 4 : U32), Nat.add(Pk.q4(N), 4n), IN4.v(n, N, hn, K, hK, hB), K, Nt.lt.addr(2n, K, 32n, hK), IN4.G(N, K, hB))

def IN4.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 4 : U32)), K, 32n, IN4.le(n, N, hn, K, hK, hB), Nt.lt.addr(2n, K, 32n, hK))

def IN4.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 2n+K, 32n, IN4.le(n, N, hn, K, hK, hB), hK)

# N + 8 < Bd(depth): 8 bytes of zeros past the input fit
def IN4.room(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(Words.depth_for(((n >> 2n) + 4 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 4 : U32)
  +G = Nat.add(Pk.q4(N), 4n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Lk.DFB.ge(need, G, IN4.v(n, N, hn, K, hK, hB), K, Nt.lt.addr(2n, K, 32n, hK), IN4.G(N, K, hB))
  Nt.lt.le(Nat.double(Nat.double(G)), Nat.add(N, 8n), Nat.double(Nat.double(P)), q4.g4(N), Nt.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), Lk.dd.le(P, G, g)))

# Tar.llen is Lk.posn
def ll.eq(+xs: List<&2, U32>, +p: U32) -> {Tar.llen(xs, p) == Lk.posn(xs, p) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ll.eq(t, (p + 1 : U32))

# Tar.llen(z, 0) is z's length
def ll.v(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(Tar.llen(z, 0)) == Pk.lenn(Lk.rev_onto(z, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(Tar.llen(z, 0)), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), Equal.cong(U32, Nat, w => U32.to_nat(w), Tar.llen(z, 0), Lk.posn(z, 0), ll.eq(z, 0)),
    Lk.posn.ok(K, hK, z, [], 0, {==}, Lk.lb.lt(Pk.lenn(Lk.rev_onto(z, [])), K, Lk.lb.ro(z, K, hB))))

# Exported: the input side at tar's extract depth D4 = depth_for(n / 4 + 4),
# n = Tar.llen(z, 0), for z + 20 <= Bd(K) bytes, 2 + K < 32
def D4.e(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  IN4.e(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Lk.lb.ro(z, K, hB))

def D4.e2(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  IN4.e2(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Lk.lb.ro(z, K, hB))

# z and 8 bytes of zeros fit
def D4.room(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))) == True{} : Bool}:
  IN4.room(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Lk.lb.ro(z, K, hB))

# z fits
def D4.lt(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))) == True{} : Bool}:
  Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 8n, Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32))), D4.room(z, K, hK, hB))

# ... the same, read on z (gralha-gzip-frame's law verified_at's room)
def D4.m(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))), Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))), Pk.lenn(z), Pk.lenn(Lk.rev_onto(z, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z))),
    D4.room(z, K, hK, hB))

# Tar.llen(z, 0) is BL.len(z)
def ll.bl(+z: List<&2, U32>) -> {BL.len(z) == Tar.llen(z, 0) : U32}:
  Equal.trans(U32, BL.len(z), Lk.posn(z, 0), Tar.llen(z, 0), Lk.lg.eq(z, 0), Equal.sym(U32, Tar.llen(z, 0), Lk.posn(z, 0), ll.eq(z, 0)))

