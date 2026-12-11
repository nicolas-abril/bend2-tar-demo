# A header in tar x's window: the window's bytes (unpack of its array)
# are Y's first T + |head| + m, and Y from T starts with a member's head
# (or the zero block that ends the archive): ustar's read_head
# (read_end_at) reads it at T (RH, RE).
import Base
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP
import ../../bend2-libs/u64/u64.bend as U64
import ./rw.bend as RW

# the window's bytes as pre, H, then the rest of the window
def WS(+Y: List<&2, U32>, +T: Nat, +H: List<&2, U32>, +m: Nat, +Q: List<&2, U32>, -ar: Array<U32>, +n: U32,
    +hw: {BL.unpack(ar, n) == List.take(&2, U32, Y, Nat.add(T, Nat.add(Pk.lenn(H), m))) : List<&2, U32>},
    +hd: {List.drop(&2, U32, Y, T) == BL.app(H, Q) : List<&2, U32>})
    -> {BL.unpack(ar, n) == BL.app(List.take(&2, U32, Y, T), BL.app(H, List.take(&2, U32, Q, m))) : List<&2, U32>}:
  -L = List<&2, U32>
  +P = List.take(&2, U32, Y, T)
  +M = Nat.add(Pk.lenn(H), m)
  Equal.trans(L, BL.unpack(ar, n), List.take(&2, U32, Y, Nat.add(T, M)), BL.app(P, BL.app(H, List.take(&2, U32, Q, m))), hw,
    Equal.trans(L, List.take(&2, U32, Y, Nat.add(T, M)), BL.app(P, List.take(&2, U32, List.drop(&2, U32, Y, T), M)), BL.app(P, BL.app(H, List.take(&2, U32, Q, m))), RW.TS(Y, T, M),
      Equal.trans(L, BL.app(P, List.take(&2, U32, List.drop(&2, U32, Y, T), M)), BL.app(P, List.take(&2, U32, BL.app(H, Q), M)), BL.app(P, BL.app(H, List.take(&2, U32, Q, m))),
        Equal.cong(L, L, z => BL.app(P, List.take(&2, U32, z, M)), List.drop(&2, U32, Y, T), BL.app(H, Q), hd),
        Equal.cong(L, L, z => BL.app(P, z), List.take(&2, U32, BL.app(H, Q), M), BL.app(H, List.take(&2, U32, Q, m)), RW.TAk(H, m, Q)))))

# a member's head at T
def RH(ar: Array<U32>, +n: U32, +Y: List<&2, U32>, +T: Nat, +m: Nat, +name: String, +size: U64.U64, +Q: List<&2, U32>,
    +hw: {BL.unpack(ar, n) == List.take(&2, U32, Y, Nat.add(T, Nat.add(Pk.lenn(BL.str_bytes(Ustar.entry_head(name, size))), m))) : List<&2, U32>},
    +hd: {List.drop(&2, U32, Y, T) == BL.app(BL.str_bytes(Ustar.entry_head(name, size)), Q) : List<&2, U32>},
    +hT: {Pk.lenn(List.take(&2, U32, Y, T)) == T : Nat},
    +big: {BL.large(BL.unpack(ar, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == T : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == T : Nat},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Ustar.header_at_x(ar, off, n) == Ustar.Hdr{ar, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  +H = BL.str_bytes(Ustar.entry_head(name, size))
  +P = List.take(&2, U32, Y, T)
  UL.read_head(ar, n, P, name, size, List.take(&2, U32, Q, m), WS(Y, T, H, m, Q, ar, n, hw, hd), big, off,
    Equal.trans(Nat, U32.to_nat(off), T, Pk.lenn(P), hoff, Equal.sym(Nat, Pk.lenn(P), T, hT)), q,
    Equal.trans(Nat, Nat.double(Nat.double(q)), T, Pk.lenn(P), hq, Equal.sym(Nat, Pk.lenn(P), T, hT)), hc, hb)

# the zero block at T
def RE(ar: Array<U32>, +n: U32, +Y: List<&2, U32>, +T: Nat, +m: Nat, +Q: List<&2, U32>,
    +hw: {BL.unpack(ar, n) == List.take(&2, U32, Y, Nat.add(T, Nat.add(Pk.lenn(BL.zeros(512n)), m))) : List<&2, U32>},
    +hd: {List.drop(&2, U32, Y, T) == BL.app(BL.zeros(512n), Q) : List<&2, U32>},
    +hT: {Pk.lenn(List.take(&2, U32, Y, T)) == T : Nat},
    +big: {BL.large(BL.unpack(ar, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == T : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == T : Nat})
    -> {Ustar.header_at_x(ar, off, n) == Ustar.Hdr{ar, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +P = List.take(&2, U32, Y, T)
  UL.read_end_at(ar, n, P, List.take(&2, U32, Q, m), WS(Y, T, BL.zeros(512n), m, Q, ar, n, hw, hd), big, off,
    Equal.trans(Nat, U32.to_nat(off), T, Pk.lenn(P), hoff, Equal.sym(Nat, Pk.lenn(P), T, hT)), q,
    Equal.trans(Nat, Nat.double(Nat.double(q)), T, Pk.lenn(P), hq, Equal.sym(Nat, Pk.lenn(P), T, hT)))
