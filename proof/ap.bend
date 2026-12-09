# The window's arrays, for tar x against gzip-frame's drive (drive.bend):
# tar's fill (wb_go) is the drive's (put_bytes), the same code (WBP); a
# member's data read (rb_go), the drive's window read (get_bytes) and the
# gzip magic test (ISM) hand back the array they read, toArr(t) for a
# Data tree t (every array is one: ustar's wb.bend MIR), with the bytes
# they read (rbm, gbm: Words.byte_at is wb.bend's BAM).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../core.bend as Tar

# a byte set: the same code (ih: the fill on from any array)
def WBS(+t: List<&2, U32>, r: Array<U32> & U32, +q: U32, +sh: U32, +h: U32, +j: U32, ih: @a: Array<U32> -> {Tar.wb_go(t, a, j) == Dr.put_bytes(t, a, j) : Array<U32>}) -> {Tar.wb_go(t, Tar.wb_set(r, q, sh, h), j) == Dr.put_bytes(t, Dr.put_byte(r, q, sh, h), j) : Array<U32>}:
  match r:
    case (a, +w):
      ih(Array.set(U32, a, q, ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((h .&. 255 : U32), U32.to_nat(sh)) : U32)))

# tar's fill is the drive's
def WBP(xs: List<&2, U32>, a: Array<U32>, +j: U32) -> {Tar.wb_go(xs, a, j) == Dr.put_bytes(xs, a, j) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      WBS(t, Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), h, (j + 1 : U32), a2 => WBP(t, a2, (j + 1 : U32)))

# rb_go's bytes: k from j, reversed onto out
def rbm(+t: Arr.D.BT, k: Nat, +out: List<&2, U32>, +j: U32) -> List<&2, U32>:
  match k:
    case 0n:
      out
    case 1n+p:
      rbm(t, p, Con{WB.MB(t, U32.to_nat(j)), out}, (j + 1 : U32))

def RBP(+t: Arr.D.BT, k: Nat, +out: List<&2, U32>, +j: U32) -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), out}, j) == Tar.Rb{Arr.AR.toArr(t), rbm(t, k, out, j)} : Tar.Rb}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat(j))), WB.BAM(t, j, U32.to_nat(j), {==})) : {Tar.rb_go(p, Tar.rb_cons(_, out), (j + 1 : U32)) == Tar.Rb{Arr.AR.toArr(t), rbm(t, 1n+p, out, j)} : Tar.Rb}
      RBP(t, p, Con{WB.MB(t, U32.to_nat(j)), out}, (j + 1 : U32))

# the drive's window read: the same bytes
def GBP(+t: Arr.D.BT, k: Nat, +acc: List<&2, U32>, +j: U32) -> {Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j) == Dr.Gb{Arr.AR.toArr(t), rbm(t, k, acc, j)} : Dr.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), WB.MB(t, U32.to_nat(j))), WB.BAM(t, j, U32.to_nat(j), {==})) : {Dr.get_bytes(p, Dr.gb_cons(_, acc), (j + 1 : U32)) == Dr.Gb{Arr.AR.toArr(t), rbm(t, 1n+p, acc, j)} : Dr.Gb}
      GBP(t, p, Con{WB.MB(t, U32.to_nat(j)), acc}, (j + 1 : U32))

# the magic test hands back the array as it is
def ISM(+t: Arr.D.BT) -> {Gz.is_gzip(Arr.AR.toArr(t)) == (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)) : Array<U32> & Bool}:
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), WB.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), WB.GG(t, 1))
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)), e1, e2)
