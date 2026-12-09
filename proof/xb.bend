# tar x's two stops on bad input (LAWS' tar_gz_bad, tar_bad_header).
# gzip'd input whose trailer disagrees with the decoded bytes (Wo.gz_bad,
# with the textbook CRC Crc32.pure) fails Gzip.decode_verified's check
# (gralha-gzip-frame's law rejected) and dies before the walk, so tar x
# writes nothing (GZBAD). A header whose checksum fails reads as kind
# Ustar.bad_kind(), and the walk dies there with the files it wrote before
# it (BADH).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/gget.bend as G
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/byte-words/words.bend as Words
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/gzip-frame/SPEC.bend as G2
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/deflate/proof/cs14.bend as Cs
import ./td.bend as TD
import ./aw.bend as Aw
import ./gx.bend as GX

# Bad gzip input
# --------------

# a stop with nothing written is the empty list, at any depth
def DEAD(d: Nat, st: Tar.St, ans: Tar.Ans) -> {Tar.xt_out(Tar.xt_run(d, Tar.Xt{st, Tar.Xr{ans, [], True{}}})) == [] : List<&2, Tar.Wf>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Bool.not(x) is True when x is False
def NOTT(x: Bool, +h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

# a verified decode that did not pass stops the walk with nothing written
def WCD(+d: Nat, g: Gzip.Gv, +h: {Gzip.passed(g) == False{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(g, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match g:
    case Gzip.GzOk{a, +m}:
      Arr.C1.Bool.clash.tf({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_check(Gzip.GzOk{a, m}, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)
    case Gzip.GzBadCrc{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})
    case Gzip.GzBadSize{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})
    case Gzip.GzBadData{}:
      DEAD(d, Tar.SDie{}, Tar.AGo{})

# gzip'd input (z) whose decode fails the check: nothing written
def BZ(+d: Nat, z: Bool, +t: Arr.D.BT, +n: U32, +h: {z == True{} : Bool}, +hp: {Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), n)) == False{} : Bool}) -> {Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(z, Arr.AR.toArr(t), n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}:
  match z:
    case True{}:
      WCD(d, Gzip.decode_verified(Arr.AR.toArr(t), n), hp)
    case False{}:
      Arr.C1.Bool.clash.ft({Tar.xt_out(Tar.xt_run(d, Tar.xt_turn(Tar.walk_gz(False{}, Arr.AR.toArr(t), n, True{}, False{}), []))) == [] : List<&2, Tar.Wf>}, h)

# Exported: tar x of damaged gzip input (SPEC.bend's Damaged: no bytes;
# stray bytes after the members; a member whose CRC32 or ISIZE is not its
# data's), read as gzip (z, or its magic), writes nothing: the input packed
# at tar's depth (aw's wb.new) is what gralha-gzip-frame's law rejected
# takes (8 bytes of room: td's D4.m)
def GZBAD(+bytes: List<&2, U32>, gz: Bool, +out: List<&2, U32>, v: G2.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +okz: {BL.large(bytes) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +gin: {Wo.gz_in(bytes, gz) == True{} : Bool}) -> {Tar.run_extract(bytes, gz) == [] : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  +n = Tar.llen(bytes, 0)
  +D = Words.depth_for(((n >> 2n) + 4 : U32))
  +hB = Cs.large.hB(bytes, okz, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}))
  +hd = TD.D4.e(bytes, 29n, {==}, hB)
  +h2 = TD.D4.e2(bytes, 29n, {==}, hB)
  +hl = TD.D4.lt(bytes, 29n, {==}, hB)
  +t = Pk.packr(D, Lk.rev_onto(bytes, []))
  +MB = U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)
  +ew = Aw.wb.new(D, hd, h2, bytes, hl)
  +e1 = Equal.cong(Array<U32> & Bool, L, r => Tar.xt_out(Tar.xt_run(Tar.depth(), Tar.xt_turn(Tar.walk_peek(r, n, gz, True{}, False{}), []))), Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, D, 0), 0)), (Arr.AR.toArr(t), MB),
    Equal.trans(Array<U32> & Bool, Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, D, 0), 0)), Gzip.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), MB), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gzip.is_gzip(a), Tar.wb_go(bytes, Array.new(U32, D, 0), 0), Arr.AR.toArr(t), ew), GX.ISM(t)))
  +hz = Equal.trans(Bool, (gz || MB), Wo.gz_in(bytes, gz), True{},
    Equal.sym(Bool, Wo.gz_in(bytes, gz), (gz || MB), Equal.cong(Array<U32> & Bool, Bool, r => Wo.gz_in_peek(r, gz), Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, D, 0), 0)), (Arr.AR.toArr(t), MB),
      Equal.trans(Array<U32> & Bool, Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, D, 0), 0)), Gzip.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), MB), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gzip.is_gzip(a), Tar.wb_go(bytes, Array.new(U32, D, 0), 0), Arr.AR.toArr(t), ew), GX.ISM(t)))),
    gin)
  +hp0 = GzL.rejected(bytes, out, v, isb, okz, ok, D, h2, TD.D4.m(bytes, 29n, {==}, hB))
  +hp = Equal.trans(Bool, Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), n)), Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), BL.len(bytes))), False{},
    Equal.cong(U32, Bool, k => Gzip.passed(Gzip.decode_verified(Arr.AR.toArr(t), k)), n, BL.len(bytes), Equal.sym(U32, BL.len(bytes), n, TD.ll.bl(bytes))), hp0)
  Equal.trans(L, Tar.run_extract(bytes, gz), Tar.xt_out(Tar.xt_run(Tar.depth(), Tar.xt_turn(Tar.walk_peek((Arr.AR.toArr(t), MB), n, gz, True{}, False{}), []))), [], e1,
    BZ(Tar.depth(), (gz || MB), t, n, hz, hp))

# A bad header
# ------------

# Exported: the walk at a header whose checksum fails stops there, with
# the files written before it
def BADH(fuel: Nat, +f: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32, +extract: Bool, +verbose: Bool, +files: List<&2, Tar.Wf>) -> {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      {==}
