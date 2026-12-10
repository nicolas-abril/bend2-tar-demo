# Helpers of tar x's round trip: the files as members (wfs, wcat), names
# (nm_ok, EMIT, EMITv) and rb_go reading a member's data from a packed
# archive (DATA). (The whole-archive walk that followed, WALKR, is from
# before streaming: git show 56c0238:proof/wk1.bend.)
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/byte-words/words.bend as Words
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../world.bend as Wo
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./md.bend as MD
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP

# Files
# -----

# the members as the files tar x writes
def wfs(ms: List<&1, T.Member>) -> List<&2, Tar.Wf>:
  match ms:
    case Nil{}:
      []
    case Con{T.Member{name, data}, t}:
      Con{Tar.Wf{name, data}, wfs(t)}

def wcat(xs: List<&2, Tar.Wf>, ys: List<&2, Tar.Wf>) -> List<&2, Tar.Wf>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Con{h, wcat(t, ys)}

def wcat.nil(xs: List<&2, Tar.Wf>) -> {wcat(xs, []) == xs : List<&2, Tar.Wf>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{h, l}, wcat(t, []), t, wcat.nil(t))

def wcat.assoc(a: List<&2, Tar.Wf>, +b: List<&2, Tar.Wf>, +c: List<&2, Tar.Wf>) -> {wcat(wcat(a, b), c) == wcat(a, wcat(b, c)) : List<&2, Tar.Wf>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{h, l}, wcat(wcat(t, b), c), wcat(t, wcat(b, c)), wcat.assoc(t, b, c))

# reversing onto acc is the reversal, then acc
def rvg(xs: List<&2, Tar.Wf>, +acc: List<&2, Tar.Wf>) -> {List.reverse.go(&2, Tar.Wf, xs, acc) == wcat(List.reverse.go(&2, Tar.Wf, xs, []), acc) : List<&2, Tar.Wf>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +r = List.reverse.go(&2, Tar.Wf, t, [])
      Equal.trans(List<&2, Tar.Wf>, List.reverse.go(&2, Tar.Wf, t, Con{h, acc}), wcat(r, Con{h, acc}), wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc),
        rvg(t, Con{h, acc}),
        Equal.sym(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc), wcat(r, Con{h, acc}),
          Equal.trans(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, t, [h]), acc), wcat(wcat(r, [h]), acc), wcat(r, Con{h, acc}),
            Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => wcat(l, acc), List.reverse.go(&2, Tar.Wf, t, [h]), wcat(r, [h]), rvg(t, [h])),
            wcat.assoc(r, [h], acc))))

# one more file written
def wstep(+files: List<&2, Tar.Wf>, +w: Tar.Wf, +rest: List<&2, Tar.Wf>) -> {wcat(List.reverse(&2, Tar.Wf, Con{w, files}), rest) == wcat(List.reverse(&2, Tar.Wf, files), Con{w, rest}) : List<&2, Tar.Wf>}:
  +r = List.reverse.go(&2, Tar.Wf, files, [])
  Equal.trans(List<&2, Tar.Wf>, wcat(List.reverse.go(&2, Tar.Wf, files, [w]), rest), wcat(wcat(r, [w]), rest), wcat(r, Con{w, rest}),
    Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => wcat(l, rest), List.reverse.go(&2, Tar.Wf, files, [w]), wcat(r, [w]), rvg(files, [w])),
    wcat.assoc(r, [w], rest))

# Byte lists
# ----------

def rvu(xs: List<&2, U32>, acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      rvu(t, Con{h, acc})

def roro(x: List<&2, U32>, +acc: List<&2, U32>, +y: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(x, acc), y) == Lk.rev_onto(acc, BL.app(x, y)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      roro(t, Con{h, acc}, y)

# xr_put's reversal undoes rb_go's
def RVD(+data: List<&2, U32>) -> {List.reverse(&2, U32, Lk.rev_onto(data, [])) == data : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.reverse.go(&2, U32, Lk.rev_onto(data, []), []), Lk.rev_onto(Lk.rev_onto(data, []), []), data, rvu(Lk.rev_onto(data, []), []),
    Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(data, []), []), BL.app(data, []), data, roro(data, [], []), Lk.app.nil(data)))

# Safe names
# ----------

# every member's name is one tar x writes as it is (Tar.name_ok: relative,
# not empty, no ".." component)
def nm_ok(ms: List<&1, T.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{T.Member{name, data}, t}:
      Tar.name_ok(name) && nm_ok(t)

def not.t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def nok.h(+s: String, h: {Tar.name_ok(s) == True{} : Bool}) -> {Ustar.head_is(s, 47) == False{} : Bool}:
  not.t(Ustar.head_is(s, 47), Arr.BP.and.l(Bool.not(Ustar.head_is(s, 47)), Bool.not(Tar.unsafe(s)), h))

def nok.u(+s: String, h: {Tar.name_ok(s) == True{} : Bool}) -> {Tar.unsafe(s) == False{} : Bool}:
  not.t(Tar.unsafe(s), Arr.BP.and.r(Bool.not(Ustar.head_is(s, 47)), Bool.not(Tar.unsafe(s)), h))

def CL0(s: String) -> {Tar.clean(s, False{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# a regular member with a safe name is put as it is
def EMIT(+p: Nat, -a: Array<U32>, +name: String, +sz: U64.U64, +off: U32, +n: U32, +h: {Tar.name_ok(name) == True{} : Bool}) -> {Tar.walk_emit(True{}, True{}, False{}, p, a, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), 0}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}:
  %Equal.sym(Bool, Ustar.head_is(name, 47), False{}, nok.h(name, h)) : {Tar.walk_put(Tar.unsafe(Tar.clean(name, _)), False{}, p, a, Tar.clean(name, _), name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), 0}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  %Equal.sym(String, Tar.clean(name, False{}), name, CL0(name)) : {Tar.walk_put(Tar.unsafe(_), False{}, p, a, _, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), 0}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  %Equal.sym(Bool, Tar.unsafe(name), False{}, nok.u(name, h)) : {Tar.walk_put(_, False{}, p, a, name, name, sz, off, n) == Tar.Go{Tar.QPut{name, a, (off + 512 : U32), 0}, Tar.SXPut{p, off, sz, n, True{}, False{}}} : Tar.Go}
  {==}

# verbose, its line comes first
def EMITv(+p: Nat, -a: Array<U32>, +name: String, +sz: U64.U64, +off: U32, +n: U32, +h: {Tar.name_ok(name) == True{} : Bool}) -> {Tar.walk_emit(True{}, True{}, True{}, p, a, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}:
  %Equal.sym(Bool, Ustar.head_is(name, 47), False{}, nok.h(name, h)) : {Tar.walk_put(Tar.unsafe(Tar.clean(name, _)), True{}, p, a, Tar.clean(name, _), name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  %Equal.sym(String, Tar.clean(name, False{}), name, CL0(name)) : {Tar.walk_put(Tar.unsafe(_), True{}, p, a, _, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  %Equal.sym(Bool, Tar.unsafe(name), False{}, nok.u(name, h)) : {Tar.walk_put(_, True{}, p, a, name, name, sz, off, n) == Tar.Go{Tar.QSay{String.append("x ", name)}, Tar.SXSay{p, a, name, off, sz, n, True{}, True{}}} : Tar.Go}
  {==}

# Reading up
# ----------

# positions P .. P + k - 1 reversed onto acc (rb_go's list)
def RAp(+rs: List<&2, U32>, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+p:
      RAp(rs, p, 1n+P, Con{Pk.Sp(rs, P), acc})

# rb_go reads k bytes up from P
def RBR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), acc}, j) == Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), RAp(rs, k, P, acc)} : Tar.Rb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{Pk.Sp(rs, P), acc}
      +B = Lk.Bd(d)
      Equal.trans(Tar.Rb, Tar.rb_go(p, Tar.rb_cons(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), acc), (j + 1 : U32)), Tar.rb_go(p, Tar.rb_cons((Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), acc), (j + 1 : U32)), Tar.Rb{Arr.AR.toArr(Pk.packr(d, rs)), RAp(rs, p, 1n+P, c)},
        Equal.cong(Array<U32> & U32, Tar.Rb, r => Tar.rb_go(p, Tar.rb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), Lk.RDB(d, hd, rs, hl, j, P, hj, Nt.ab.p(P, p, B, hb))),
        RBR(d, hd, h2, rs, hl, p, 1n+P, c, (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, Nt.ab.s(P, p, B, hb)), Nt.ab.lt(P, p, B, hb)))

# URp peeled from the bottom
def URb(+rs: List<&2, U32>, p: Nat, +P: Nat, +acc: List<&2, U32>) -> {Lk.URp(rs, 1n+p, P, acc) == Con{Pk.Sp(rs, P), Lk.URp(rs, p, 1n+P, acc)} : List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Con{Pk.Sp(rs, z), acc}, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))
    case 1n+(+q):
      +a2 : List<&2, U32> = Con{Pk.Sp(rs, Nat.add(P, 1n+q)), acc}
      Equal.trans(List<&2, U32>, Lk.URp(rs, 1n+q, P, a2), Con{Pk.Sp(rs, P), Lk.URp(rs, q, 1n+P, a2)}, Con{Pk.Sp(rs, P), Lk.URp(rs, q, 1n+P, Con{Pk.Sp(rs, 1n+Nat.add(P, q)), acc})},
        URb(rs, q, P, a2),
        Equal.cong(Nat, List<&2, U32>, z => Con{Pk.Sp(rs, P), Lk.URp(rs, q, 1n+P, Con{Pk.Sp(rs, z), acc})}, Nat.add(P, 1n+q), 1n+Nat.add(P, q), Arr.C4.Nat.add_succ(P, q)))

# the ascending read is the descending one reversed
def RAU(+rs: List<&2, U32>, k: Nat, +P: Nat, +acc: List<&2, U32>) -> {RAp(rs, k, P, acc) == Lk.rev_onto(Lk.URp(rs, k, P, []), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{Pk.Sp(rs, P), acc}
      Equal.trans(List<&2, U32>, RAp(rs, p, 1n+P, c), Lk.rev_onto(Lk.URp(rs, p, 1n+P, []), c), Lk.rev_onto(Lk.URp(rs, 1n+p, P, []), acc),
        RAU(rs, p, 1n+P, c),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, acc), Con{Pk.Sp(rs, P), Lk.URp(rs, p, 1n+P, [])}, Lk.URp(rs, 1n+p, P, []), Equal.sym(List<&2, U32>, Lk.URp(rs, 1n+p, P, []), Con{Pk.Sp(rs, P), Lk.URp(rs, p, 1n+P, [])}, URb(rs, p, P, []))))

# a member's data read by rb_go (tar5's RNG for unpack_go)
def DATA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}) -> {Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start) == Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])} : Tar.Rb}:
  +rs = Lk.rev_onto(xs, [])
  +P = Pk.lenn(pre2)
  +K = Pk.lenn(data)
  +R0 = Lk.rev_onto(BL.app(pre2, BL.app(data, post)), [])
  +eU = Equal.trans(List<&2, U32>, Lk.URp(rs, K, P, []), Lk.URp(R0, K, P, []), data, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.URp(Lk.rev_onto(l, []), K, P, []), xs, BL.app(pre2, BL.app(data, post)), hx2),
    Equal.trans(List<&2, U32>, Lk.URp(R0, K, P, []), Lk.URz(BL.app(data, post), K, []), data, Lk.URE(pre2, BL.app(data, post), K, []), Lk.URD(data, post, hbd)))
  Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(sz), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.rb_go(K, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])},
    Equal.cong(Nat, Tar.Rb, k => Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), U32.to_nat(sz), K, hsz),
    Equal.trans(Tar.Rb, Tar.rb_go(K, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []}, start), Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), RAp(rs, K, P, [])}, Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.rev_onto(data, [])},
      RBR(d, hd, h2, rs, hl, K, P, [], start, hst, hb),
      Equal.cong(List<&2, U32>, Tar.Rb, l => Tar.Rb{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l}, RAp(rs, K, P, []), Lk.rev_onto(data, []),
        Equal.trans(List<&2, U32>, RAp(rs, K, P, []), Lk.rev_onto(Lk.URp(rs, K, P, []), []), Lk.rev_onto(data, []), RAU(rs, K, P, []),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), Lk.URp(rs, K, P, []), data, eU)))))
