# The walk (pl_go and what it calls) is the renaming of a template walk:
# for each function F of the extract walk, F on a template renamed to P
# and F on it renamed to "in" are the two instances of one template (CA,
# CG). See bs1.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ./bs1.bend as B1

# a refill
def RFG(+f: Nat, +o: U64.U64, w: Tar.Want, +s: U32, -a: Array<U32>, -gs: Rr.Gs, +n: U32, +eof: Bool, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, pk: B1.GQP(Rr.gs_next(a, gs, Rr.drop_for(n, s)), A))
    -> B1.CA(Tar.refill(f, o, w, s, a, Tar.CGz{gs, n, eof, P}, x, v), Tar.refill(f, o, w, s, a, Tar.CGz{gs, n, eof, "in"}, x, v), P, e, A):
  match pk:
    case (q, r):
      match r:
        case (+eq, ok):
          (Tar.AcRd{Tar.w_shift(w, Rr.drop_for(n, s)), q, ""}, (Equal.cong(Rr.Gq, Tar.Act, y => Tar.AcRd{Tar.w_shift(w, Rr.drop_for(n, s)), y, P}, Rr.gs_next(a, gs, Rr.drop_for(n, s)), q, eq), (Equal.cong(Rr.Gq, Tar.Act, y => Tar.AcRd{Tar.w_shift(w, Rr.drop_for(n, s)), y, "in"}, Rr.gs_next(a, gs, Rr.drop_for(n, s)), q, eq), ok)))

def RFL(+f: Nat, +o: U64.U64, w: Tar.Want, +s: U32, a: Array<U32>, src: Tar.Src, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.refill(f, o, w, s, a, B1.rsrc(src, P), x, v), Tar.refill(f, o, w, s, a, B1.rsrc(src, "in"), x, v), P, e, A):
  match src:
    case Tar.CFile{+n, +b, +sz, p}:
      (Tar.refill(f, o, w, s, a, Tar.CFile{n, b, sz, ""}, x, v), ({==}, ({==}, Unit{})))
    case Tar.CIn{n, b, eof, p}:
      Empty.absurd(B1.CA(Tar.refill(f, o, w, s, a, Tar.CIn{n, b, eof, P}, x, v), Tar.refill(f, o, w, s, a, Tar.CIn{n, b, eof, "in"}, x, v), P, e, A), h)
    case Tar.CGz{gs, +n, +eof, p}:
      RFG(f, o, w, s, a, gs, n, eof, x, v, P, e, A, B1.GNX(a, gs, Rr.drop_for(n, s), A, h))

# data and skips
def DTG(done: Bool, none: Bool, eof: Bool, +name: String, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.dt_go(done, none, eof, name, left, take, t, pad, a, B1.rsrc(src, P), f, o, x, v), Tar.dt_go(done, none, eof, name, left, take, t, pad, a, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match done, none, eof:
    case True{}, k1, k2:
      (Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, ({==}, ({==}, h)))
    case False{}, False{}, k2:
      (Tar.AcGo{Tar.Go{Tar.QAppend{name, a, t, take}, Tar.SOArr{Tar.WData{name, U64.sub_u32(left, take), (t + take : U32), pad}, src, f, o, x, v}}}, ({==}, ({==}, h)))
    case False{}, True{}, True{}:
      (Tar.AcGo{Tar.die("tar: unexpected end of archive")}, ({==}, ({==}, Unit{})))
    case False{}, True{}, False{}:
      RFL(f, o, Tar.WData{name, left, t, pad}, t, a, src, x, v, P, e, A, h)

def SKG(done: Bool, none: Bool, eof: Bool, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.sk_go(done, none, eof, left, take, t, pad, a, B1.rsrc(src, P), f, o, x, v), Tar.sk_go(done, none, eof, left, take, t, pad, a, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match done, none, eof:
    case True{}, k1, k2:
      (Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, ({==}, ({==}, h)))
    case False{}, False{}, k2:
      (Tar.AcWin{Tar.WSkip{U64.sub_u32(left, take), (t + take : U32), pad}, a, src}, ({==}, ({==}, h)))
    case False{}, True{}, True{}:
      (Tar.AcGo{Tar.die("tar: unexpected end of archive")}, ({==}, ({==}, Unit{})))
    case False{}, True{}, False{}:
      RFL(f, o, Tar.WSkip{left, t, pad}, t, a, src, x, v, P, e, A, h)

# the archive's end
def ENDG(eof: Bool, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.end_go(eof, a, B1.rsrc(src, P), f, o, x, v), Tar.end_go(eof, a, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match eof:
    case True{}:
      (Tar.AcGo{Tar.finish()}, ({==}, ({==}, Unit{})))
    case False{}:
      match src:
        case Tar.CFile{n, b, sz, p}:
          (Tar.AcGo{Tar.finish()}, ({==}, ({==}, Unit{})))
        case Tar.CIn{n, b, ef, p}:
          (Tar.AcGo{Tar.finish()}, ({==}, ({==}, Unit{})))
        case Tar.CGz{s, +n, ef, p}:
          RFL(f, o, Tar.WEnd{}, n, a, Tar.CGz{s, n, ef, ""}, x, v, P, e, A, h)

# a member's header decided (wrap of walk_next)
def WPG(bad: Bool, v: Bool, a: Array<U32>, +c: String, +raw: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.AcGo{Tar.wrap(Tar.walk_put(bad, v, 0n, a, c, raw, size, off, n), B1.rsrc(src, P), f, o)}, Tar.AcGo{Tar.wrap(Tar.walk_put(bad, v, 0n, a, c, raw, size, off, n), B1.rsrc(src, "in"), f, o)}, P, e, A):
  match bad:
    case True{}:
      (Tar.AcGo{Tar.wrap(Tar.walk_put(True{}, v, 0n, a, c, raw, size, off, n), src, f, o)}, ({==}, ({==}, h)))
    case False{}:
      match v:
        case True{}:
          (Tar.AcGo{Tar.wrap(Tar.walk_put(False{}, True{}, 0n, a, c, raw, size, off, n), src, f, o)}, ({==}, ({==}, h)))
        case False{}:
          (Tar.AcGo{Tar.wrap(Tar.walk_put(False{}, False{}, 0n, a, c, raw, size, off, n), src, f, o)}, ({==}, ({==}, h)))

def WEG(x: Bool, reg: Bool, v: Bool, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.AcGo{Tar.wrap(Tar.walk_emit(x, reg, v, 0n, a, name, size, off, n), B1.rsrc(src, P), f, o)}, Tar.AcGo{Tar.wrap(Tar.walk_emit(x, reg, v, 0n, a, name, size, off, n), B1.rsrc(src, "in"), f, o)}, P, e, A):
  match x:
    case False{}:
      (Tar.AcGo{Tar.wrap(Tar.walk_emit(False{}, reg, v, 0n, a, name, size, off, n), src, f, o)}, ({==}, ({==}, h)))
    case True{}:
      match reg:
        case False{}:
          (Tar.AcGo{Tar.wrap(Tar.walk_emit(True{}, False{}, v, 0n, a, name, size, off, n), src, f, o)}, ({==}, ({==}, h)))
        case True{}:
          WPG(Tar.unsafe(Tar.clean(name, Ustar.head_is(name, 47))), v, a, Tar.clean(name, Ustar.head_is(name, 47)), name, size, off, n, src, f, o, P, e, A, h)

def WSG(bad: Bool, x: Bool, reg: Bool, v: Bool, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.AcGo{Tar.wrap(Tar.walk_sum(bad, x, reg, v, 0n, a, name, size, off, n), B1.rsrc(src, P), f, o)}, Tar.AcGo{Tar.wrap(Tar.walk_sum(bad, x, reg, v, 0n, a, name, size, off, n), B1.rsrc(src, "in"), f, o)}, P, e, A):
  match bad:
    case True{}:
      (Tar.AcGo{Tar.die("tar: header checksum error")}, ({==}, ({==}, Unit{})))
    case False{}:
      WEG(x, reg, v, a, name, size, off, n, src, f, o, P, e, A, h)

# a member's header: a pax or GNU header's read (a look at WMeta), a name
# past 65536 bytes (stop), or walk_next's decision
def HNV(long: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_name(long, a, name, size, kind, off, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_name(long, a, name, size, kind, off, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match long:
    case True{}:
      (Tar.AcGo{Tar.die("tar: a name longer than 65536 bytes")}, ({==}, ({==}, Unit{})))
    case False{}:
      WSG(U32.is_eq(kind, Ustar.bad_kind()), x, (U32.is_eq(kind, 48) || U32.is_eq(kind, 0)), v, a, name, size, off, n, src, f, o, P, e, A, h)

def HKV(meta: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_kind(meta, a, name, size, kind, off, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_kind(meta, a, name, size, kind, off, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match meta:
    case True{}:
      (Tar.hd_kind(True{}, a, name, size, kind, off, n, src, f, o, x, v), ({==}, ({==}, h)))
    case False{}:
      HNV(U32.is_lt(65536, Ustar.slen(name, 0)), a, name, size, kind, off, n, src, f, o, x, v, P, e, A, h)

# A pax or GNU header's read (WMeta)
def MSCV(r: Tar.Ms & U32, src: Tar.Src, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mx_scanned(r, B1.rsrc(src, P)), Tar.mx_scanned(r, B1.rsrc(src, "in")), P, e, A):
  match r:
    case (st, +t):
      match st:
        case Tar.Ms{m, a, go}:
          (Tar.mx_scanned((Tar.Ms{m, a, go}, t), src), ({==}, ({==}, h)))

def MMBV(+m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_member(m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_member(m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err}:
      match hd:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          WSG(U32.is_eq(kind, Ustar.bad_kind()), x, (U32.is_eq(kind, 48) || U32.is_eq(kind, 0)), v, a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), off, n, src, f, o, P, e, A, h)

def MKXV(sk: Bool, lh: Bool, +m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_kind(True{}, sk, lh, m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_kind(True{}, sk, lh, m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err}:
      match hd:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          (Tar.mt_kind(True{}, sk, lh, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, ({==}, h)))

def MKSV(lh: Bool, +m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_kind(False{}, True{}, lh, m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_kind(False{}, True{}, lh, m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err}:
      match hd:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          (Tar.mt_kind(False{}, True{}, lh, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, ({==}, h)))

def MKLV(+m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_kind(False{}, False{}, True{}, m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_kind(False{}, False{}, True{}, m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err}:
      match hd:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          (Tar.mt_kind(False{}, False{}, True{}, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, ({==}, h)))

def MKDV(xh: Bool, sk: Bool, lh: Bool, +m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_kind(xh, sk, lh, m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_kind(xh, sk, lh, m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match xh:
    case True{}:
      MKXV(sk, lh, m, hd, n, src, f, o, x, v, P, e, A, h)
    case False{}:
      match sk:
        case True{}:
          MKSV(lh, m, hd, n, src, f, o, x, v, P, e, A, h)
        case False{}:
          match lh:
            case True{}:
              MKLV(m, hd, n, src, f, o, x, v, P, e, A, h)
            case False{}:
              MMBV(m, hd, n, src, f, o, x, v, P, e, A, h)

def MHRV(+m: Tar.Mx, hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_hdr(m, hd, n, B1.rsrc(src, P), f, o, x, v), Tar.mt_hdr(m, hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match hd:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (Tar.mt_hdr(m, Ustar.Hdr{a, name, size, kind, off, True{}}, n, src, f, o, x, v), ({==}, ({==}, h)))
        case False{}:
          MKDV(U32.is_eq(kind, 120), U32.is_eq(kind, 103) || U32.is_eq(kind, 75), U32.is_eq(kind, 76), m, Ustar.Hdr{a, name, size, kind, off, False{}}, n, src, f, o, x, v, P, e, A, h)

def MHDV(far: Bool, eof: Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_head(far, eof, fits, m, a, B1.rsrc(src, P), t, n, f, o, x, v), Tar.mt_head(far, eof, fits, m, a, B1.rsrc(src, "in"), t, n, f, o, x, v), P, e, A):
  match far:
    case True{}:
      MHRV(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, P, e, A, h)
    case False{}:
      match eof:
        case True{}:
          match fits:
            case True{}:
              MHRV(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, P, e, A, h)
            case False{}:
              (Tar.AcGo{Tar.die("tar: unexpected end of archive")}, ({==}, ({==}, Unit{})))
        case False{}:
          RFL(f, o, Tar.WMeta{m, t}, t, a, src, x, v, P, e, A, h)

def MTKV(md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_take(md, m, a, B1.rsrc(src, P), t, room), Tar.mt_take(md, m, a, B1.rsrc(src, "in"), t, room), P, e, A):
  match md:
    case Tar.MHead{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)
    case Tar.MSkip{}:
      (Tar.mt_take(Tar.MSkip{}, m, a, src, t, room), ({==}, ({==}, h)))
    case Tar.MLen{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)
    case Tar.MKey{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)
    case Tar.MPath{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)
    case Tar.MSize{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)
    case Tar.MVal{}:
      (Tar.mt_take(Tar.MVal{}, m, a, src, t, room), ({==}, ({==}, h)))
    case Tar.MName{}:
      MSCV(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, P, e, A, h)

def MDT0V(none: Bool, eof: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_data(True{}, none, eof, m, a, B1.rsrc(src, P), t, room, f, o, x, v), Tar.mt_data(True{}, none, eof, m, a, B1.rsrc(src, "in"), t, room, f, o, x, v), P, e, A):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +size, +hs, +err}:
      (Tar.mt_data(True{}, none, eof, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err}, a, src, t, room, f, o, x, v), ({==}, ({==}, h)))

def MDTV(done: Bool, none: Bool, eof: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_data(done, none, eof, m, a, B1.rsrc(src, P), t, room, f, o, x, v), Tar.mt_data(done, none, eof, m, a, B1.rsrc(src, "in"), t, room, f, o, x, v), P, e, A):
  match done:
    case True{}:
      MDT0V(none, eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
    case False{}:
      match none:
        case False{}:
          MTKV(Tar.mx_md_of(m), m, a, src, t, room, P, e, A, h)
        case True{}:
          match eof:
            case True{}:
              (Tar.AcGo{Tar.die("tar: unexpected end of archive")}, ({==}, ({==}, Unit{})))
            case False{}:
              RFL(f, o, Tar.WMeta{m, t}, t, a, src, x, v, P, e, A, h)

def MERV(e1: Bool, e2: Bool, md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +room: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_err(e1, e2, md, m, a, B1.rsrc(src, P), t, n, room, eof, f, o, x, v), Tar.mt_err(e1, e2, md, m, a, B1.rsrc(src, "in"), t, n, room, eof, f, o, x, v), P, e, A):
  match e1:
    case True{}:
      (Tar.AcGo{Tar.die("tar: a name longer than 65536 bytes")}, ({==}, ({==}, Unit{})))
    case False{}:
      match e2:
        case True{}:
          (Tar.AcGo{Tar.die("tar: bad pax size record")}, ({==}, ({==}, Unit{})))
        case False{}:
          match md:
            case Tar.MHead{}:
              MHDV(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), eof, U32.is_lt(t, n) && U32.is_le(512, room), m, a, src, t, n, f, o, x, v, P, e, A, h)
            case Tar.MSkip{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MLen{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MKey{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MPath{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MSize{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MVal{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)
            case Tar.MName{}:
              MDTV(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, P, e, A, h)

def MGV(+m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.mt_go(m, a, B1.rsrc(src, P), t, n, eof, f, o, x, v), Tar.mt_go(m, a, B1.rsrc(src, "in"), t, n, eof, f, o, x, v), P, e, A):
  MERV(U32.is_eq(Tar.mx_err(m), 1), U32.is_eq(Tar.mx_err(m), 2), Tar.mx_md_of(m), m, a, src, t, n, Tar.room_at(t, n), eof, f, o, x, v, P, e, A, h)

# a header in the window
def HLV(hd: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_live(hd, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_live(hd, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match hd:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (Tar.AcWin{Tar.WEnd{}, a, src}, ({==}, ({==}, h)))
        case False{}:
          HKV(Tar.meta_kind(kind), a, name, size, kind, off, n, src, f, o, x, v, P, e, A, h)

def HIN(fits: Bool, far: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_in(fits, far, a, name, size, kind, off, end, t, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_in(fits, far, a, name, size, kind, off, end, t, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match fits, far:
    case True{}, k:
      HLV(Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v, P, e, A, h)
    case False{}, True{}:
      RFL(f, o, Tar.WHead{t}, t, a, src, x, v, P, e, A, h)
    case False{}, False{}:
      (Tar.AcGo{Tar.die("tar: a header larger than the window")}, ({==}, ({==}, Unit{})))

def HFT(hd: Ustar.Hdr, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_fit(hd, t, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_fit(hd, t, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match hd:
    case Ustar.Hdr{a, +name, +size, +kind, +off, +end}:
      HIN((end || (U32.is_lt(off, 4294966784) && U32.is_le((off + 512 : U32), n))), U32.is_le(32768, t), a, name, size, kind, off, end, t, n, src, f, o, x, v, P, e, A, h)

def HDG(eof: Bool, room: Bool, a: Array<U32>, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.hd_go(eof, room, a, t, n, B1.rsrc(src, P), f, o, x, v), Tar.hd_go(eof, room, a, t, n, B1.rsrc(src, "in"), f, o, x, v), P, e, A):
  match eof, room:
    case True{}, k:
      HLV(Ustar.header_at_x(a, t, n), n, src, f, o, x, v, P, e, A, h)
    case False{}, True{}:
      HFT(Ustar.header_at_x(a, t, n), t, n, src, f, o, x, v, P, e, A, h)
    case False{}, False{}:
      RFL(f, o, Tar.WHead{t}, t, a, src, x, v, P, e, A, h)

# a look at the window
def WWT(w: Tar.Want, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.win_want(w, a, B1.rsrc(src, P), n, eof, f, o, x, v), Tar.win_want(w, a, B1.rsrc(src, "in"), n, eof, f, o, x, v), P, e, A):
  match w:
    case Tar.WHead{+t}:
      HDG(eof, (U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))), a, t, n, src, f, o, x, v, P, e, A, h)
    case Tar.WData{+name, +left, +t, +pad}:
      DTG(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, name, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, f, o, x, v, P, e, A, h)
    case Tar.WSkip{+left, +t, +pad}:
      SKG(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, f, o, x, v, P, e, A, h)
    case Tar.WEnd{}:
      ENDG(eof, a, src, f, o, x, v, P, e, A, h)
    case Tar.WMeta{+m, +t}:
      MGV(m, a, src, t, n, eof, f, o, x, v, P, e, A, h)

def WIN(w: Tar.Want, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CA(Tar.win_go(Tar.src_win(B1.rsrc(src, P)), w, a, f, o, x, v), Tar.win_go(Tar.src_win(B1.rsrc(src, "in")), w, a, f, o, x, v), P, e, A):
  match src:
    case Tar.CFile{+n, +b, +sz, p}:
      WWT(w, a, Tar.CFile{n, b, sz, ""}, n, U64.le(U64.sub(sz, b), U64.from_u32(n)), f, o, x, v, P, e, A, h)
    case Tar.CIn{n, b, eof, p}:
      Empty.absurd(B1.CA(Tar.win_go(Tar.src_win(Tar.CIn{n, b, eof, P}), w, a, f, o, x, v), Tar.win_go(Tar.src_win(Tar.CIn{n, b, eof, "in"}), w, a, f, o, x, v), P, e, A), h)
    case Tar.CGz{s, +n, +eof, p}:
      WWT(w, a, Tar.CGz{s, n, eof, ""}, n, eof, f, o, x, v, P, e, A, h)

# a gzip fill: the stdin form, or the file form
def GZF(e: Bool, -w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -s: Rr.Gs, +P: String, +f: Nat, +o: U64.U64, +x: Bool, +v: Bool)
    -> {Tar.gz_fill(e, w, a, off, start, k, s, P, f, o, x, v) == B1.ract(Tar.AcGo{Tar.Go{Tar.QFillIn{"", off, a, start, k}, Tar.SOFeedIn{w, s, off, start, k, "", f, o, x, v}}}, P, e) : Tar.Act}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

# a step of the gzip source
def RDS(+f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +x: Bool, +v: Bool, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, h: B1.gqok(q, A))
    -> B1.CA(Tar.rd_step(f, o, w, q, P, x, v), Tar.rd_step(f, o, w, q, "in", x, v), P, e, A):
  match q:
    case Rr.GWin{a, +n, +eof, s}:
      (Tar.AcWin{w, a, Tar.CGz{s, n, eof, ""}}, ({==}, ({==}, h)))
    case Rr.GFill{a, +off, +start, +k, s}:
      +e1 = Equal.trans(Tar.Act, Tar.gz_fill(String.eq(P, "/dev/stdin"), w, a, off, start, k, s, P, f, o, x, v), Tar.gz_fill(e, w, a, off, start, k, s, P, f, o, x, v), B1.ract(Tar.AcGo{Tar.Go{Tar.QFillIn{"", off, a, start, k}, Tar.SOFeedIn{w, s, off, start, k, "", f, o, x, v}}}, P, e),
        Equal.cong(Bool, Tar.Act, c => Tar.gz_fill(c, w, a, off, start, k, s, P, f, o, x, v), String.eq(P, "/dev/stdin"), e, he), GZF(e, w, a, off, start, k, s, P, f, o, x, v))
      (Tar.AcGo{Tar.Go{Tar.QFillIn{"", off, a, start, k}, Tar.SOFeedIn{w, s, off, start, k, "", f, o, x, v}}}, (e1, ({==}, B1.FILLK(A, off, k, s, h))))
    case Rr.GYield{s}:
      (Tar.AcGo{Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, "", f, o, x, v}}}, ({==}, ({==}, h)))
    case Rr.GBad{st}:
      (Tar.AcGo{Tar.die(Tar.gz_msg(st))}, ({==}, ({==}, Unit{})))

# the outer fuel spent: parked
def PKW(z: Bool, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CG(Tar.park_win(z, o, w, a, B1.rsrc(src, P), x, v), Tar.park_win(z, o, w, a, B1.rsrc(src, "in"), x, v), P, e, A):
  match z:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, ({==}, Unit{})))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SOWin{w, a, src, U64.sub_u32(o, 1), x, v}}, ({==}, ({==}, h)))

def PKR(z: Bool, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, h: B1.gqok(q, A))
    -> B1.CG(Tar.park_rd(z, o, w, q, P, x, v), Tar.park_rd(z, o, w, q, "in", x, v), P, e, A):
  match z:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, ({==}, Unit{})))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SORd{w, q, "", U64.sub_u32(o, 1), x, v}}, ({==}, ({==}, h)))

# the walk on from the next act (ih: the walk from a template act)
def PLN(+p: Nat, +o: U64.U64, -X1: Tar.Act, -X2: Tar.Act, -Z: Tar.Act, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, +e1: {X1 == B1.ract(Z, P, e) : Tar.Act}, +e2: {X2 == B1.ract(Z, "in", False{}) : Tar.Act},
    ih: B1.CG(Tar.pl_go(p, o, B1.ract(Z, P, e), x, v), Tar.pl_go(p, o, B1.ract(Z, "in", False{}), x, v), P, e, A))
    -> B1.CG(Tar.pl_go(p, o, X1, x, v), Tar.pl_go(p, o, X2, x, v), P, e, A):
  match ih:
    case (G, r):
      match r:
        case (g1, r2):
          match r2:
            case (g2, ok):
              (G, (Equal.trans(Tar.Go, Tar.pl_go(p, o, X1, x, v), Tar.pl_go(p, o, B1.ract(Z, P, e), x, v), B1.rg(G, P, e), Equal.cong(Tar.Act, Tar.Go, y => Tar.pl_go(p, o, y, x, v), X1, B1.ract(Z, P, e), e1), g1),
                (Equal.trans(Tar.Go, Tar.pl_go(p, o, X2, x, v), Tar.pl_go(p, o, B1.ract(Z, "in", False{}), x, v), B1.rg(G, "in", False{}), Equal.cong(Tar.Act, Tar.Go, y => Tar.pl_go(p, o, y, x, v), X2, B1.ract(Z, "in", False{}), e2), g2), ok)))

def PLK(+p: Nat, +o: U64.U64, -X1: Tar.Act, -X2: Tar.Act, +x: Bool, +v: Bool, +P: String, +e: Bool, +A: List<&2, U32>, pk: B1.CA(X1, X2, P, e, A),
    k: @act: Tar.Act -> @hk: B1.actok(act, A) -> B1.CG(Tar.pl_go(p, o, B1.ract(act, P, e), x, v), Tar.pl_go(p, o, B1.ract(act, "in", False{}), x, v), P, e, A))
    -> B1.CG(Tar.pl_go(p, o, X1, x, v), Tar.pl_go(p, o, X2, x, v), P, e, A):
  match pk:
    case (Z, r):
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, ok):
              PLN(p, o, X1, X2, Z, x, v, P, e, A, e1, e2, k(Z, ok))

# the walk until its next request
def PLG(f: Nat, +o: U64.U64, act: Tar.Act, +x: Bool, +v: Bool, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, h: B1.actok(act, A))
    -> B1.CG(Tar.pl_go(f, o, B1.ract(act, P, e), x, v), Tar.pl_go(f, o, B1.ract(act, "in", False{}), x, v), P, e, A):
  match f:
    case 0n:
      match act:
        case Tar.AcGo{g}:
          (g, ({==}, ({==}, h)))
        case Tar.AcWin{w, a, src}:
          PKW(U64.is_zero(o), o, w, a, src, x, v, P, e, A, h)
        case Tar.AcRd{w, q, p}:
          PKR(U64.is_zero(o), o, w, q, x, v, P, e, A, h)
    case 1n+(+p):
      match act:
        case Tar.AcGo{g}:
          (g, ({==}, ({==}, h)))
        case Tar.AcWin{w, a, src}:
          PLK(p, o, Tar.win_go(Tar.src_win(B1.rsrc(src, P)), w, a, p, o, x, v), Tar.win_go(Tar.src_win(B1.rsrc(src, "in")), w, a, p, o, x, v), x, v, P, e, A, WIN(w, a, src, p, o, x, v, P, e, A, h), y => hy => PLG(p, o, y, x, v, P, e, he, A, hy))
        case Tar.AcRd{w, q, pp}:
          PLK(p, o, Tar.rd_step(p, o, w, q, P, x, v), Tar.rd_step(p, o, w, q, "in", x, v), x, v, P, e, A, RDS(p, o, w, q, x, v, P, e, he, A, h), y => hy => PLG(p, o, y, x, v, P, e, he, A, hy))

# a member's message answered
def SOG(inner: Tar.St, src: Tar.Src, +f: Nat, +o: U64.U64, +P: String, +e: Bool, +he: {String.eq(P, "/dev/stdin") == e : Bool}, +A: List<&2, U32>, h: B1.srcok(src, A))
    -> B1.CG(Tar.so_in(inner, B1.rsrc(src, P), f, o), Tar.so_in(inner, B1.rsrc(src, "in"), f, o), P, e, A):
  match inner:
    case Tar.SWalk{p, a, +off, +size, n, +x, +v}:
      PLG(f, o, Tar.AcWin{Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src}, x, v, P, e, he, A, h)
    case Tar.SXSay{p, a, +name, +off, +size, +n, +x, +v}:
      (Tar.cut(Tar.QPut{name, a, (off + 512 : U32), 0}, off, size, n, src, f, o, x, v), ({==}, ({==}, h)))
    case Tar.SArgs{}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SEnv{}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SThreads{y0, y1, y2, y3, y4}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SMan{y0, y1, y2, y3}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SManSay{y0, y1, y2}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SCreated{y0, y1}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SHead{y0, y1}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SFillW{y0, y1, y2, y3, y4, y5, y6, y7, y8}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SPlainW{y0, y1, y2}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SParts{y0, y1, y2}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SXIn{y0, y1, y2}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SXPut{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SLSize{y0}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SLFirst{y0, y1, y2}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SLNext{y0, y1, y2, y3}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SLHdr{y0, y1, y2, y3, y4}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SXSize{y0, y1, y2, y3}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SXFirst{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOIn{y0, y1, y2, y3}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOArr{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOIn2{y0, y1, y2, y3, y4, y5, y6, y7, y8}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOFeed{y0, y1, y2, y3, y4, y5, y6, y7, y8}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOFeedIn{y0, y1, y2, y3, y4, y5, y6, y7, y8, y9}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOYield{y0, y1, y2, y3, y4, y5, y6}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SOWin{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SORd{y0, y1, y2, y3, y4, y5}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SEnd{}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
    case Tar.SDie{}:
      (Tar.die("tar: internal: a walk state expected"), ({==}, ({==}, Unit{})))
