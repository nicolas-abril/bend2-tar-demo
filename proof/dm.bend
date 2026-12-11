# tar x's drops are the gzip drive's with no requests (ss = []): the drive
# asks to drop 4294967295 (Dr.ask([])), and drop_for(n, s) is the same for
# every s at least its cap h (n - 32768, or 0): DM. NLT: nothing is above
# 4294967295.
import Base
import ../../bend2-libs/gzip-frame/reader.bend as Rr

def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def FIN(r: Cmp, bb: Bool, +h: {Cmp.is_lt(r) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(True{}, bb, r)) == False{} : Bool}:
  match r:
    case LT{}:
      h
    case EQ{}:
      match bb:
        case True{}:
          {==}
        case False{}:
          {==}
    case GT{}:
      {==}

def NLW(n: Nat, +w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, ones(n), w)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+bb, +bt}:
          FIN(Word.cmp(p, ones(p), bt), bb, NLW(p, bt))

# 4294967295 is below nothing
def NLT(+x: U32) -> {U32.is_lt(4294967295, x) == False{} : Bool}:
  match x:
    case U32{+w}:
      NLW(32n, w)

# a drop asked at or above the cap is the cap's
def DM(+n: U32, +s: U32, +h: {U32.is_lt(s, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)) == False{} : Bool}) -> {Rr.drop_for(n, s) == Rr.drop_for(n, 4294967295) : U32}:
  %Equal.sym(Bool, U32.is_lt(s, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)), False{}, h) : {(Rr.pick(_, s, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)) .&. 4294967292 : U32) == Rr.drop_for(n, 4294967295) : U32}
  %Equal.sym(Bool, U32.is_lt(4294967295, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)), False{}, NLT(Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0))) : {(Rr.pick(False{}, s, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)) .&. 4294967292 : U32) == (Rr.pick(_, 4294967295, Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)) .&. 4294967292 : U32) : U32}
  {==}
