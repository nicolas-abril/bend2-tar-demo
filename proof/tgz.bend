# The model's tgz round trip (it was gralha-deflate's PROOF.bend TG/TGZ and
# tar5's TGZu/TGZ): a gzip stream of batches whose bytes are an archive
# reads back as the archive's members. TGZu/TGZ derive it from an instance
# of the gzip law, TG/TGZs instantiate it with gralha-gzip-frame's law
# gzip (its LAWS.bend, proven by its PROOF.bend).
import Base
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/proof/tar5.bend as T5
import ../../bend2-libs/byte-words/lists.bend as BL

# the tgz law from the gzip law's instance hg
def TGZu(+level: U32, +crc: U32, +c: List<&2, T5.Md>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(T5.mup(c)) : List<&2, U32>}, +mok: {T.members_ok(T5.mup(c)) == True{} : Bool}, +big: {BL.large(T.archive(T5.mup(c))) == True{} : Bool}, +hg: {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(T5.mup(c)))))) == T5.mup(c) : List<&1, T.Member>}:
  +XA = T.archive(T5.mup(c))
  +e1 = Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA))), GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), XA,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(l))), XA, R.all_bytes(bs), Equal.sym(List<&2, U32>, R.all_bytes(bs), XA, same)),
    Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), BL.bytes(R.all_bytes(bs)), XA, hg,
      Equal.trans(List<&2, U32>, BL.bytes(R.all_bytes(bs)), BL.bytes(XA), XA, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.bytes(l), R.all_bytes(bs), XA, same), T5.ARB(c, mok))))
  Equal.trans(List<&1, T.Member>, T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA)))), T.unarchive(XA), T5.mup(c),
    Equal.cong(List<&2, U32>, List<&1, T.Member>, l => T.unarchive(l), GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA))), XA, e1),
    T5.TARu(c, mok, big))

def TGZ(+level: U32, +crc: U32, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.Member>}>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {BL.large(T.archive(ms)) == True{} : Bool}, +hg: {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  match r:
    case (+c, +ec):
      +same2 = Equal.trans(List<&2, U32>, R.all_bytes(bs), T.archive(ms), T.archive(T5.mup(c)), same, Equal.cong(List<&1, T.Member>, List<&2, U32>, l => T.archive(l), ms, T5.mup(c), Equal.sym(List<&1, T.Member>, T5.mup(c), ms, ec)))
      +mok2 = Equal.trans(Bool, T.members_ok(T5.mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.members_ok(l), T5.mup(c), ms, ec), mok)
      +big2 = Equal.trans(Bool, BL.large(T.archive(T5.mup(c))), BL.large(T.archive(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => BL.large(T.archive(l)), T5.mup(c), ms, ec), big)
      Equal.trans(List<&1, T.Member>, T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(ms))))), T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(T5.mup(c)))))), ms,
        Equal.sym(List<&1, T.Member>, T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(T5.mup(c)))))), T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(ms))))), Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(l))))), T5.mup(c), ms, ec)),
        Equal.trans(List<&1, T.Member>, T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(T5.mup(c)))))), T5.mup(c), ms, TGZu(level, crc, c, bs, same2, mok2, big2, hg), ec))

# the tgz lemma from the gzip law for bs
def TG(+level: U32, +crc: U32, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.Member>}>, bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {BL.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  +bigb = Equal.trans(Bool, BL.large(R.all_bytes(bs)), BL.large(T.archive(ms)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), R.all_bytes(bs), T.archive(ms), same), big)
  TGZ(level, crc, ms, r, bs, same, mok, big, GzL.gzip(level, crc, bs, ok, bigb))

def TGZs(+level: U32, +crc: U32, ms: List<&1, T.Member>, bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {BL.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  TG(level, crc, ms, T5.MDUP(ms), bs, same, ok, mok, big)
