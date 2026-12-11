#!/bin/bash
# gzip member headers, checked as zlib and gzip(1) check them: CM must be
# 8 (deflate), FLG's reserved bits 5 - 7 must be clear, and with FHCRC set
# the two bytes after the header must be the low 16 bits of the CRC-32 of
# the header's bytes before them. Crafted files (python's zlib for the
# deflate data, the headers by hand): FHCRC right and wrong with every
# FEXTRA / FNAME / FCOMMENT combination, CM 7, each reserved bit, a 2 MiB
# FNAME (the header longer than the reader's 1 MiB input window, so read
# by the streaming header scanner), each in a one-member file and as the
# second member of two. Each file is read with -tzf, -xzf and from the
# standard input (-xf -), and the verdict (exit 0 or not) is compared with
# zlib's (python's zlib.decompressobj(wbits=31), member by member, the
# reference); gzip -t's verdict is printed beside it. A good file's
# listing is compared with python's tarfile's.
# Usage: tests/gzhead.sh TAR_BINARY
set -u
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
W=$(mktemp -d)
G=$(mktemp -d)
cd $W
fail=0
bad() { echo "FAIL: $*"; fail=1; }

cat > $G/gen.py <<'EOF'
import io, os, sys, tarfile, zlib, struct
out = sys.argv[1]
os.makedirs(out, exist_ok=True)

def tar_bytes(tag):
    b = io.BytesIO()
    t = tarfile.open(fileobj=b, mode='w', format=tarfile.USTAR_FORMAT)
    for i, data in enumerate([b'one ' + tag.encode() + b'\n', bytes(range(256)) * 40, b'three\n' * 1000]):
        ti = tarfile.TarInfo('%s_%d.txt' % (tag, i)); ti.size = len(data); ti.mtime = 0
        t.addfile(ti, io.BytesIO(data))
    t.close()
    return b.getvalue()

def deflate(data):
    c = zlib.compressobj(6, zlib.DEFLATED, -15)
    return c.compress(data) + c.flush()

# a member: FLG from the fields given, plus extra (reserved) bits; cm;
# hcrc None (no FHCRC), 'good' or 'bad'
def member(data, cm=8, extra=None, name=None, comment=None, hcrc=None, rsv=0):
    flg = rsv
    if hcrc: flg |= 2
    if extra is not None: flg |= 4
    if name is not None: flg |= 8
    if comment is not None: flg |= 16
    h = bytes([31, 139, cm, flg]) + b'\0\0\0\0' + bytes([0, 3])
    if extra is not None: h += struct.pack('<H', len(extra)) + extra
    if name is not None: h += name + b'\0'
    if comment is not None: h += comment + b'\0'
    if hcrc:
        c = zlib.crc32(h) & 0xffff
        if hcrc == 'bad': c ^= 0x0101
        h += struct.pack('<H', c)
    return h + deflate(data) + struct.pack('<II', zlib.crc32(data), len(data) & 0xffffffff)

def zlib_ok(z):
    try:
        while z:
            d = zlib.decompressobj(31)
            d.decompress(z)
            if not d.eof: return False
            z = d.unused_data
        return True
    except zlib.error:
        return False

cases = []
def case(nm, **kw):
    cases.append((nm, kw))
for x in (0, 1):
    for n in (0, 1):
        for c in (0, 1):
            f = dict(extra=b'AB\x04\x00data' if x else None, name=b'file.tar' if n else None, comment=b'a comment' if c else None)
            tag = 'x%dn%dc%d' % (x, n, c)
            case('hcrc_good_' + tag, hcrc='good', **f)
            case('hcrc_bad_' + tag, hcrc='bad', **f)
            case('plain_' + tag, **f)
case('cm7', cm=7)
case('cm7_hcrc', cm=7, hcrc='good')
for bit in (5, 6, 7):
    case('rsv%d' % bit, rsv=1 << bit)
    case('rsv%d_name' % bit, rsv=1 << bit, name=b'x.tar')
big = b'n' * (2 << 20)
case('bigname_plain', name=big)
case('bigname_hcrc_good', name=big, hcrc='good')
case('bigname_hcrc_bad', name=big, hcrc='bad')
case('bigname_comment_hcrc_bad', name=big, comment=b'c' * 1000, hcrc='bad', extra=b'xy\x00\x00')
case('bigname_rsv6', name=big, rsv=64)

t1, t2 = tar_bytes('a'), tar_bytes('b')
whole = t1[:-1024] + t2          # one archive: a's members, then b's
with open(os.path.join(out, 'cases.txt'), 'w') as cf:
    for nm, kw in cases:
        # one member
        z = member(whole, **kw)
        open(os.path.join(out, nm + '.1.tgz'), 'wb').write(z)
        cf.write('%s.1 %d\n' % (nm, zlib_ok(z)))
        # the damage (or the fields) in the second member of two
        z = member(whole[:4096]) + member(whole[4096:], **kw)
        open(os.path.join(out, nm + '.2.tgz'), 'wb').write(z)
        cf.write('%s.2 %d\n' % (nm, zlib_ok(z)))
t = tarfile.open(fileobj=io.BytesIO(whole))
open(os.path.join(out, 'list.txt'), 'w').write(''.join(n + '\n' for n in t.getnames()))
EOF

python3 -I $G/gen.py $W/c || { echo "FAIL: generator"; exit 1; }
n=0; agree=0
while read nm ok; do
  f=c/$nm.tgz
  gz=ok; gzip -t < $f 2> /dev/null || gz=bad
  ref=bad; [ $ok = 1 ] && ref=ok
  for mode in tzf xzf stdin; do
    rm -rf xo; mkdir xo
    case $mode in
      tzf) $T -tzf $f > ours.list 2> ours.err; e=$? ;;
      xzf) (cd xo && $T -xzf ../$f) > /dev/null 2> ours.err; e=$? ;;
      stdin) (cd xo && $T -xf - < ../$f) > /dev/null 2> ours.err; e=$? ;;
    esac
    ours=ok; [ $e = 0 ] || ours=bad
    n=$((n + 1))
    if [ $ours = $ref ]; then agree=$((agree + 1)); else bad "$nm $mode: ours $ours (exit $e: $(head -c 200 ours.err)), zlib $ref, gzip -t $gz"; fi
    if [ $ref = ok ] && [ $mode = tzf ] && [ $e = 0 ]; then cmp -s ours.list c/list.txt || bad "$nm -tzf listing differs"; fi
    [ $mode = tzf ] && { ot=$ours; msg=$(head -1 ours.err); }
  done
  echo "$nm: zlib $ref, gzip -t $gz, ours $ot${msg:+ ($msg)}"
done < c/cases.txt
echo "$agree of $n runs agree with zlib"
rm -rf $W $G
[ $fail = 0 ] && echo "ALL OK" || { echo "SOME FAILED"; exit 1; }
