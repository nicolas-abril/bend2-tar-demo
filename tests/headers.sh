#!/bin/bash
# Reader regressions: pax headers of any size (3 MB of records; pax
# headers at and across the 1 MiB window's boundaries), GNU long names
# ('L', 'K'; python's tarfile and gtar --format=gnu), size fields in
# base-256 and with leading spaces, a pax path past 65536 bytes (an error).
# Every archive is listed (-tf) and extracted (-xf, also gzip'd -xzf and
# from the standard input) and compared with bsdtar (gtar for the 3 MB
# pax header, which bsdtar refuses). Needs bsdtar, gtar,
# gzip and python3.
# Usage: tests/headers.sh TAR_BINARY
set -u
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
W=$(mktemp -d)
G=$(mktemp -d)
cd $W
fail=0
bad() { echo "FAIL: $*"; fail=1; }

# gen.py ARCHIVE CASE...: the archives, written by python's tarfile
cat > $G/gen.py <<'EOF'
import io, os, sys, tarfile, random
def add(t, name, data, pax=None, ftype=None, linkname=None):
    i = tarfile.TarInfo(name)
    i.size = len(data); i.mtime = 0
    if pax: i.pax_headers = pax
    if ftype: i.type = ftype; i.size = 0; data = b''
    if linkname: i.linkname = linkname
    t.addfile(i, io.BytesIO(data))
out, case = sys.argv[1], sys.argv[2]
r = random.Random(case)
fmt = tarfile.GNU_FORMAT if case.startswith('gnu') else tarfile.PAX_FORMAT
t = tarfile.open(out, 'w', format=fmt)
if case == 'pax3m':
    add(t, 'a.txt', b'first\n', pax={'comment': 'c' * 3000000})
    add(t, 'b.txt', b'second\n')
elif case == 'pax60k':
    add(t, 'big.bin', r.randbytes(1048576 - 3000))
    add(t, 'c.txt', b'third\n', pax={'comment': 'c' * 60000})
    add(t, 'd.txt', b'fourth\n')
elif case.startswith('sweep'):
    _, s, c = case.split('_')
    add(t, 'pre.bin', r.randbytes(int(s)))
    add(t, 'p' + 'q' * 200, b'named by pax\n', pax={'comment': 'k' * int(c)})
    add(t, 'g.txt', b'after\n', pax={'comment': 'z' * int(c), 'path': 'renamed_' + 'r' * 150})
    add(t, 'tail.txt', b'tail\n')
elif case == 'paxbig':
    add(t, 'x.txt', b'x\n', pax={'path': 'n' * 70000})
    add(t, 'y.txt', b'y\n')
elif case == 'paxsize':
    add(t, 's.txt', b'0123456789', pax={'size': '10', 'comment': 'q' * 200000})
    add(t, 'u.txt', b'u\n')
elif case == 'gnu150':
    add(t, 'L' + 'l' * 149, b'long name\n')
    add(t, 'short.txt', b'short\n')
    add(t, 'link', b'', ftype=tarfile.SYMTYPE, linkname='K' * 300)
    add(t, 'M' + 'm' * 200, r.randbytes(5000))
    add(t, 'end.txt', b'end\n')
elif case == 'gnubig':
    add(t, 'B' + 'b' * 199, b'x\n')
    add(t, 'after.txt', b'after\n')
t.close()
EOF

# check NAME ARCHIVE: -tf, -xf, -xzf, stdin -xf against bsdtar
check() {
  local nm=$1 ar=$2 f0=$fail
  fail=0
  local R=${REF:-bsdtar}
  $R -tf $ar > bsd.list 2>/dev/null
  $T -tf $ar > ours.list 2> ours.err; e=$?
  [ $e = 0 ] || bad "$nm -tf exit $e: $(cat ours.err)"
  cmp -s bsd.list ours.list || bad "$nm -tf list differs: $(diff bsd.list ours.list | head -5)"
  rm -rf xb; mkdir xb; (cd xb && $R -xf ../$ar 2>/dev/null; find . -type l -delete)
  gzip -n -c $ar > ar.tgz
  for mode in xf xzf stdin; do
    rm -rf xo; mkdir xo
    case $mode in
      xf) (cd xo && $T -xf ../$ar) 2> ours.err; e=$? ;;
      xzf) (cd xo && $T -xzf ../ar.tgz) 2> ours.err; e=$? ;;
      stdin) (cd xo && $T -xf - < ../$ar) 2> ours.err; e=$? ;;
    esac
    [ $e = 0 ] || bad "$nm $mode exit $e: $(cat ours.err)"
    diff -r xb xo > /dev/null || bad "$nm $mode: files differ from bsdtar's"
  done
  [ $fail = 0 ] && echo "ok $nm ($(wc -l < bsd.list | tr -d ' ') members)"
  [ $f0 = 0 ] || fail=1
}

# expect_fail NAME ARCHIVE MESSAGE: -xf and -tf exit 1 with MESSAGE
expect_fail() {
  local nm=$1 ar=$2 msg=$3
  for c in -xf -tf; do
    rm -rf xo; mkdir xo
    (cd xo && $T $c ../$ar) > /dev/null 2> ours.err; e=$?
    [ $e = 1 ] && grep -q "$msg" ours.err && echo "ok $nm $c: exit 1, $(cat ours.err)" || bad "$nm $c: exit $e, $(cat ours.err)"
  done
}

# bsdtar refuses pax headers past 1 MiB ("Special header too large"): the
# 3 MB one is compared with gtar
python3 -I $G/gen.py pax3m.tar pax3m; REF=gtar check pax3m pax3m.tar
for c in pax60k paxsize gnu150; do
  python3 -I $G/gen.py $c.tar $c; check $c $c.tar
done
# pax headers around the window's end (1048560 bytes): the first member's
# size moves the pax header across it
for s in 983000 1000000 1010000 1020000 1030000 1040000 1044000 1046000 1047000 1047500 1048000 1048200 1048400 1048500 1050000; do
  for c in 100 20000 40000 70000; do
    python3 -I $G/gen.py sw.tar sweep_${s}_$c; check sweep_${s}_$c sw.tar
  done
done
python3 -I $G/gen.py paxbig.tar paxbig; expect_fail paxbig paxbig.tar "longer than 65536"
# a GNU L name of 65536 bytes and more: python can't write a long one
# with a short name, so the L header's size field says so
python3 -I $G/gen.py gnubig.tar gnubig
python3 -I - gnubig.tar <<'EOF'
import sys
b = bytearray(open(sys.argv[1], 'rb').read())
assert b[156] == ord('L')
b[124:136] = b'%011o\0' % 70000
b[148:156] = b'        '
b[148:156] = b'%06o\0 ' % sum(b[0:512])
open(sys.argv[1], 'wb').write(bytes(b) + bytes(70000))
EOF
expect_fail gnubig gnubig.tar "longer than 65536"

# gtar --format=gnu: long names and long link names
rm -rf gsrc; mkdir gsrc; (cd gsrc && printf 'a\n' > "$(printf 'G%.0s' $(seq 1 180))" && printf 'b\n' > b.txt && ln -s "$(printf 'T%.0s' $(seq 1 200))" lnk && printf 'c\n' > c.txt)
(cd gsrc && gtar --format=gnu -cf ../gnu.tar *)
check gtar-gnu gnu.tar

# size fields: base-256 and leading spaces, rewritten into a ustar archive
python3 -I - num.tar <<'EOF'
import io, sys, tarfile
t = tarfile.open(sys.argv[1], 'w', format=tarfile.USTAR_FORMAT)
for nm, n in [('b256.bin', 70000), ('space.bin', 1234), ('nul.bin', 77), ('plain.bin', 5)]:
    i = tarfile.TarInfo(nm); i.size = n; i.mtime = 0
    t.addfile(i, io.BytesIO(bytes((j * 7) % 251 for j in range(n))))
t.close()
b = bytearray(open(sys.argv[1], 'rb').read())
off = 0
while b[off] != 0:
    nm = bytes(b[off:off+100]).rstrip(b'\0').decode()
    size = int(bytes(b[off+124:off+136]).strip(b'\0 '), 8)
    if nm == 'b256.bin':
        b[off+124:off+136] = bytes([128]) + size.to_bytes(11, 'big')
    elif nm == 'space.bin':
        b[off+124:off+136] = b'    %07o ' % size
    elif nm == 'nul.bin':
        b[off+124:off+136] = b'%o' % size + b'\0' * (12 - len(b'%o' % size))
    b[off+148:off+156] = b'        '
    b[off+148:off+156] = b'%06o\0 ' % sum(b[off:off+512])
    off += 512 + (size + 511) // 512 * 512
open(sys.argv[1], 'wb').write(bytes(b))
EOF
check numeric num.tar

rm -rf $W $G
[ $fail = 0 ] && echo "ALL OK" || { echo "SOME FAILED"; exit 1; }
