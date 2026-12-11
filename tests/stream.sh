#!/bin/bash
# Many members of assorted sizes (headers land at every offset of the 1 MiB
# windows), long names (pax), archived by bsdtar (pax) and by ours; each
# extracted by the streaming tar plain, gzip'd, gzip'd in 64 KiB members,
# and from stdin (also handed over in small pieces); listed too. Needs bsdtar, gzip and python3.
# Usage: tests/stream.sh TAR_BINARY
set -eu
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
W=$(mktemp -d)
mkdir -p $W/src; cd $W/src
python3 -c "
import os, random
random.seed(7)
names=[]
for i in range(2500):
    n=random.choice([0,1,511,512,513,1000,4096,20000,random.randint(0,70000)])
    nm=('f%04d' % i) + ('_' + 'x'*random.randint(100,240) if i % 97 == 0 else '')
    open(nm,'wb').write(os.urandom(n) if i%3 else bytes(n))
    names.append(nm)
open('../names','w').write('\n'.join(names))
"
bsdtar --format pax -cf ../bsd.tar -T ../names
$T -cf ../ours.tar $(cat ../names)
cd $W
gzip -n -c bsd.tar > bsd.tgz
python3 -c "
import gzip,sys
b=open('ours.tar','rb').read()
o=open('mm.tgz','wb')
for i in range(0,len(b),65536): o.write(gzip.compress(b[i:i+65536],mtime=0))
"
ok() { for f in $(cat names); do cmp -s src/$f x/$f || { echo "  MISMATCH $f"; return 1; }; done; echo "  ok ($(ls x | wc -l | tr -d ' ') files)"; }
for c in "-xf ../bsd.tar" "-xf ../ours.tar" "-xzf ../bsd.tgz" "-xf ../mm.tgz"; do
  rm -rf x; mkdir x; (cd x && $T $c); echo "$c"; ok
done
rm -rf x; mkdir x; (cd x && cat ../bsd.tgz | $T -xzf -); echo "stdin bsd.tgz"; ok
rm -rf x; mkdir x; (cd x && cat ../ours.tar | $T -xf -); echo "stdin ours.tar"; ok
rm -rf x; mkdir x; (cd x && cat ../mm.tgz | $T -xf -); echo "stdin mm.tgz"; ok
# a pipe that hands the archive over in small uneven pieces
rm -rf x; mkdir x; (cd x && python3 -c "
import sys, time, random
random.seed(3)
b=open('../ours.tar','rb').read(); o=sys.stdout.buffer; i=0
while i < len(b):
    k=random.choice([1,100,4096,70000]); o.write(b[i:i+k]); o.flush(); i+=k
" | $T -xf -); echo "stdin ours.tar in pieces"; ok
cat ours.tar | $T -tf - > l5; bsdtar -tf ours.tar > l6; cmp l5 l6 && echo "-tf - lists as bsdtar"
cat bsd.tgz | $T -tzf - > l7; bsdtar -tf bsd.tar > l8; cmp l7 l8 && echo "-tzf - lists as bsdtar"
$T -tzf mm.tgz > l1; bsdtar -tf ours.tar > l2; cmp l1 l2 && echo "-tzf mm.tgz lists as bsdtar"
$T -tf bsd.tar > l3; bsdtar -tf bsd.tar > l4; cmp l3 l4 && echo "-tf bsd.tar lists as bsdtar"
ls -l bsd.tar mm.tgz | awk '{print $5, $9}'
cd /; rm -rf $W
