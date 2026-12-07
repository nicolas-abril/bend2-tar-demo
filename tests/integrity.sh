#!/bin/sh
# usage: tests/integrity.sh (after make tar); needs bsdtar and python3
fail=0
# integrity tests: corrupted inputs make tar x / tar t exit 1; good ones still extract
T=$(cd "$(dirname "$0")/.." && pwd)/tar
W=$(mktemp -d)
mkdir -p $W/src; cd $W/src
printf 'hello tar\n' > a.txt
head -c 70000 /dev/urandom > b.bin
L=$(printf 'n%.0s' $(seq 1 150)).txt
printf 'long\n' > $L
TAR_ARGS="-cf ../ok.tar a.txt b.bin $L" $T
$T -czf ../ok.tgz a.txt b.bin $L
bsdtar -cf ../bsd.tar a.txt b.bin $L
bsdtar -czf ../bsd.tgz a.txt b.bin $L
bsdtar --format pax -cf ../bsdpax.tar a.txt b.bin $L
cd $W
# flip(file, offset, out): xor the byte at offset with 0x01
flip() { python3 -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());o=int(sys.argv[2]);o=o if o>=0 else len(b)+o;b[o]^=1;open(sys.argv[3],'wb').write(b)" "$1" "$2" "$3"; }
run() { # run name expect args...
  name=$1; want=$2; shift 2
  rm -rf x; mkdir x; cd x
  TAR_ARGS="$*" $T > ../out.txt 2> ../err.txt; rc=$?
  cd ..
  if [ $rc -eq $want ]; then r=ok; else r=FAIL; fail=1; fi
  echo "$r $name: exit $rc $(head -c 80 err.txt | tr '\n' ' ')"
}
cmpx() { cmp x/a.txt src/a.txt && cmp x/b.bin src/b.bin && cmp x/$L src/$L && echo "   files match"; }
run "ours tar xf" 0 -xf ../ok.tar; cmpx
run "ours tgz xzf" 0 -xzf ../ok.tgz; cmpx
run "bsdtar tar xf" 0 -xf ../bsd.tar; cmpx
run "bsdtar tgz xzf" 0 -xzf ../bsd.tgz; cmpx
run "bsdtar pax xf" 0 -xf ../bsdpax.tar; cmpx
run "ours tar tf" 0 -tf ../ok.tar
run "ours tgz tzf" 0 -tzf ../ok.tgz
# a flipped data byte in the middle of the gzip stream
N=$(wc -c < ok.tgz); flip ok.tgz $((N/2)) bad_data.tgz
run "tgz flipped data byte, xzf" 1 -xzf ../bad_data.tgz; ls x | wc -l | sed 's/^ */   files written: /'
run "tgz flipped data byte, tzf" 1 -tzf ../bad_data.tgz
# flipped CRC byte and ISIZE byte in the trailer
flip ok.tgz -8 bad_crc.tgz; run "tgz flipped CRC byte" 1 -xzf ../bad_crc.tgz
flip ok.tgz -1 bad_len.tgz; run "tgz flipped ISIZE byte" 1 -xzf ../bad_len.tgz
# flipped header bytes: the first header's name, a later member's size field, the pax header
flip ok.tar 0 bad_h0.tar; run "tar flipped first header byte" 1 -xf ../bad_h0.tar
flip ok.tar 0 bad_h0.tar; run "tar flipped first header byte, tf" 1 -tf ../bad_h0.tar
flip ok.tar 1030 bad_h1.tar; run "tar flipped byte in the 2nd header (b.bin)" 1 -xf ../bad_h1.tar; ls x | sed 's/^/   wrote: /'
P=$(python3 -c "
import sys;b=open('ok.tar','rb').read()
o=0
while o<len(b):
  if b[o+156:o+157]==b'x': print(o); break
  sz=int(b[o+124:o+136].rstrip(b'\0 ') or b'0',8); o+=512+(sz+511)//512*512
")
flip ok.tar $((P+3)) bad_pax.tar; run "tar flipped pax header byte" 1 -xf ../bad_pax.tar
rm -rf $W
exit $fail
