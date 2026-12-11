#!/bin/bash
# Files past 4 GiB: a sparse file of 5 GiB and one of 9 GiB (zeros, made
# with mkfile -n) round-trip through tar -cf / -xf and -czf / -xzf (also
# -xf - from the standard input); the archive's head is byte-compared with
# bsdtar --format pax's (the size field; from 8 GiB the pax size record),
# as in bend2-libs ustar/tests/big_io.sh. With BIG=DIR (big.tar,
# big.tar.gz and f.bin.sha256 there: a 300 MiB archive of one file f.bin),
# that archive is extracted plain, gzip'd and from the standard input and
# f.bin's sha256 checked. The 9 GiB file is also archived by gtar
# --format=gnu (its size field base-256, no pax record) and extracted.
# Everything is made in SCRATCH and deleted (the 9 GiB case needs about
# 18 GiB free). Needs bsdtar and gtar.
# Usage: tests/big.sh TAR_BINARY SCRATCH
set -eu
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
mkdir -p "$2"
W=$(cd "$2" && pwd)/big.$$
mkdir -p $W
cd $W
fail=0
say() { echo "$@"; }
bad() { echo "FAIL: $*"; fail=1; }
if [ -n "${BIG:-}" ]; then
  want=$(awk '{print $1}' "$BIG/f.bin.sha256")
  for c in "-xf $BIG/big.tar" "-xzf $BIG/big.tar.gz" "stdin -xf $BIG/big.tar" "stdin -xzf $BIG/big.tar.gz"; do
    rm -rf x; mkdir x
    set -- $c
    if [ "$1" = stdin ]; then (cd x && $T $2 - < $3) || bad "$c exit"; else (cd x && $T $1 $2) || bad "$c exit"; fi
    got=$(find x -type f -name f.bin -exec shasum -a 256 {} \; | awk '{print $1}')
    [ "$got" = "$want" ] && say "ok 300 MiB $c" || bad "300 MiB $c: sha256 $got"
  done
  rm -rf x
fi
for g in 5 9; do
  rm -rf big x ours.tar ours.tgz bsd.head
  mkfile -n ${g}g big
  $T -cf ours.tar big || bad "${g} GiB -cf exit"
  bsdtar --format pax --no-read-sparse -cf - big 2>/dev/null | head -c 4096 > bsd.head || true
  if [ "$g" -lt 8 ]; then ours=0; k=11; else ours=1024; k=12; fi
  a=$(xxd -s $((ours + 124)) -l $k -p ours.tar)
  b=$(xxd -s $((1024 + 124)) -l $k -p bsd.head)
  [ "$a" = "$b" ] && say "ok ${g} GiB size field $a" || bad "${g} GiB size field: ours $a bsdtar $b"
  if [ "$g" -ge 8 ]; then
    ra=$(dd if=ours.tar bs=1 skip=512 count=512 2>/dev/null | tr -d '\0')
    rb=$(dd if=bsd.head bs=1 skip=512 count=512 2>/dev/null | tr -d '\0' | grep -a ' size=')
    [ "$ra" = "$rb" ] && say "ok ${g} GiB pax record [$ra]" || bad "${g} GiB record: ours [$ra] bsdtar [$rb]"
  fi
  want=$(( g * 1073741824 + 512 + ours + 1024 ))
  want=$(( (want + 10239) / 10240 * 10240 ))
  [ $(stat -f %z ours.tar) -ge $(( g * 1073741824 + 1536 )) ] || bad "${g} GiB archive size $(stat -f %z ours.tar)"
  $T -tf ours.tar | grep -qx big && say "ok ${g} GiB -tf" || bad "${g} GiB -tf"
  mkdir x; (cd x && $T -xf ../ours.tar) || bad "${g} GiB -xf exit"
  cmp -s big x/big && say "ok ${g} GiB -xf" || bad "${g} GiB -xf differs"
  rm -rf x
  if [ "$g" = 5 ]; then
    mkdir x; (cd x && $T -xf - < ../ours.tar) || bad "${g} GiB stdin -xf exit"
    cmp -s big x/big && say "ok ${g} GiB stdin -xf" || bad "${g} GiB stdin -xf differs"
    rm -rf x
  fi
  rm -f ours.tar
  if [ "$g" -ge 8 ]; then
    # gtar --format=gnu writes the size in base-256 (no pax record)
    gtar --format=gnu -cf gnu.tar big
    [ "$(xxd -s 124 -l 1 -p gnu.tar)" = 80 ] && say "ok ${g} GiB gtar gnu size field base-256" || bad "${g} GiB gtar gnu field $(xxd -s 124 -l 12 -p gnu.tar)"
    $T -tf gnu.tar | grep -qx big && say "ok ${g} GiB gnu -tf" || bad "${g} GiB gnu -tf"
    mkdir x; (cd x && $T -xf ../gnu.tar) || bad "${g} GiB gnu -xf exit"
    rm -f gnu.tar
    cmp -s big x/big && say "ok ${g} GiB gnu -xf" || bad "${g} GiB gnu -xf differs"
    rm -rf x
  fi
  $T -czf ours.tgz big || bad "${g} GiB -czf exit"
  gzip -t ours.tgz && say "ok ${g} GiB gzip -t" || bad "${g} GiB gzip -t"
  $T -tzf ours.tgz | grep -qx big && say "ok ${g} GiB -tzf" || bad "${g} GiB -tzf"
  mkdir x; (cd x && $T -xzf ../ours.tgz) || bad "${g} GiB -xzf exit"
  cmp -s big x/big && say "ok ${g} GiB -xzf" || bad "${g} GiB -xzf differs"
  rm -rf x
  mkdir x; (cd x && $T -xzf - < ../ours.tgz) || bad "${g} GiB stdin -xzf exit"
  cmp -s big x/big && say "ok ${g} GiB stdin -xzf" || bad "${g} GiB stdin -xzf differs"
  rm -rf x big ours.tgz bsd.head
done
cd /; rm -rf $W
[ $fail = 0 ] && echo ok || { echo FAIL; exit 1; }
