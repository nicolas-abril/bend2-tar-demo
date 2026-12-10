#!/usr/bin/env python3
# Writes px16.bend from px16.in, its macros expanded. A line "#@L term"
# sets the list the macros below it are about (X in the generic lemmas,
# the world's archive in the world's); it is not copied.
# Run from anywhere: python3 proof/gen_px16.py
import os, re
here = os.path.dirname(os.path.abspath(__file__))
M = {
  'Z': 'U64.zero()',
  'S': 'Tar.fsize(@L)',
  'K': 'U64.clamp(@S, Tar.wcap())',
  'Y': 'List.drop(&2, U32, @L, U64.to_nat(@Z))',
  'WIN': 'Tar.wb_go(List.take(&2, U32, @Y, U32.to_nat(@K)), Array.new(U32, 18n, 0), 0)',
  'A1': 'Tar.wb_go(List.take(&2, U32, @Y, U32.to_nat(@K)), Arr.AR.toArr(Pk.Zt(18n)), 0)',
  'ARR': 'Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, @L, U32.to_nat(@K)), [])))',
  'F': 'P1.bud(Tar.xinner(@S), @S)',
  'ACT': 'Tar.AcWin{Tar.WHead{0}, @ARR, Tar.CFile{@K, @Z, @S, "in"}}',
  'HL': '{Nat.is_lt(Pk.lenn(@L), Arr.AR.P2(63n)) == True{} : Bool}',
  'T0': 'Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", @L}])',
  'TB': 'Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}])',
  'RUN': 'Tar.extract_run_v(@L, False{}, xv)',
  'U88': 'Arr.C4.Nat.up(88n, 1n)',
}
def expand(s, L):
    while True:
        t = re.sub(r'@([A-Z0-9]+)\b', lambda m: L if m.group(1) == 'L' else M[m.group(1)], s)
        if t == s:
            return t
        s = t
out = []
L = 'X'
for line in open(os.path.join(here, 'px16.in')).read().split('\n'):
    if line.startswith('#@L '):
        L = line[4:].strip()
        continue
    out.append(expand(line, L))
open(os.path.join(here, 'px16.bend'), 'w').write('\n'.join(out))
