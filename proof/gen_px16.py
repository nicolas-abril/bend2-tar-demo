#!/usr/bin/env python3
# Appends px16b.in (macros expanded) to px16.bend's hand-written head
# (px16a.bend). Run from bend2-tar-demo: python3 proof/gen_px16.py
import os, re
here = os.path.dirname(os.path.abspath(__file__))
M = {
  'X': 'T.xarchive(Wo.members(W))',
  'S': 'Tar.fsize(X)',
  'SW': 'Tar.fsize(@X)',
  'K': 'Tar.umin(Tar.fsize(X), Tar.wcap())',
  'KW': 'Tar.umin(Tar.fsize(@X), Tar.wcap())',
  'Y': 'List.drop(&2, U32, X, U32.to_nat(0))',
  'YW': 'List.drop(&2, U32, @X, U32.to_nat(0))',
  'WIN': 'Tar.wb_go(List.take(&2, U32, @Y, U32.to_nat(@K)), Array.new(U32, 18n, 0), 0)',
  'WINW': 'Tar.wb_go(List.take(&2, U32, @YW, U32.to_nat(@KW)), Array.new(U32, 18n, 0), 0)',
  'MS': 'Mg.Mx(Arr.D.bt.get(Mg.ts(X), 0), Arr.D.bt.get(Mg.ts(X), 1))',
  'MB': 'Mg.Mx(Arr.D.bt.get(Mg.tb(X), 0), Arr.D.bt.get(Mg.tb(X), 1))',
  'FW': 'Tar.xfuel_at(@SW)',
  'ACT': 'Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(Mg.ts(@X)), Tar.CFile{@KW, 0, @SW, "in"}}',
  'T0': 'Tar.xt_turn_w(Tar.x_start(False{}, True{}, xv, "in"), [], [Tar.Wf{"in", @X}])',
  'TB': 'Tar.xt_turn_w(Tar.x_start(gz, True{}, xv, "in"), [], [Tar.Wf{"in", bytes}])',
  'RUN': 'Tar.extract_run_v(@X, False{}, xv)',
}
def expand(s):
    while True:
        t = re.sub(r'@([A-Z0-9]+)\b', lambda m: M[m.group(1)], s)
        if t == s:
            return t
        s = t
a = open(os.path.join(here, 'px16a.bend')).read().rstrip('\n')
b = expand(open(os.path.join(here, 'px16b.in')).read())
open(os.path.join(here, 'px16.bend'), 'w').write(a + '\n' + b)
