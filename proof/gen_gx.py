#!/usr/bin/env python3
# Writes gx.bend from gx.in, its macros expanded (z the gzip file, W the
# world, xv the verbosity, as named in gx.in).
# Run from anywhere: python3 proof/gen_gx.py
import os, re
here = os.path.dirname(os.path.abspath(__file__))
M = {
  'Z': 'U64.zero()',
  'S': 'Tar.fsize(z)',
  'K': 'U64.clamp(@S, Tar.wcap())',
  'Y': 'List.drop(&2, U32, z, U64.to_nat(@Z))',
  'WIN': 'Tar.wb_go(List.take(&2, U32, @Y, U32.to_nat(@K)), Array.new(U32, 18n, 0), 0)',
  'WINK': 'Tar.wb_go(List.take(&2, U32, @Y, U32.to_nat(K)), Array.new(U32, 18n, 0), 0)',
  'PBK': 'Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0)',
  'TT': 'Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(@K)), []))',
  'ARR': 'Arr.AR.toArr(@TT)',
  'MB': 'U32.is_eq(U32.and(U32.or(Arr.D.bt.get(@TT, 0), U32.shln(U32.shln(Arr.D.bt.get(@TT, 1), 24n), 8n)), 65535), 35615)',
  'Q0': 'Rr.gs_start(@ARR, @K, @S, 1048576)',
  'K0': 'GQ.K0(z)',
  'QS': 'Rr.gs_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(@K0)), Array.new(U32, 18n, 0), 0), @K0, U64.from_nat(List.length(&2, U32, z)), 1048576)',
  'F': 'P1.bud(Tar.xinner(@S), @S)',
  'ACT': 'Tar.AcRd{Tar.WHead{0}, @Q0, "in"}',
  'A': 'T.xarchive(Wo.members(W))',
  'G0': 'Nat.add(Nat.mul(4n, Pk.lenn(z)), Arr.AR.P2(20n))',
  'H': 'P1.mn(Wo.members(W))',
  'T0': 'Tar.xt_turn_w(Tar.x_start(True{}, True{}, xv, "in"), [], [Tar.Wf{"in", z}])',
  'RUN': 'Tar.extract_run_v(z, True{}, xv)',
  'U88': 'Arr.C4.Nat.up(88n, 1n)',
  'HZ': '{Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}',
  'HO': '{Nat.is_lt(Pk.lenn(@A), U64.up(64n, 1n)) == True{} : Bool}',
  'H16': '{Nat.is_lt(Pk.lenn(z), U64.up(4n, 1n)) == False{} : Bool}',
  'OK': '+ok: {T.xmembers_ok(Wo.members(W)) == True{} : Bool}, +nl: {Wo.nl_ok(Wo.members(W)) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool}',
}
def expand(s):
    while True:
        t = re.sub(r'@([A-Z0-9]+)\b', lambda m: M[m.group(1)], s)
        if t == s:
            return t
        s = t
src = open(os.path.join(here, 'gx.in')).read()
open(os.path.join(here, 'gx.bend'), 'w').write(expand(src))
