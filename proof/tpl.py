# python3 proof/tpl.py proof/pxN.in: write proof/pxN.bend, the template with
# its @-macros (the plain round trip's common terms and parameter lists)
# expanded, longest names first
import sys

Y = "List.drop(&2, U32, X, U64.to_nat(B))"
O = "(t + Ustar.entry_len(name, T.size_of(data)) - 512 : U32)"
M = {
    "@Y": Y,
    "@A": "Arr.AR.toArr(tr)",
    "@CF": 'Tar.CFile{n, B, S, "in"}',
    "@O5": f"({O} + 512 : U32)",
    "@O": O,
    "@WP": ("+X: List<&2, U32>, +n: U32, +B: U64.U64, +S: U64.U64, +tr: Arr.D.BT, +hS: {U64.to_nat(S) == Pk.lenn(X) : Nat}, "
            "+hB: {Nat.is_lt(Pk.lenn(X), U64.to_nat(B)) == False{} : Bool}, +hX: {BL.bytes_ok(X) == True{} : Bool}, +hn: {U32.is_le(n, Tar.wcap()) == True{} : Bool}, "
            "+hp: {Arr.AR.perf(18n, tr) == True{} : Bool}, +hu: {List.take(&2, U32, " + Y + ", U32.to_nat(n)) == Lk.UL(18n, tr, U32.to_nat(n), []) : List<&2, U32>}"),
    "@WA": "X, n, B, S, tr, hS, hB, hX, hn, hp, hu",
    "@RP": "+files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +o: U64.U64, +v: Bool, +t: U32",
    "@RA": "files, W, p, o, v, t",
    "@HF": ("+hd: {List.drop(&2, U32, " + Y + ", U32.to_nat(t)) == T.xarchive(R) : List<&2, U32>}, +h2: {W1.wcat(List.reverse(&2, Tar.Wf, files), W1.wfs(R)) == W : List<&2, Tar.Wf>}, "
            "+h3: {P1.mok(R) == True{} : Bool}, +H: Nat, +hH: {P1.mn(R) == H : Nat}, +q: Nat, +h4: {P1.q4(q) == U32.to_nat(t) : Nat}, "
            "+hF: {Nat.is_lt(P1.ph(Pk.lenn(" + Y + "), H, 1n), 1n+P1.bud(p, o)) == True{} : Bool}"),
    "@HA": "hd, h2, h3, H, hH, q, h4, hF",
}
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from destr import destr

# @PK on a line of its own: the WHead want pk destructured, around the
# lines below it (indented two more)
PKF = ["R", "+hd", "+h2", "+h3", "+H", "+hH", "+q", "+h4", "+hF"]
def expand_pk(s):
    ls = s.split('\n'); out = []; i = 0
    while i < len(ls):
        l = ls[i]
        if l.strip() == '@PK':
            ind = len(l) - len(l.lstrip())
            body = []; i += 1
            while i < len(ls) and (len(ls[i]) - len(ls[i].lstrip())) > ind and ls[i].strip():
                body.append(ls[i][ind + 2:]); i += 1
            out.extend(destr("pk", PKF, body, ind))
        else:
            out.append(l); i += 1
    return '\n'.join(out)

src = sys.argv[1]
s = expand_pk(open(src).read())
# parameter lists first (they contain other macros), then the rest
for k in ["@WP", "@HF", "@WA", "@RP", "@RA", "@HA", "@CF", "@O5", "@O", "@Y", "@A"]:
    s = s.replace(k, M[k])
assert '@' not in s.replace('@{', ''), [l for l in s.split('\n') if '@' in l][:3]
open(src[:-3] + '.bend', 'w').write(s)
