# Writes proof/mg.bend from proof/mg_head.bend.in, the eight peeling
# levels L0..L7 (one per byte of the first two words), and
# proof/mg_tail.bend.in. Run from bend2-tar-demo: python3 proof/gen_mg.py
import os
d = os.path.dirname(os.path.abspath(__file__))
G = lambda z, k: "{Wd(Lk.rev_onto(List.take(&2, U32, %s, %s), acc), q) == Wd(Lk.rev_onto(%s, acc), q) : U32}" % (z, k, z)
out = []
for i in reversed(range(8)):
    c = 7 - i
    out.append("def L%d(z: List<&2, U32>, k: Nat, acc: List<&2, U32>, +e: {Pk.lenn(acc) == %dn : Nat}, +q: Nat, +hq: {Nat.is_lt(q, 2n) == True{} : Bool}, +hk: {Bool.or(Nat.is_lt(%dn, k), Nat.is_le(Pk.lenn(z), k)) == True{} : Bool}) -> %s:" % (i, i, c, G("z", "k")))
    out.append("  match z:")
    out.append("    case Nil{}:")
    out.append("      {==}")
    out.append("    case Con{+h, t}:")
    out.append("      match k:")
    out.append("        case 0n:")
    out.append("          Arr.C1.Bool.clash.ft(%s, hk)" % G("Con{h, t}", "0n"))
    out.append("        case 1n+p:")
    ee = "Equal.cong(Nat, Nat, x => 1n+x, Pk.lenn(acc), %dn, e)" % i
    if i < 7:
        out.append("          L%d(t, p, Con{h, acc}, %s, q, hq, hk)" % (i + 1, ee))
    else:
        out.append("          L8(t, p, Con{h, acc}, %s, q, hq)" % ee)
    out.append("")
head = open(os.path.join(d, "mg_head.bend.in")).read()
tail = open(os.path.join(d, "mg_tail.bend.in")).read() + open(os.path.join(d, "mg_tail2.bend.in")).read()
open(os.path.join(d, "mg.bend"), "w").write(head + "\n".join(out) + tail)
