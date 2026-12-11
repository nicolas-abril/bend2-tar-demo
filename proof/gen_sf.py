#!/usr/bin/env python3
# writes proof/sf.bend (tar_total, tar_safe over the streaming core) from
# sf_head.bend.in and sf_tail.bend.in (the hand-written lemmas), filling
# the head's #@ marks with the per-case lemmas (CT, TURN, SZ, SOI, STEP, Z)
#   python3 proof/gen_sf.py
import os

ST = [
    ("SArgs", []), ("SEnv", []), ("SThreads", 5), ("SMan", 4), ("SManSay", 3),
    ("SCreated", 2), ("SHead", 2), ("SFillW", 9), ("SPlainW", 3), ("SParts", 3),
    ("SXIn", 3), ("SWalk", 7), ("SXSay", 8), ("SXPut", 6), ("SLSize", 1),
    ("SLFirst", 3), ("SLNext", 4), ("SLHdr", 5), ("SXSize", 4), ("SXFirst", 6),
    ("SOIn", 4), ("SOArr", 6), ("SOIn2", 9), ("SOFeed", 9), ("SOFeedIn", 10), ("SOYield", 7),
    ("SOWin", 6), ("SORd", 6), ("SEnd", []), ("SDie", []),
]
ANS = [("AGo", 0), ("AArgs", 1), ("AEnv", 1), ("ANum", 1), ("ASize", 1), ("AData", 1), ("AArr", 1)]
REQ = [("QArgs", 0), ("QEnv", 1), ("QThreads", 0), ("QSize", 1), ("QFill", 5), ("QFillIn", 5),
       ("QPut", 4), ("QAppend", 4), ("QSay", 1), ("QPrint", 1), ("QDie", 1), ("QDone", 0)]
# the walk's waiting states: pattern (its fields as STEP binds them), the
# conjunct on its st or want, its potential, its answer and the lemma that
# goes on from it
WS = {
    "SOIn": ("Tar.SOIn{inner, src, +f, +o}", "inn(inner)", "pot(f, o)", "AGo", "Tar.AGo{}", None),
    "SOArr": ("Tar.SOArr{ww, src, +f, +o, +x, +v}", "wn(ww)", "pot(f, o)", "AArr", "Tar.AArr{a}", "PLTW(f, o, ww, a, src, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SOIn2": ("Tar.SOIn2{ww, +base, +keep, +want, +path, +f, +o, +x, +v}", "wn(ww)", "pot(f, o)", "AData", "Tar.AData{r}", "INM(r, ww, base, keep, want, path, f, o, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SOFeed": ("Tar.SOFeed{ww, s, +start, +k, +path, +f, +o, +x, +v}", "wn(ww)", "pot(f, o)", "AArr", "Tar.AArr{a}", "PLTR(f, o, ww, Rr.gs_fed(a, start, k, s), path, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SOFeedIn": ("Tar.SOFeedIn{ww, s, +off, +start, +k, +path, +f, +o, +x, +v}", "wn(ww)", "pot(f, o)", "AData", "Tar.AData{r}", "FDI(r, ww, s, off, start, k, path, f, o, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SOYield": ("Tar.SOYield{ww, s, +path, +f, +o, +x, +v}", "wn(ww)", "pot(f, o)", "ANum", "Tar.ANum{n}", "PLTR(f, o, ww, Rr.gs_go(s), path, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SOWin": ("Tar.SOWin{ww, a, src, +o, +x, +v}", "wn(ww)", "pot(Tar.xinner(o), o)", "ANum", "Tar.ANum{n}", "PLTW(Tar.xinner(o), o, ww, a, src, x, v, files, W, p, {HS}, {HW}, {HF})"),
    "SORd": ("Tar.SORd{ww, b, +path, +o, +x, +v}", "wn(ww)", "pot(Tar.xinner(o), o)", "ANum", "Tar.ANum{n}", "PLTR(Tar.xinner(o), o, ww, b, path, x, v, files, W, p, {HS}, {HW}, {HF})"),
}


def po_of(c):
    P = WS[c][2]
    return ("1n+Nat.double(%s)" % P) if c == "SOIn" else ("Nat.double(%s)" % P)


V = "abcdeghijk"


def pat(c, n, pre="Tar."):
    if isinstance(n, list):
        n = len(n)
    if n == 0:
        return f"{pre}{c}{{}}"
    return f"{pre}{c}{{" + ", ".join(V[i] + "0" for i in range(n)) + "}"


DIE = "Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}, W}"


def die_t():
    return "Tar.Xt{Tar.SDie{}, Tar.Xr{Tar.AGo{}, files, True{}}, W}"


secs = {}
out = []


def sec(n):
    global out
    out = secs.setdefault(n, [])


def w(s):
    out.append(s)




sec("RQW")
w("""
# a waiting state of fuel at most q is ok at p > 2q + 1
def CT(st: Tar.St, +fs: List<&2, Tar.Wf>, +q: Nat, +p: Nat, +hs: {Wo.safe_all(fs) == True{} : Bool}, +hr: {rq(st, 1n+q) == True{} : Bool}, +hp: {Nat.is_lt(1n+Nat.double(q), p) == True{} : Bool}) -> SP(st, fs, p):
  match st:""")
for c, n in ST:
    if c in WS:
        pt, nm, P = WS[c][0], WS[c][1], WS[c][2]
        po = po_of(c)
        HL = f"Arr.BP.and.r({nm}, Nat.is_lt({P}, 1n+q), hr)"
        HN = f"Arr.BP.and.l({nm}, Nat.is_lt({P}, 1n+q), hr)"
        lt = f"Nt.DM({P}, q, {HL})" if c == "SOIn" else f"Arr.V.Lt.succ({po}, 1n+Nat.double(q), Nt.DM({P}, q, {HL}))"
        w(f"    case {pt}:\n      ({pt.replace('+', '')}, ({{==}}, amk(Wo.safe_all(fs), Bool.and({nm}, Nat.is_lt({po}, p)), hs, amk({nm}, Nat.is_lt({po}, p), {HN}, Nt.lt.le2({po}, 2n+Nat.double(q), p, {lt}, hp)))))")
    else:
        w(f"    case {pat(c, n)}:\n      Arr.C1.Bool.clash.ft(SP({pat(c, n)}, fs, p), hr)")
sec("TURN")
# TURN
w("""
# a request whose names are safe and whose state runs at fuel at most q,
# answered from the world W: stopped with safe files, or a state ok at p
def TURN(g: Tar.Go, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +q: Nat, +p: Nat, +hg: {gok(g, 1n+q) == True{} : Bool}, +hs: {Wo.safe_all(files) == True{} : Bool}, +hp: {Nat.is_lt(1n+Nat.double(q), p) == True{} : Bool}) -> XP(Tar.xt_turn_w(g, files, W), p):
  match g:
    case Tar.Go{r, st}:
      match r:""")
CT = "CT(st, fs, q, p, hs2, HR, hp)"
for c, n in REQ:
    pt = pat(c, n)
    if c in ("QArgs", "QEnv", "QDie", "QDone"):
        w(f"        case {pt}:\n          (Tar.xt_turn_w(Tar.Go{{{pt}, st}}, files, W), ({{==}}, hs))")
    elif c == "QPut":
        w("        case Tar.QPut{+name, a, start, +n}:\n          PUTR(name, Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start), files, st, W, p, hs, Arr.BP.and.l(Tar.name_ok(name), rq(st, 1n+q), hg), fs => hs2 => CT(st, fs, q, p, hs2, Arr.BP.and.r(Tar.name_ok(name), rq(st, 1n+q), hg), hp))")
    elif c == "QAppend":
        w("        case Tar.QAppend{+name, a, start, +n}:\n          APPR(name, Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start), files, st, W, p, hs, Arr.BP.and.l(Tar.name_ok(name), rq(st, 1n+q), hg), fs => hs2 => CT(st, fs, q, p, hs2, Arr.BP.and.r(Tar.name_ok(name), rq(st, 1n+q), hg), hp))")
    elif c == "QSize":
        w("        case Tar.QSize{+name}:\n          TK(Tar.QSize{name}, st, files, W, p, CT(st, files, q, p, hs, hg, hp), y => h => SZF(Tar.found(W, name), Tar.fsize(Tar.look(W, name)), files, y, W, p, hs, h))")
    else:
        w(f"        case {pt}:\n          TK({pt}, st, files, W, p, CT(st, files, q, p, hs, hg, hp), y => h => h)")

sec("STEP")
# STEP
w("""
# the step from a state ok at 1 + p reaches one ok at p
def STEP(+p: Nat, st: Tar.St, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +h: {okl(st, files, 1n+p) == True{} : Bool}) -> XP(Tar.xt_turn_w(Tar.step(st, ans), files, W), p):
  match st:""")
HS = {
    "SXSize": "Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(3n+Nat.double(XYX), 1n+p), h)",
    "SXFirst": "Arr.BP.and.l(Wo.safe_all(files), Nat.is_lt(2n+Nat.double(pot(Tar.xinner(size), size)), 1n+p), h)",
}
PAT = {
    "SXSize": "Tar.SXSize{gz, +x, +v, +path}",
    "SXFirst": "Tar.SXFirst{gz, +x, +v, +path, +size, +k}",
}
GOOD = {
    "SXSize": ("ASize", "Tar.ASize{+n}", "Arr.BP.and.mk(Wo.safe_all(files), Nat.is_lt(2n+Nat.double(pot(Tar.xinner(n), n)), p), {HS}, XSF0(pot(Tar.xinner(n), n), XYX, p, hV(n), Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(3n+Nat.double(XYX), 1n+p), h)))"),
    "SXFirst": ("AArr", "Tar.AArr{a}", "XFR(Gzip.is_gzip(a), gz, x, v, path, size, k, files, W, p, {HS}, Arr.BP.and.r(Wo.safe_all(files), Nat.is_lt(2n+Nat.double(pot(Tar.xinner(size), size)), 1n+p), h))"),
}
HWv = {}
HFv = {}
for c in WS:
    pt, nm, P, ag, ap, body = WS[c]
    po = po_of(c)
    inner = f"Bool.and({nm}, Nat.is_lt({po}, 1n+p))"
    HS[c] = f"Arr.BP.and.l(Wo.safe_all(files), {inner}, h)"
    PAT[c] = pt
    HWv[c] = f"Arr.BP.and.l({nm}, Nat.is_lt({po}, 1n+p), Arr.BP.and.r(Wo.safe_all(files), {inner}, h))"
    HFv[c] = f"Arr.BP.and.r({nm}, Nat.is_lt({po}, 1n+p), Arr.BP.and.r(Wo.safe_all(files), {inner}, h))"
    if c == "SOIn":
        body = "SOI(inner, src, f, o, files, W, p, {HS}, {HW}, {HF})"
    GOOD[c] = (ag, ap, body)
SZ = []
for c, n in ST:
    if c == "SXSize":
        a_good, a_pat, body = GOOD[c]
        hs = HS[c].replace("XYX", "Y")
        body = body.replace("{HS}", hs).replace("XYX", "Y")
        w(f"    case {PAT[c]}:\n      Arr.C1.Bool.clash.ft(XP(Tar.xt_turn_w(Tar.step(Tar.SXSize{{gz, x, v, path}}, ans), files, W), p), h)")
        SZ.append("\n# the size's step (the start, whose bound Y is a parameter: a closed 2^85\n# would be unrolled by the checker)\ndef SZ(+p: Nat, +Y: Nat, hV: @n: U64.U64 -> {Nat.is_lt(pot(Tar.xinner(n), n), 1n+Y) == True{} : Bool}, gz: Bool, +x: Bool, +v: Bool, +path: String, ans: Tar.Ans, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +h: {Bool.and(Wo.safe_all(files), Nat.is_lt(3n+Nat.double(Y), 1n+p)) == True{} : Bool}) -> XP(Tar.xt_turn_w(Tar.step(Tar.SXSize{gz, x, v, path}, ans), files, W), p):\n  match ans:")
        for ac, an in ANS:
            if ac == a_good:
                SZ.append(f"    case {a_pat}:\n      (Tar.xt_turn_w(Tar.x_size(gz, x, v, path, n), files, W), ({{==}}, {body}))")
            else:
                SZ.append(f"    case {pat(ac, an)}:\n      ({DIE}, ({{==}}, {hs}))")
    elif c in GOOD:
        a_good, a_pat, body = GOOD[c]
        body = body.replace("{HS}", HS[c]).replace("{HW}", HWv.get(c, "")).replace("{HF}", HFv.get(c, ""))
        w(f"    case {PAT[c]}:\n      match ans:")
        for ac, an in ANS:
            if ac == a_good:
                w(f"        case {a_pat}:\n          {body}")
            else:
                w(f"        case {pat(ac, an)}:\n          ({DIE}, ({{==}}, {HS[c]}))")
    else:
        w(f"    case {pat(c, n)}:\n      Arr.C1.Bool.clash.ft(XP(Tar.xt_turn_w(Tar.step({pat(c, n)}, ans), files, W), p), h)")

sec("SZ")
for s_ in SZ:
    w(s_)

sec("SOI")
# SOI: so_in
w("""
# a member's message answered (so_in): the walk on to the next header, or
# the member's put; any other inner state dies
def SOI(inner: Tar.St, src: Tar.Src, +f: Nat, +o: U64.U64, +files: List<&2, Tar.Wf>, +W: List<&2, Tar.Wf>, +p: Nat, +hs: {Wo.safe_all(files) == True{} : Bool}, +hi: {inn(inner) == True{} : Bool}, +hp: {Nat.is_lt(1n+Nat.double(pot(f, o)), 1n+p) == True{} : Bool}) -> XP(Tar.xt_turn_w(Tar.so_in(inner, src, f, o), files, W), p):
  match inner:""")
for c, n in ST:
    if c == "SWalk":
        w("    case Tar.SWalk{q0, a, +off, +size, n, +x, +v}:\n      PLTW(f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src, x, v, files, W, p, hs, {==}, Arr.V.Lt.succ(Nat.double(pot(f, o)), p, hp))")
    elif c == "SXSay":
        w("    case Tar.SXSay{q0, a, +name, +off, +size, +n, +x, +v}:\n      CUTR(name, a, off, size, n, src, f, o, x, v, files, W, p, hs, hi, hp)")
    else:
        w(f"    case {pat(c, n)}:\n      ({DIE}, ({{==}}, hs))")

sec("Z")
# Z
w("""
# no running state is ok at 0
def Z(st: Tar.St, +files: List<&2, Tar.Wf>, +h: {okl(st, files, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match st:""")
ZB = {
    "SXFirst": ("Tar.SXFirst{a0, b0, c0, d0, +e0, g0}", "2n+Nat.double(pot(Tar.xinner(e0), e0))", "Nat.is_lt(2n+Nat.double(pot(Tar.xinner(e0), e0)), 0n)"),
}
for c, n in ST:
    if c in ZB:
        p_, x, lt = ZB[c]
        w(f"    case {p_}:\n      Equal.trans(Bool, False{{}}, {lt}, True{{}}, Equal.sym(Bool, {lt}, False{{}}, Arr.V.Lt.no0({x})), Arr.BP.and.r(Wo.safe_all(files), {lt}, h))")
    elif c == "SXSize":
        w("    case Tar.SXSize{a0, b0, c0, d0}:\n      h")
    elif c in WS:
        pt, nm, P = WS[c][0], WS[c][1], WS[c][2]
        po = po_of(c)
        lt = f"Nat.is_lt({po}, 0n)"
        w(f"    case {pt}:\n      Equal.trans(Bool, False{{}}, {lt}, True{{}}, Equal.sym(Bool, {lt}, False{{}}, Arr.V.Lt.no0({po})), Arr.BP.and.r({nm}, {lt}, Arr.BP.and.r(Wo.safe_all(files), Bool.and({nm}, {lt}), h)))")
    else:
        w(f"    case {pat(c, n)}:\n      h")



# St and Want are Type (not Data): a conjunct that reads one (wn, inn) goes
# second, where andl/andr take it erased
def split_args(s, i):
    depth = 0; args = []; cur = i + 1; j = i
    while True:
        c = s[j]
        if c in '({[':
            depth += 1
        elif c in ')}]':
            depth -= 1
            if depth == 0:
                args.append(s[cur:j].strip())
                return args, j + 1
        elif c == ',' and depth == 1:
            args.append(s[cur:j].strip()); cur = j + 1
        j += 1


def st_part(a):
    return a.startswith('wn(') or a.startswith('inn(')


def rw(s):
    out = []; i = 0
    names = ['Bool.and(', 'amk(', 'Arr.BP.and.l(', 'Arr.BP.and.r(']
    while i < len(s):
        hit = None
        for nm in names:
            if s.startswith(nm, i) and (i == 0 or not (s[i-1].isalnum() or s[i-1] in '._')):
                hit = nm; break
        if not hit:
            out.append(s[i]); i += 1; continue
        args, e = split_args(s, i + len(hit) - 1)
        args = [rw(a) for a in args]
        if hit == 'Bool.and(':
            if st_part(args[0]):
                args = [args[1], args[0]]
            out.append('Bool.and(' + ', '.join(args) + ')')
        elif hit == 'amk(':
            if len(args) == 4 and st_part(args[0]):
                args = [args[1], args[0], args[3], args[2]]
            out.append('amk(' + ', '.join(args) + ')')
        else:
            l = hit == 'Arr.BP.and.l('
            if st_part(args[0]):
                args = [args[1], args[0], args[2]]
                l = not l
            out.append(('andl(' if l else 'andr(') + ', '.join(args) + ')')
        i = e
    return ''.join(out)

D = os.path.dirname(os.path.abspath(__file__))
head = open(os.path.join(D, "sf_head.bend.in")).read()
J = lambda n: "\n".join(secs[n]) + "\n"
for m, n in (("#@RQW\n", J("RQW")), ("#@TURN\n", J("TURN")), ("#@STEP\n", J("SZ") + J("SOI") + J("STEP") + J("Z"))):
    assert m in head
    head = head.replace(m, n)
open(os.path.join(D, "sf.bend"), "w").write(rw(head + open(os.path.join(D, "sf_tail.bend.in")).read()))

