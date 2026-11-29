#!/usr/bin/env python3
"""Batch generator for constructive Side-five / Side-six existence gaps.

Family: a fan-in-two circuit of size at most K represents the n-by-n table
mask.testBit (n * i + j) on the oneEach promise, with NestedCover.ReadsBack
(2n). Templates size5-ao2 / size6-ao2 are Monotone2 (AND/OR); size5-not3
and size5-not2 are FanInTwo (AND/OR/NOT). Skip refute rows (no program).

Search: grouping construction from the desk sketch (group rows by column
set, or columns by row set), then kissat/cadical at the posted bound.
Emit the merged L-meta-62250 shape: one theorem, explicit Circuit witness,
simp on Monotone2/FanInTwo, decide for ReadsBack / size / Represents.

    python3 .cursor/tools/gen_side.py --id L-meta-XXXX
    python3 .cursor/tools/gen_side.py --id L-meta-XXXX --out FILE
    python3 .cursor/tools/gen_side.py --offerable
    python3 .cursor/tools/gen_side.py --scan 20 --sat-timeout 30

No double quotes in the emitted Lean. Import only PEqualNP.Defs.
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pnplib  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
GAPS_URL = pnplib.GAPS_URL
USER_AGENT = pnplib.USER_AGENT

OPS_AO = ("and", "or")
OPS_NOT = ("and", "or", "not")

FIN_RE = re.compile(r"Fin (\d+)")
SIZE_RE = re.compile(r"size ≤ (\d+)")
READS_RE = re.compile(r"ReadsBack (\d+)")
TESTBIT_RE = re.compile(
    r"(?:Nat\.testBit (\d+)|testBit (\d+)|\((\d+) : ℕ\)\.testBit)"
)
NO_PROG_RE = re.compile(
    r": no (?:program|AND)|It is false that|¬ \(", re.I
)


class Cnf:
    def __init__(self):
        self.n = 0
        self.clauses = []
        self.names = {}

    def var(self, *key):
        if key in self.names:
            return self.names[key]
        self.n += 1
        self.names[key] = self.n
        return self.n

    def add(self, *lits):
        self.clauses.append(tuple(int(x) for x in lits))

    def exactly_one(self, vs):
        vs = list(vs)
        if not vs:
            self.add()
            return
        self.add(*vs)
        for a, b in itertools.combinations(vs, 2):
            self.add(-a, -b)

    def at_most_one(self, vs):
        vs = list(vs)
        for a, b in itertools.combinations(vs, 2):
            self.add(-a, -b)

    def iff_and(self, o, ins):
        if not ins:
            self.add(o)
            return
        for a in ins:
            self.add(-o, a)
        self.add(o, *[-a for a in ins])

    def iff_or(self, o, ins):
        if not ins:
            self.add(-o)
            return
        for a in ins:
            self.add(-a, o)
        self.add(-o, *ins)

    def dump(self, fh):
        fh.write(f"p cnf {self.n} {len(self.clauses)}\n")
        for cl in self.clauses:
            fh.write(" ".join(str(x) for x in cl) + " 0\n")


def one_each(n, m, u, v):
    return [i == u for i in range(n)] + [j == v for j in range(m)]


def adj(mask, m, u, v):
    return bool((mask >> (m * u + v)) & 1)


def eval_gate(op, args):
    if op == "and":
        return all(args) if args else True
    if op == "or":
        return any(args) if args else False
    if op == "not":
        return not (args[0] if args else False)
    raise ValueError(op)


def eval_circuit(gates, output, x):
    w = list(x)
    for op, ins in gates:
        args = [w[i] if 0 <= i < len(w) else False for i in ins]
        w.append(eval_gate(op, args))
    return w[output] if 0 <= output < len(w) else False


def represents(gates, output, n, m, mask):
    for u in range(n):
        for v in range(m):
            got = eval_circuit(gates, output, one_each(n, m, u, v))
            if got != adj(mask, m, u, v):
                return False
    return True


def reads_back(gates, nin):
    for j, (_op, ins) in enumerate(gates):
        for w in ins:
            if w < 0 or w >= nin + j:
                return False
    return True


def fanin_ok(gates, allow_not):
    for op, ins in gates:
        if len(ins) > 2:
            return False
        if op == "not":
            if not allow_not or len(ins) > 1:
                return False
        elif op not in ("and", "or"):
            return False
    return True


def encode(n, m, mask, k, allow_not):
    """CNF for a k-gate circuit representing mask on oneEach.

    ReadsBack is built in: gate j may only read wires < n+m+j.
    Dummy padding gates allowed; compact them after decode.
    """
    ops = OPS_NOT if allow_not else OPS_AO
    c = Cnf()
    nin = n + m
    nwire = nin + k
    nops = len(ops)

    def op(j, t):
        return c.var("op", j, t)

    def use(j, s, w):
        return c.var("use", j, s, w)

    def has(j, s):
        return c.var("has", j, s)

    def outw(w):
        return c.var("out", w)

    def val(t, w):
        return c.var("v", t, w)

    for j in range(k):
        c.exactly_one([op(j, t) for t in range(nops)])
        nw = nin + j
        for s in (0, 1):
            wires = [use(j, s, w) for w in range(nw)]
            c.add(-has(j, s), *wires)
            c.at_most_one(wires)
            for w in range(nw):
                c.add(-use(j, s, w), has(j, s))
        c.add(-has(j, 1), has(j, 0))
        if allow_not:
            c.add(-op(j, 2), -has(j, 1))

    c.exactly_one([outw(w) for w in range(nwire)])

    points = [(u, v) for u in range(n) for v in range(m)]
    for t, (u, v) in enumerate(points):
        bits = one_each(n, m, u, v)
        for w in range(nin):
            if bits[w]:
                c.add(val(t, w))
            else:
                c.add(-val(t, w))
        for j in range(k):
            z = val(t, nin + j)
            nw = nin + j
            in0 = c.var("in0", t, j)
            in1 = c.var("in1", t, j)
            c.add(has(j, 0), -in0)
            for w in range(nw):
                c.add(-use(j, 0, w), -in0, val(t, w))
                c.add(-use(j, 0, w), in0, -val(t, w))
            c.add(has(j, 1), -in1)
            for w in range(nw):
                c.add(-use(j, 1, w), -in1, val(t, w))
                c.add(-use(j, 1, w), in1, -val(t, w))
            a0 = c.var("a0", t, j)
            a1 = c.var("a1", t, j)
            c.iff_or(a0, [-has(j, 0), in0])
            c.iff_or(a1, [-has(j, 1), in1])
            zand = c.var("zand", t, j)
            c.iff_and(zand, [a0, a1])
            o0 = c.var("o0", t, j)
            o1 = c.var("o1", t, j)
            c.iff_and(o0, [has(j, 0), in0])
            c.iff_and(o1, [has(j, 1), in1])
            zor = c.var("zor", t, j)
            c.iff_or(zor, [o0, o1])
            c.add(-op(j, 0), -z, zand)
            c.add(-op(j, 0), z, -zand)
            c.add(-op(j, 1), -z, zor)
            c.add(-op(j, 1), z, -zor)
            if allow_not:
                znot = c.var("znot", t, j)
                c.iff_or(znot, [-has(j, 0), -in0])
                c.add(-op(j, 2), -z, znot)
                c.add(-op(j, 2), z, -znot)

        want = adj(mask, m, u, v)
        y = c.var("y", t)
        parts = []
        for w in range(nwire):
            p = c.var("yp", t, w)
            c.iff_and(p, [outw(w), val(t, w)])
            parts.append(p)
        c.iff_or(y, parts)
        if want:
            c.add(y)
        else:
            c.add(-y)

    return c


def parse_model(text):
    vals = set()
    for line in text.splitlines():
        if not line.startswith("v "):
            continue
        for tok in line.split()[1:]:
            if tok == "0":
                continue
            lit = int(tok)
            if lit > 0:
                vals.add(lit)
    return vals


def decode(cnf: Cnf, model, n, m, k, allow_not):
    ops = OPS_NOT if allow_not else OPS_AO
    nin = n + m
    nwire = nin + k
    true = set(model)
    gates = []
    for j in range(k):
        opname = None
        for t, name in enumerate(ops):
            if cnf.names[("op", j, t)] in true:
                opname = name
        ins = []
        for s in (0, 1):
            if cnf.names.get(("has", j, s), 0) not in true:
                continue
            for w in range(nin + j):
                if cnf.names.get(("use", j, s, w), 0) in true:
                    ins.append(w)
                    break
        gates.append((opname, ins))
    output = None
    for w in range(nwire):
        if cnf.names[("out", w)] in true:
            output = w
            break
    return gates, output


def run_sat_solver(cnf: Cnf, cmd_prefix, timeout=60):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        cnf.dump(fh)
        cnf_path = fh.name
    cmd = list(cmd_prefix) + [cnf_path]
    try:
        r = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout + 5
        )
    except subprocess.TimeoutExpired:
        return "timeout", None
    out = (r.stdout or "") + (r.stderr or "")
    if "s SATISFIABLE" in out or "\ns SATISFIABLE" in out:
        return "sat", parse_model(out)
    if "s UNSATISFIABLE" in out:
        return "unsat", None
    if (
        "s UNKNOWN" in out
        or "c *** time limit hit" in out
        or "maximum time" in out.lower()
    ):
        return "timeout", None
    return "unknown", out[-500:]


def run_sat(cnf: Cnf, timeout=60):
    kissat = shutil.which("kissat")
    cadical = shutil.which("cadical")
    if not kissat and not cadical:
        raise SystemExit("need kissat or cadical")
    if kissat:
        return run_sat_solver(cnf, [kissat, "--sat"], timeout)
    return run_sat_solver(cnf, [cadical], timeout)


def compact(gates, output, nin):
    """Drop gates outside the output cone and reindex."""
    need = [False] * len(gates)

    def visit(w):
        if w < nin:
            return
        gi = w - nin
        if gi < 0 or gi >= len(gates) or need[gi]:
            return
        need[gi] = True
        for inp in gates[gi][1]:
            visit(inp)

    visit(output)
    old_to_new = {}
    new_gates = []
    for j, used in enumerate(need):
        if not used:
            continue
        op, ins = gates[j]
        new_ins = []
        for w in ins:
            if w < nin:
                new_ins.append(w)
            else:
                new_ins.append(old_to_new[w])
        old_to_new[nin + j] = nin + len(new_gates)
        new_gates.append((op, new_ins))
    new_out = output if output < nin else old_to_new[output]
    return new_gates, new_out


def or_chain(wires, gates, nin):
    if not wires:
        gates.append(("or", []))
        return nin + len(gates) - 1
    acc = wires[0]
    for w in wires[1:]:
        gates.append(("or", [acc, w]))
        acc = nin + len(gates) - 1
    return acc


def group_side(n, m, mask, by_row):
    """Desk sketch: group rows by column set (or columns by row set).

    A group whose set is every column (resp. every row) needs no AND on
    oneEach inputs.
    """
    groups = defaultdict(list)
    if by_row:
        for u in range(n):
            s = tuple(v for v in range(m) if adj(mask, m, u, v))
            groups[s].append(u)
    else:
        for v in range(m):
            s = tuple(u for u in range(n) if adj(mask, m, u, v))
            groups[s].append(v)
    gates = []
    nin = n + m
    terms = []
    for s, members in groups.items():
        if not s:
            continue
        if by_row:
            all_right = len(s) == m
            all_left = len(members) == n
            left_wires = list(members)
            right_wires = [n + v for v in s]
        else:
            all_right = len(members) == m
            all_left = len(s) == n
            left_wires = list(s)
            right_wires = [n + v for v in members]
        if all_right:
            t = or_chain(left_wires, gates, nin)
        elif all_left:
            t = or_chain(right_wires, gates, nin)
        else:
            a = or_chain(left_wires, gates, nin)
            b = or_chain(right_wires, gates, nin)
            gates.append(("and", [a, b]))
            t = nin + len(gates) - 1
        terms.append(t)
    if not terms:
        return gates, or_chain([], gates, nin)
    out = or_chain(terms, gates, nin)
    return gates, out


def grouping_circuit(n, m, mask):
    a = group_side(n, m, mask, True)
    b = group_side(n, m, mask, False)
    return a if len(a[0]) <= len(b[0]) else b


def rectangles(n, m, mask):
    ones = {
        (u, v) for u in range(n) for v in range(m) if adj(mask, m, u, v)
    }
    rects = []
    for rbits in range(1, 1 << n):
        rows = tuple(i for i in range(n) if (rbits >> i) & 1)
        for cbits in range(1, 1 << m):
            cols = tuple(j for j in range(m) if (cbits >> j) & 1)
            cells = frozenset((u, v) for u in rows for v in cols)
            if cells <= ones:
                rects.append((rows, cols, cells))
    return rects, ones


def rect_cost(n, m, rows, cols):
    if len(cols) == m:
        return max(0, len(rows) - 1)
    if len(rows) == n:
        return max(0, len(cols) - 1)
    return max(0, len(rows) - 1) + max(0, len(cols) - 1) + 1


def greedy_rectangles(n, m, mask):
    rects, ones = rectangles(n, m, mask)
    uncovered = set(ones)
    chosen = []
    while uncovered:
        best = None
        best_key = None
        for rows, cols, cells in rects:
            hit = cells & uncovered
            if not hit:
                continue
            cost = rect_cost(n, m, rows, cols)
            key = (len(hit) / (cost + 1.0), len(hit), -cost)
            if best_key is None or key > best_key:
                best_key = key
                best = (rows, cols, cells)
        if best is None:
            break
        chosen.append(best)
        uncovered -= best[2]
    return chosen


def build_from_rects(n, m, chosen):
    gates = []
    nin = n + m
    or_cache = {}

    def or_of(wires):
        key = tuple(sorted(set(wires)))
        if key in or_cache:
            return or_cache[key]
        w = or_chain(list(key), gates, nin)
        or_cache[key] = w
        return w

    terms = []
    for rows, cols, _cells in chosen:
        if len(cols) == m:
            t = or_of(rows)
        elif len(rows) == n:
            t = or_of([n + v for v in cols])
        else:
            a = or_of(rows)
            b = or_of([n + v for v in cols])
            gates.append(("and", [a, b]))
            t = nin + len(gates) - 1
        terms.append(t)
    if not terms:
        return gates, or_of([])
    out = terms[0] if len(terms) == 1 else or_of(terms)
    return gates, out


def rectangle_circuit(n, m, mask):
    chosen = greedy_rectangles(n, m, mask)
    return build_from_rects(n, m, chosen)


def verify(gates, output, n, m, mask, allow_not):
    if output is None:
        return False
    if not fanin_ok(gates, allow_not):
        return False
    if not reads_back(gates, n + m):
        return False
    return represents(gates, output, n, m, mask)


def find_circuit(n, m, mask, kmax, allow_not, timeout=60):
    """Return (gates, output, how) of size ≤ kmax, or None."""
    nin = n + m
    for out in range(nin):
        if verify([], out, n, m, mask, allow_not):
            return [], out, "input"
    candidates = []
    g, o = grouping_circuit(n, m, mask)
    g, o = compact(g, o, nin)
    if verify(g, o, n, m, mask, allow_not):
        print(f"  grouping size={len(g)} (bound {kmax})", file=sys.stderr)
        candidates.append((len(g), g, o, "grouping"))
    else:
        print("  grouping failed python eval", file=sys.stderr)
    try:
        rg, ro = rectangle_circuit(n, m, mask)
        rg, ro = compact(rg, ro, nin)
        if verify(rg, ro, n, m, mask, allow_not):
            print(f"  rect size={len(rg)} (bound {kmax})", file=sys.stderr)
            candidates.append((len(rg), rg, ro, "rect"))
        else:
            print("  rect failed python eval", file=sys.stderr)
    except Exception as e:
        print(f"  rect error {e}", file=sys.stderr)
    if candidates:
        candidates.sort(key=lambda x: x[0])
        sz, g, o, how = candidates[0]
        if sz <= kmax:
            return g, o, how

    cnf = encode(n, m, mask, kmax, allow_not)
    t0 = time.time()
    status, model = run_sat(cnf, timeout=timeout)
    dt = time.time() - t0
    print(
        f"  sat k={kmax} not={int(allow_not)} vars={cnf.n} "
        f"clauses={len(cnf.clauses)} {status} {dt:.2f}s",
        file=sys.stderr,
    )
    if status != "sat":
        return None
    gates, output = decode(cnf, model, n, m, kmax, allow_not)
    gates, output = compact(gates, output, nin)
    if not verify(gates, output, n, m, mask, allow_not):
        raise RuntimeError("SAT model failed Python eval")
    if len(gates) > kmax:
        raise RuntimeError(f"compacted size {len(gates)} > bound {kmax}")
    return gates, output, f"sat-{status}"


def fmt_gate(op, ins):
    ins_s = ", ".join(str(i) for i in ins)
    return (
        f"⟨PEqualNP.CircuitLowerBounds.GateOp.{op}, [{ins_s}]⟩"
    )


def flatten_stmt(stmt):
    return " ".join((stmt or "").split())


def indent_stmt(stmt):
    lines = [ln.rstrip() for ln in (stmt or "").strip().splitlines()]
    if not lines:
        return ""
    if len(lines) == 1:
        return lines[0]
    return lines[0] + "\n" + "\n".join("  " + ln.strip() for ln in lines[1:])


def parse_spec(stmt, title=""):
    s = stmt or ""
    t = title or ""
    if NO_PROG_RE.search(t) or flatten_stmt(s).startswith("¬"):
        raise RuntimeError("refute / no-program row; skip")
    fin_m = FIN_RE.search(s)
    size_m = SIZE_RE.search(s)
    tb = TESTBIT_RE.search(s)
    rb = READS_RE.search(s)
    if not (fin_m and size_m and tb):
        raise RuntimeError("cannot parse Fin / size / testBit from statement")
    n = int(fin_m.group(1))
    kmax = int(size_m.group(1))
    mask = int(next(g for g in tb.groups() if g is not None))
    reads = int(rb.group(1)) if rb else 2 * n
    allow_not = "FanInTwo" in s or "AND/OR/NOT" in t
    if "Monotone2" in s:
        allow_not = False
    pred = "FanInTwo" if allow_not else "Monotone2"
    return {
        "n": n,
        "m": n,
        "mask": mask,
        "kmax": kmax,
        "reads": reads,
        "allow_not": allow_not,
        "pred": pred,
    }


def emit_lean(module, stmt, pred, gates, output):
    gates_s = ", ".join(fmt_gate(op, ins) for op, ins in gates)
    stmt_s = indent_stmt(stmt)
    pred_full = f"PEqualNP.MetaComplexity.{pred}"
    text = (
        "import PEqualNP.Defs\n"
        f"theorem {module} : {stmt_s} :=\n"
        f"  ⟨⟨[{gates_s}], {output}⟩, "
        f"by simp [{pred_full}], by decide +kernel, by decide +kernel, "
        f"by decide +kernel⟩\n"
    )
    if '"' in text:
        raise RuntimeError("emit contains a double quote")
    return text


def default_out(gid: str) -> Path:
    return ROOT / "lean" / "PEqualNP" / "Outside" / f"{pnplib.gap_to_module(gid)}.lean"


_GAPS_CACHE = None


def row_from_gaps_cache(gid: str) -> dict | None:
    global _GAPS_CACHE
    paths = [
        Path("/tmp/pnp/gaps.json"),
        ROOT / ".pnp" / "gaps.json",
    ]
    if _GAPS_CACHE is None:
        blob = None
        for p in paths:
            if p.is_file():
                try:
                    blob = json.loads(p.read_text())
                    break
                except Exception:
                    blob = None
        if blob is None:
            try:
                blob = fetch_gaps()
            except Exception:
                blob = {"gaps": []}
        _GAPS_CACHE = {g.get("id"): g for g in (blob.get("gaps") or []) if g.get("id")}
    return _GAPS_CACHE.get(gid)


def load_row(gid: str, n_cli, k_cli, mask_cli, allow_not_cli):
    row = pnplib.fetch_desk_row(gid)
    if row is None:
        row = row_from_gaps_cache(gid)
    stmt = ""
    title = ""
    if row:
        stmt = (row.get("statement") or "").strip()
        title = row.get("title") or ""
        tmpl = (row.get("faithful_by_template") or {}).get("template") or ""
        print(
            f"  desk {gid} tmpl={tmpl} offerable={row.get('offerable_now')}",
            file=sys.stderr,
        )
    if stmt:
        spec = parse_spec(stmt, title)
    else:
        if n_cli is None or k_cli is None or mask_cli is None:
            raise RuntimeError(f"no desk row and no --n/--k/--mask for {gid}")
        spec = {
            "n": n_cli,
            "m": n_cli,
            "mask": mask_cli,
            "kmax": k_cli,
            "reads": 2 * n_cli,
            "allow_not": bool(allow_not_cli),
            "pred": "FanInTwo" if allow_not_cli else "Monotone2",
        }
        pred = spec["pred"]
        stmt = (
            f"∃ C : PEqualNP.CircuitLowerBounds.Circuit, "
            f"PEqualNP.MetaComplexity.{pred} C ∧ "
            f"PEqualNP.MetaComplexity.NestedCover.ReadsBack {spec['reads']} C ∧ "
            f"C.size ≤ {spec['kmax']} ∧ "
            f"PEqualNP.Represents.Represents "
            f"(fun (i : Fin {spec['n']}) (j : Fin {spec['n']}) => "
            f"Nat.testBit {spec['mask']} "
            f"({spec['n']} * i.val + j.val)) C"
        )
    if n_cli is not None:
        spec["n"] = n_cli
        spec["m"] = n_cli
    if k_cli is not None:
        spec["kmax"] = k_cli
    if mask_cli is not None:
        spec["mask"] = mask_cli
    if allow_not_cli is not None:
        spec["allow_not"] = bool(allow_not_cli)
        spec["pred"] = "FanInTwo" if spec["allow_not"] else "Monotone2"
    spec["stmt"] = stmt
    spec["title"] = title
    spec["row"] = row
    return spec


def is_constructive_side(g: dict) -> bool:
    t = g.get("title") or ""
    if not (t.startswith("Side-five") or t.startswith("Side-six")):
        return False
    if NO_PROG_RE.search(t):
        return False
    return ": an AND" in t


def fetch_gaps():
    req = urllib.request.Request(GAPS_URL, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def cmd_offerable() -> int:
    d = fetch_gaps()
    rows = [g for g in d.get("gaps") or [] if is_constructive_side(g)]
    off = [g for g in rows if g.get("offerable_now")]
    print(f"constructive Side-five/six {len(rows)}")
    print(f"offerable_now {len(off)}")
    for g in off:
        t = g.get("title") or ""
        tmpl = (g.get("faithful_by_template") or {}).get("template")
        print(
            f"{g['id']}\tpr={g.get('pr_open')}\theld={g.get('held_now')}"
            f"\ttmpl={tmpl}\t{t[:90]}"
        )
    return 0


def cmd_scan(limit: int, timeout: int) -> int:
    d = fetch_gaps()
    cands = []
    for g in d.get("gaps") or []:
        if not is_constructive_side(g):
            continue
        if g.get("pr_open") or g.get("held_now"):
            continue
        t = g.get("title") or ""
        m = re.search(r"at most (\d+) gates", t)
        m2 = re.search(r"table (\d+)", t)
        if not (m and m2):
            continue
        n = 6 if t.startswith("Side-six") else 5
        cands.append(
            {
                "id": g["id"],
                "n": n,
                "kmax": int(m.group(1)),
                "mask": int(m2.group(1)),
                "allow_not": "AND/OR/NOT" in t,
                "off": bool(g.get("offerable_now")),
                "tmpl": (g.get("faithful_by_template") or {}).get("template"),
            }
        )
    cands.sort(key=lambda r: (0 if r["off"] else 1, r["kmax"], r["n"]))
    cands = cands[:limit]
    ok = 0
    for row in cands:
        print(
            f"scan {row['id']} n={row['n']} k≤{row['kmax']} "
            f"not={int(row['allow_not'])} off={int(row['off'])} "
            f"tmpl={row['tmpl']}",
            file=sys.stderr,
        )
        t0 = time.time()
        try:
            found = find_circuit(
                row["n"],
                row["n"],
                row["mask"],
                row["kmax"],
                row["allow_not"],
                timeout=timeout,
            )
        except Exception as e:
            print(f"  ERROR {e}", file=sys.stderr)
            found = None
        dt = time.time() - t0
        if found is None:
            print(f"SKIP {row['id']} {dt:.2f}s")
            continue
        gates, output, how = found
        print(
            f"OK {row['id']} size={len(gates)} out={output} via={how} {dt:.2f}s"
        )
        ok += 1
    print(f"scan ok {ok}/{len(cands)}")
    return 0 if ok else 1


def generate_one(gid, spec, timeout):
    n, m, mask, kmax = spec["n"], spec["m"], spec["mask"], spec["kmax"]
    allow_not = spec["allow_not"]
    print(
        f"search {gid} n={n} mask={mask} k≤{kmax} "
        f"not={int(allow_not)} pred={spec['pred']}",
        file=sys.stderr,
    )
    t0 = time.time()
    found = find_circuit(n, m, mask, kmax, allow_not, timeout=timeout)
    search_s = time.time() - t0
    if found is None:
        print(f"NO CIRCUIT {gid} {search_s:.2f}s", file=sys.stderr)
        return None
    gates, output, how = found
    print(
        f"found {gid} size={len(gates)} out={output} via={how} "
        f"{search_s:.2f}s gates={gates}",
        file=sys.stderr,
    )
    module = pnplib.lemma_module_name(gid)
    text = emit_lean(module, spec["stmt"], spec["pred"], gates, output)
    return {
        "text": text,
        "gates": gates,
        "output": output,
        "how": how,
        "search_s": search_s,
        "size": len(gates),
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Side-five/six constructive circuit generator"
    )
    ap.add_argument("--id", help="gap id")
    ap.add_argument("--n", type=int, help="Fin n (5 or 6)")
    ap.add_argument("--k", type=int, help="posted size bound")
    ap.add_argument("--mask", type=int, help="table integer")
    ap.add_argument(
        "--not",
        dest="allow_not",
        action="store_true",
        default=None,
        help="FanInTwo (AND/OR/NOT). Default: parse the desk statement.",
    )
    ap.add_argument("--ao", action="store_true", help="force Monotone2")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--sat-timeout", type=int, default=90)
    ap.add_argument(
        "--offerable",
        action="store_true",
        help="list constructive Side-five/six rows the desk marks offerable_now",
    )
    ap.add_argument(
        "--scan",
        type=int,
        metavar="N",
        help="SAT-only scan of N PR-free unheld constructive rows (smallest bound first)",
    )
    args = ap.parse_args()

    if args.offerable:
        return cmd_offerable()
    if args.scan:
        return cmd_scan(args.scan, args.sat_timeout)
    if not args.id:
        ap.error("need --id, --offerable, or --scan")

    allow_not = args.allow_not
    if args.ao:
        allow_not = False
    spec = load_row(args.id, args.n, args.k, args.mask, allow_not)
    result = generate_one(args.id, spec, args.sat_timeout)
    if result is None:
        print(f"SKIP {args.id}")
        return 1
    out = args.out or default_out(args.id)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(result["text"], encoding="utf-8")
    print(out)
    print(
        f"emit {out} bytes={len(result['text'])} size={result['size']} "
        f"via={result['how']} search={result['search_s']:.2f}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
