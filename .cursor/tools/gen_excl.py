#!/usr/bin/env python3
"""Generator for L-meta-60xxx/61xxx certify-exclusion units.

Emits a Lean file in the shape of merged L-meta-61024 (PR 66142,
grayboywilliams): column-0 inductive Sol/Live/Shape, packed oneEach
wires, kernel-checked covering. Engine template:
.cursor/templates/ExclEngine.lean (that file, namespace L_meta_ENGINE).

    python3 .cursor/tools/gen_excl.py --id L-meta-61024
    python3 .cursor/tools/gen_excl.py --id L-meta-XXXX --n N --size 9 --out FILE

Fin 5, gate cap 9. Fin 4 is a different packing (8 wires) and is refused.
No double quotes in the emitted Lean. Column-0 inductive/structure is
allowed (tools/outside-read.py DATA_DECL); sorry/axiom/native_decide/macro
/notation remain banned.
"""
from __future__ import annotations

import argparse
import re
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ENGINE_PATH = ROOT / ".cursor" / "templates" / "ExclEngine.lean"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pnplib  # noqa: E402

SIZE_DEFAULT = 9
FIN_N = 5
NW = 10
ORIG_N = 16236753
BN_LINE = re.compile(r"^def (bigNat_(\d+)) : Nat := (.*)$")
STMT_RE = re.compile(
    r"testBit \((\d+) : ℕ\).*size ≤ (\d+)|size ≤ (\d+).*testBit \((\d+) : ℕ\)",
    re.S,
)
N_RE = re.compile(r"\((\d+) : ℕ\)\.testBit")
SIZE_RE = re.compile(r"size ≤ (\d+)")
FIN_RE = re.compile(r"fun u v : Fin (\d+)")
THM_TAIL = re.compile(
    r"\ntheorem PEqualNP\.Outside\.L_meta_ENGINE :.*\Z",
    re.S,
)


def short_mod(gid: str) -> str:
    return pnplib.gap_to_module(gid)


def default_stmt(n: int, size: int, fin: int = FIN_N) -> str:
    return (
        f"¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, "
        f"PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ {size} ∧ "
        f"PEqualNP.Represents.Represents "
        f"(fun u v : Fin {fin} => ({n} : ℕ).testBit "
        f"({fin} * u.val + v.val)) C)"
    )


def parse_stmt(stmt: str) -> tuple[int, int, int]:
    fin_m = FIN_RE.search(stmt)
    fin = int(fin_m.group(1)) if fin_m else FIN_N
    m = STMT_RE.search(stmt)
    if m:
        if m.group(1) is not None:
            return int(m.group(1)), int(m.group(2)), fin
        return int(m.group(4)), int(m.group(3)), fin
    nm = N_RE.search(stmt)
    sm = SIZE_RE.search(stmt)
    if nm and sm:
        return int(nm.group(1)), int(sm.group(1)), fin
    raise RuntimeError("cannot parse N/size/Fin from statement")


def parse_nat_expr(expr: str) -> int:
    toks: list = []
    i = 0
    while i < len(expr):
        if expr.startswith("Nat.lor", i):
            toks.append("lor")
            i += 7
            continue
        if expr.startswith("Nat.shiftLeft", i):
            toks.append("shl")
            i += 13
            continue
        if expr[i] in "()":
            toks.append(expr[i])
            i += 1
            continue
        if expr[i].isspace():
            i += 1
            continue
        if expr.startswith("0x", i):
            j = i + 2
            while j < len(expr) and expr[j] in "0123456789abcdefABCDEF":
                j += 1
            toks.append(int(expr[i:j], 16))
            i = j
            continue
        if expr[i].isdigit():
            j = i
            while j < len(expr) and expr[j].isdigit():
                j += 1
            toks.append(int(expr[i:j]))
            i = j
            continue
        raise ValueError(f"bad nat token at {expr[i:i+24]!r}")
    pos = 0

    def parse():
        nonlocal pos
        t = toks[pos]
        if t == "lor":
            pos += 1
            assert toks[pos] == "("
            pos += 1
            a = parse()
            assert toks[pos] == ")"
            pos += 1
            b = parse()
            return a | b
        if t == "shl":
            pos += 1
            assert toks[pos] == "("
            pos += 1
            a = parse()
            assert toks[pos] == ")"
            pos += 1
            n = parse()
            return a << n
        if t == "(":
            pos += 1
            a = parse()
            assert toks[pos] == ")"
            pos += 1
            return a
        if isinstance(t, int):
            pos += 1
            return t
        raise ValueError(t)

    return parse()


def emit_nat_expr(v: int) -> str:
    if v == 0:
        return "0"
    limbs: list[int] = []
    x = v
    while x:
        limbs.append(x & ((1 << 64) - 1))
        x >>= 64
    expr = f"(({hex(limbs[-1])}))"
    for limb in reversed(limbs[:-1]):
        expr = f"Nat.lor (Nat.shiftLeft ({expr}) 64) {hex(limb)}"
    return expr


def emit_bn_line(idx: int, v: int) -> str:
    return f"def bigNat_{idx} : Nat := {emit_nat_expr(v)}"


def load_engine_pack(text: str) -> tuple[dict[int, int], int]:
    vals: dict[int, int] = {}
    nn = None
    for line in text.splitlines():
        m = BN_LINE.match(line)
        if m:
            vals[int(m.group(2))] = parse_nat_expr(m.group(3))
            continue
        if line.startswith("def NN : Nat :="):
            nn = int(line.split(":=")[1].strip())
    if nn is None or any(i not in vals for i in range(14)):
        raise RuntimeError("engine template missing bigNat_0..13 or NN")
    return vals, nn


def cell_at(raw: list[int], k: int) -> tuple[int, int] | None:
    u = [i for i in range(FIN_N) if (raw[i] >> k) & 1]
    v = [i for i in range(FIN_N) if (raw[FIN_N + i] >> k) & 1]
    if len(u) == 1 and len(v) == 1:
        return u[0], v[0]
    return None


def make_tg(n: int, raw: list[int], bits: int) -> int:
    tg = 0
    for k in range(bits):
        cell = cell_at(raw, k)
        if cell is None:
            continue
        u, v = cell
        if (n >> (FIN_N * u + v)) & 1:
            tg |= 1 << k
    return tg


def splice(
    engine: str, gid: str, n: int, size: int, stmt: str, vals: dict[int, int], nn: int
) -> tuple[str, list[str]]:
    log: list[str] = []
    raw = [vals[i] for i in range(3, 13)]
    bits = 2 * nn
    tg = make_tg(n, raw, bits)
    aa = vals[0] & tg
    log.append(
        f"mask {n} pop={n.bit_count()} AA={aa.bit_count()} "
        f"TG={tg.bit_count()} bits={bits} size={size}"
    )
    if n == ORIG_N:
        if tg != vals[13]:
            raise RuntimeError("TG reconstruction missed original 61024 packing")
        if aa != vals[0]:
            raise RuntimeError("AA reconstruction missed original 61024 packing")
        log.append("self-check: TG/AA match L-meta-61024")
    out_lines: list[str] = []
    for line in engine.splitlines():
        m = BN_LINE.match(line)
        if m and int(m.group(2)) == 0:
            if aa == vals[0]:
                out_lines.append(line)
            else:
                out_lines.append(emit_bn_line(0, aa))
            continue
        if m and int(m.group(2)) == 13:
            if tg == vals[13]:
                out_lines.append(line)
            else:
                out_lines.append(emit_bn_line(13, tg))
            continue
        out_lines.append(line)
    text = "\n".join(out_lines) + "\n"
    mod = short_mod(gid)
    ns = f"PEqualNP.Outside.{mod}"
    new_thm = (
        f"\ntheorem PEqualNP.Outside.L_meta_ENGINE : {stmt} := by\n"
        f"  intro ⟨D, hD, hsz, hf⟩\n"
        f"  exact PEqualNP.Outside.L_meta_ENGINE.iroot D.size "
        f"(Nat.lt_succ_of_le hsz) (PEqualNP.Outside.L_meta_ENGINE.bridge D hD hf)\n"
    )
    text, nsub = THM_TAIL.subn(new_thm, text, count=1)
    if nsub != 1:
        raise RuntimeError("could not splice theorem tail")
    text = text.replace("L_meta_ENGINE", mod)
    text = text.replace(str(ORIG_N), str(n))
    if '"' in text:
        raise RuntimeError("emit contains a double quote")
    return text, log


def generate(gid: str, n: int, size: int, stmt: str, fin: int) -> tuple[str, list[str]]:
    t0 = time.time()
    if fin != FIN_N:
        raise RuntimeError(
            f"Fin {fin} is not supported (61024 packing is Fin {FIN_N}; "
            "Fin 4 needs 8 wires)"
        )
    if size != SIZE_DEFAULT:
        raise RuntimeError(
            f"size {size} is not supported (61024 covering is cap {SIZE_DEFAULT})"
        )
    if not ENGINE_PATH.is_file():
        raise RuntimeError(f"missing engine template {ENGINE_PATH}")
    engine = ENGINE_PATH.read_text(encoding="utf-8")
    vals, nn = load_engine_pack(engine)
    text, log = splice(engine, gid, n, size, stmt, vals, nn)
    reader = pnplib.find_outside_read(ROOT)
    if reader is not None:
        tmp = Path("/tmp") / f"{short_mod(gid)}.excl-precheck.lean"
        tmp.write_text(text, encoding="utf-8")
        code = pnplib.run_outside_read(tmp, root=ROOT)
        tmp.unlink(missing_ok=True)
        if code != 0:
            raise RuntimeError(f"outside-read FLAG on emit (exit {code})")
        log.append("outside-read PLAIN")
    log.append(f"emit {len(text)} bytes total={time.time() - t0:.2f}s")
    return text, log


def load_n_size_stmt(
    gid: str, n_cli: int | None, size_cli: int | None
) -> tuple[int, int, str, int]:
    row = pnplib.fetch_desk_row(gid)
    stmt = ""
    if row:
        stmt = (row.get("statement") or "").strip()
    if n_cli is not None and size_cli is not None:
        n, size = n_cli, size_cli
        fin = FIN_N
        if stmt:
            try:
                _, _, fin = parse_stmt(stmt)
            except RuntimeError:
                fin = FIN_N
        if not stmt:
            stmt = default_stmt(n, size, fin)
        return n, size, stmt, fin
    if stmt:
        n, size, fin = parse_stmt(stmt)
        return n, size, stmt, fin
    if n_cli is not None:
        size = size_cli or SIZE_DEFAULT
        return n_cli, size, default_stmt(n_cli, size), FIN_N
    raise RuntimeError(f"no desk row and no --n for {gid}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Certify-exclusion prove-file generator")
    ap.add_argument("--id", default="L-meta-61024", help="gap id")
    ap.add_argument("--n", type=int, help="5x5 mask N")
    ap.add_argument("--size", type=int, help="gate cap (default 9)")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if not ENGINE_PATH.is_file():
        print(f"missing engine template {ENGINE_PATH}", file=sys.stderr)
        return 2
    try:
        n, size, stmt, fin = load_n_size_stmt(args.id, args.n, args.size)
        text, log = generate(args.id, n, size, stmt, fin)
    except Exception as e:
        print(f"gen_excl failed: {e}", file=sys.stderr)
        return 1
    for line in log:
        print(line, file=sys.stderr)
    if args.self_test and args.out is None:
        print(f"emit {len(text)} bytes ok", file=sys.stderr)
        return 0
    out = args.out
    if out is None:
        out = ROOT / "lean" / "PEqualNP" / "Outside" / f"{short_mod(args.id)}.lean"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    print(f"wrote {out} ({out.stat().st_size} bytes)", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
