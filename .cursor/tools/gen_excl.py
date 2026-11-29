#!/usr/bin/env python3
"""Generator for L-meta-60xxx/61xxx certify-exclusion units.

Emits a non-inductive Lean file in the shape of merged L-meta-61083
(PR 66132, aenkod, Apache License 2.0): packed 256-sample oneEach columns
plus a kernel-checked Live/noptT search that no fan-in-two circuit of size
at most 9 represents the 5x5 mask. Engine template:
.cursor/templates/ExclEngine.lean (from that file, no inductive).

    python3 .cursor/tools/gen_excl.py --id L-meta-61083
    python3 .cursor/tools/gen_excl.py --id L-meta-XXXX --n N --size 9 --out FILE

No double quotes in the emitted Lean. No sorry / axiom / native_decide /
inductive / macro / notation.
"""
from __future__ import annotations

import argparse
import re
import sys
import time
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ENGINE_PATH = ROOT / ".cursor" / "templates" / "ExclEngine.lean"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pnplib  # noqa: E402

M60 = (1 << 128) - 1
P60 = 1 << 128
M2 = (1 << 256) - 1
SIZE_DEFAULT = 9
CHUNK = 80
DECIDE_HDR = (
    "set_option maxRecDepth 32000 in\n"
    "set_option maxHeartbeats 0 in\n"
)
STMT_RE = re.compile(
    r"testBit \((\d+) : ℕ\).*size ≤ (\d+)|size ≤ (\d+).*testBit \((\d+) : ℕ\)",
    re.S,
)
N_RE = re.compile(r"\((\d+) : ℕ\)\.testBit")
SIZE_RE = re.compile(r"size ≤ (\d+)")
FIN_RE = re.compile(r"fun u v : Fin (\d+)")


def nneg(x: int) -> int:
    return M2 - x


def nsep0(x: int) -> int:
    return (x % P60) & (M60 - ((x >> 128) % P60))


def nsep1(x: int) -> int:
    return (x % P60) ^ ((x >> 128) % P60)


def nsep(d: bool, x: int) -> int:
    return nsep1(x) if d else nsep0(x)


def ncuts(d: bool, ws: list[int]) -> int:
    v = 0
    for w in ws:
        v |= nsep(d, w)
    return v


def is_fresh(w: int, ws: list[int]) -> bool:
    return w != 0 and w != M2 and w not in ws


def nis_goal(ws: list[int]) -> bool:
    return len(ws) == 1 and ws[0] == M60


def ins(w: int, l: list[int]) -> list[int]:
    out: list[int] = []
    i = 0
    while i < len(l) and not (w <= l[i]):
        out.append(l[i])
        i += 1
    out.append(w)
    out.extend(l[i:])
    return out


def isort(l: list[int]) -> list[int]:
    acc: list[int] = []
    for x in reversed(l):
        acc = ins(x, acc)
    return acc


def cut_r(d: bool, l: list[int]) -> int:
    v = 0
    for x in l:
        v |= nsep(d, x)
    return v


def u_split(ws: list[int]):
    out = []
    pre: list[int] = []
    rest = list(ws)
    while rest:
        a, post = rest[0], rest[1:]
        out.append((list(pre), a, post))
        pre = [a] + pre
        rest = post
    return out


def outer_s(ws: list[int]):
    out = []
    pre: list[int] = []
    rest = list(ws)
    while rest:
        a, after = rest[0], rest[1:]
        mid: list[int] = []
        postrest = list(after)
        while postrest:
            b, post = postrest[0], postrest[1:]
            out.append((list(pre), a, list(mid), b, post))
            mid = [b] + mid
            postrest = post
        pre = [a] + pre
        rest = after
    return out


def kids_u_one(d: bool, max_next: int, sz: int, ws: list[int], t) -> list[list[int]]:
    pre, a, post = t
    w = nneg(a)
    base = cut_r(d, pre) | ncuts(d, post)
    r = list(reversed(pre)) + post
    out: list[list[int]] = []
    if is_fresh(w, ws):
        if sz <= max_next and (nsep(d, w) | base) == M60:
            out.append(ins(w, r))
        if sz + 1 <= max_next and (nsep(d, w) | base | nsep(d, a)) == M60:
            out.append(ins(w, ins(a, r)))
    return out


def kids_u(d: bool, max_next: int, ws: list[int]) -> list[list[int]]:
    res: list[list[int]] = []
    for t in u_split(ws):
        res.extend(kids_u_one(d, max_next, len(ws), ws, t))
    return res


def kids_b_one(
    d: bool,
    max_next: int,
    sz: int,
    ws: list[int],
    a: int,
    b: int,
    sa: int,
    sb: int,
    base: int,
    r: list[int],
    w: int,
) -> list[list[int]]:
    out: list[list[int]] = []
    if not is_fresh(w, ws):
        return out
    if (sz - 1) <= max_next and (nsep(d, w) | base) == M60:
        out.append(ins(w, r))
    if sz <= max_next and (nsep(d, w) | base | sa) == M60:
        out.append(ins(w, ins(a, r)))
    if sz <= max_next and (nsep(d, w) | base | sb) == M60:
        out.append(ins(w, ins(b, r)))
    if sz + 1 <= max_next:
        out.append(ins(w, ins(a, ins(b, r))))
    return out


def kids_b(d: bool, max_next: int, ws: list[int]) -> list[list[int]]:
    res: list[list[int]] = []
    sz = len(ws)
    for pre, a, mid, b, post in outer_s(ws):
        base = cut_r(d, pre) | cut_r(d, mid) | ncuts(d, post)
        r = list(reversed(pre)) + list(reversed(mid)) + post
        sa, sb = nsep(d, a), nsep(d, b)
        for w in (a & b, a | b):
            res.extend(kids_b_one(d, max_next, sz, ws, a, b, sa, sb, base, r, w))
    return res


@lru_cache(maxsize=None)
def nopt_t(t: int, k: int, ws: tuple[int, ...]) -> bool:
    wsl = list(ws)
    if t == 0:
        return nopt0(k, wsl)
    return nopt_step(t - 1, k, wsl)


def nopt0(k: int, ws: list[int]) -> bool:
    if k == 0:
        return nis_goal(ws)
    if nis_goal(ws):
        return True
    k1 = k - 1
    if len(ws) <= k1 + 2:
        return b_scan(False, k1 + 1, 0, k1, ws)
    return False


def nopt_step(tn: int, k: int, ws: list[int]) -> bool:
    if k == 0:
        return False
    k1 = k - 1
    if not (tn <= k1 and len(ws) <= (k1 + 1 - tn)):
        return False
    u = u_scan(tn > 0, (k1 + 1 - tn), tn, k1, ws)
    b = b_scan(True, k1 - tn, tn + 1, k1, ws)
    return u or b


def u_scan(d: bool, max_next: int, prev_t: int, prev_k: int, ws: list[int]) -> bool:
    return u_aux(d, max_next, len(ws), prev_t, prev_k, ws, list(ws), [], 0)


def u_aux(
    d: bool,
    max_next: int,
    sz: int,
    prev_t: int,
    prev_k: int,
    ws: list[int],
    rest: list[int],
    pre: list[int],
    pre_cut: int,
) -> bool:
    if not rest:
        return False
    a, post = rest[0], rest[1:]
    if u_one(
        d,
        max_next,
        sz,
        prev_t,
        prev_k,
        ws,
        a,
        nsep(d, a),
        pre_cut | ncuts(d, post),
        pre,
        post,
    ):
        return True
    return u_aux(
        d,
        max_next,
        sz,
        prev_t,
        prev_k,
        ws,
        post,
        [a] + pre,
        pre_cut | nsep(d, a),
    )


def u_one(
    d: bool,
    max_next: int,
    sz: int,
    prev_t: int,
    prev_k: int,
    ws: list[int],
    a: int,
    sa: int,
    base: int,
    pre: list[int],
    post: list[int],
) -> bool:
    w2 = nneg(a)
    if not is_fresh(w2, ws):
        return False
    r = list(reversed(pre)) + post
    if sz <= max_next and (nsep(d, w2) | base) == M60:
        if nopt_t(prev_t, prev_k, tuple(ins(w2, r))):
            return True
    if sz + 1 <= max_next and (nsep(d, w2) | base | sa) == M60:
        if nopt_t(prev_t, prev_k, tuple(ins(w2, ins(a, r)))):
            return True
    return False


def b_scan(d: bool, max_next: int, ih_t: int, ih_k: int, ws: list[int]) -> bool:
    return outer_aux(d, max_next, len(ws), ih_t, ih_k, ws, list(ws), [], 0)


def outer_aux(
    d: bool,
    max_next: int,
    sz: int,
    ih_t: int,
    ih_k: int,
    ws: list[int],
    rest: list[int],
    pre: list[int],
    pre_cut: int,
) -> bool:
    if not rest:
        return False
    a, after = rest[0], rest[1:]
    if inner_aux(
        d, max_next, sz, ih_t, ih_k, ws, a, nsep(d, a), pre, pre_cut, after, [], 0
    ):
        return True
    return outer_aux(
        d, max_next, sz, ih_t, ih_k, ws, after, [a] + pre, pre_cut | nsep(d, a)
    )


def inner_aux(
    d: bool,
    max_next: int,
    sz: int,
    ih_t: int,
    ih_k: int,
    ws: list[int],
    a: int,
    sa: int,
    pre: list[int],
    pre_cut: int,
    rest: list[int],
    mid: list[int],
    mid_cut: int,
) -> bool:
    if not rest:
        return False
    b, post = rest[0], rest[1:]
    base = pre_cut | mid_cut | ncuts(d, post)
    if b_pair(d, max_next, sz, ih_t, ih_k, ws, a, b, sa, nsep(d, b), base, pre, mid, post):
        return True
    return inner_aux(
        d,
        max_next,
        sz,
        ih_t,
        ih_k,
        ws,
        a,
        sa,
        pre,
        pre_cut,
        post,
        [b] + mid,
        mid_cut | nsep(d, b),
    )


def b_pair(
    d: bool,
    max_next: int,
    sz: int,
    ih_t: int,
    ih_k: int,
    ws: list[int],
    a: int,
    b: int,
    sa: int,
    sb: int,
    base: int,
    pre: list[int],
    mid: list[int],
    post: list[int],
) -> bool:
    r = list(reversed(pre)) + list(reversed(mid)) + post
    for w in (a & b, a | b):
        if b_one(d, max_next, sz, ih_t, ih_k, ws, a, b, sa, sb, base, r, w):
            return True
    return False


def b_one(
    d: bool,
    max_next: int,
    sz: int,
    ih_t: int,
    ih_k: int,
    ws: list[int],
    a: int,
    b: int,
    sa: int,
    sb: int,
    base: int,
    r: list[int],
    w: int,
) -> bool:
    if not is_fresh(w, ws):
        return False
    if (sz - 1) <= max_next and (nsep(d, w) | base) == M60:
        if nopt_t(ih_t, ih_k, tuple(ins(w, r))):
            return True
    if sz <= max_next and (nsep(d, w) | base | sa) == M60:
        if nopt_t(ih_t, ih_k, tuple(ins(w, ins(a, r)))):
            return True
    if sz <= max_next and (nsep(d, w) | base | sb) == M60:
        if nopt_t(ih_t, ih_k, tuple(ins(w, ins(b, r)))):
            return True
    if sz + 1 <= max_next:
        if nopt_t(ih_t, ih_k, tuple(ins(w, ins(a, ins(b, r))))):
            return True
    return False


def pick_bits(ins_n: list[int], m: int) -> list[int]:
    out = []
    for a in ins_n:
        if m % 2 == 1:
            out.append(a)
        m //= 2
    return out


def roots_a(k: int, t: int, ins_n: list[int]) -> list[list[int]]:
    out = []
    d = t > 0
    for m in range(1024):
        ws = pick_bits(ins_n, m)
        if len(ws) <= (k + 1 - t) and ncuts(d, ws) == M60:
            out.append(ws)
    return out


def kids_a(k1: int, t: int, ws: list[int]) -> list[tuple[bool, list[int]]]:
    out: list[tuple[bool, list[int]]] = []
    if t > 0:
        for c in kids_u(t - 1 > 0, k1 + 1 - (t - 1), ws):
            out.append((True, c))
    for c in kids_b(t > 0, k1 + 1 - t, ws):
        out.append((False, c))
    return out


def all_kids_a(k1: int, t: int, ins_n: list[int]) -> list[tuple[bool, list[int]]]:
    out: list[tuple[bool, list[int]]] = []
    for ws in roots_a(k1 + 1, t, ins_n):
        out.extend(kids_a(k1, t, isort(ws)))
    return out


def min_cover(ins_n: list[int]) -> int:
    mn = 99
    for m in range(1024):
        ws = pick_bits(ins_n, m)
        if ncuts(True, ws) == M60:
            mn = min(mn, len(ws))
    return mn if mn < 99 else 0


def pack(n: int) -> tuple[list[int], list[int], list[int]]:
    edges = [(u, v) for u in range(5) for v in range(5) if (n >> (5 * u + v)) & 1]
    nedges = [(u, v) for u in range(5) for v in range(5) if not (n >> (5 * u + v)) & 1]
    if not edges or not nedges:
        raise RuntimeError(f"mask {n} is empty or complete; exclusion is false")
    cell_u: list[int] = []
    cell_v: list[int] = []
    for i in range(128):
        u, v = edges[i % len(edges)]
        cell_u.append(u)
        cell_v.append(v)
    for i in range(128):
        u, v = nedges[i % len(nedges)]
        cell_u.append(u)
        cell_v.append(v)
    ins = [0] * 10
    for k in range(256):
        ins[cell_u[k]] |= 1 << k
        ins[5 + cell_v[k]] |= 1 << k
    return ins, cell_u, cell_v


def emit_nat(name: str, v: int) -> str:
    limbs = [(v >> (64 * i)) & ((1 << 64) - 1) for i in range(4)]
    expr = f"(0x{limbs[3]:x} : ℕ)"
    for limb in reversed(limbs[:-1]):
        expr = f"(Nat.lor (Nat.shiftLeft {expr} 64) (0x{limb:x} : ℕ))"
    return f"private def {name} : ℕ := {expr}"


def emit_list(name: str, xs: list[int]) -> str:
    body = ", ".join(str(x) for x in xs)
    return f"def {name} : List ℕ := [{body}]"


def short_mod(gid: str) -> str:
    return gid.replace("-", "_")


def parse_stmt(stmt: str) -> tuple[int, int]:
    m = N_RE.search(stmt or "")
    s = SIZE_RE.search(stmt or "")
    if not m or not s:
        raise RuntimeError("cannot parse mask N / size bound from statement")
    fin = FIN_RE.search(stmt or "")
    if fin and int(fin.group(1)) != 5:
        raise RuntimeError(
            f"only Fin 5 packing is supported, statement has Fin {fin.group(1)}"
        )
    return int(m.group(1)), int(s.group(1))


def kids_expr(k1: int, t: int) -> str:
    return f"allKidsA {k1} {t} (inputs.map BitVec.toNat)"


def dead_expr(k1: int, t: int) -> str:
    return f"deadA {k1} {t}"


def emit_kids(
    k1: int, t: int, nitems: int, prev_unit: str | None
) -> tuple[str, str, str]:
    """Return (lean, ok_theorem_name, last_unit_name)."""
    ok = f"kids_ok_t{t}"
    expr = kids_expr(k1, t)
    dead = dead_expr(k1, t)
    parts: list[str] = []
    if nitems <= CHUNK:
        unit = f"{ok}_w"
        carry = "()" if prev_unit is None else f"{prev_unit}.1"
        parts.append(
            f"{DECIDE_HDR}noncomputable def {unit} : "
            f"{{_u : Unit // ({expr}).all ({dead}) = true}} :=\n"
            f"  ⟨{carry}, by decide +kernel⟩\n"
            f"theorem {ok} : ({expr}).all ({dead}) = true := {unit}.2\n"
        )
        return "\n".join(parts), ok, unit
    sizes: list[tuple[int, int]] = []
    acc = 0
    while acc + CHUNK < nitems:
        sizes.append((acc, CHUNK))
        acc += CHUNK
    last_unit = prev_unit
    for i, (off, take) in enumerate(sizes):
        unit = f"kids_t{t}_c{i}_w"
        thm = f"kids_t{t}_c{i}"
        carry = "()" if last_unit is None else f"{last_unit}.1"
        if off == 0:
            goal = f"(({expr}).take {take}).all ({dead}) = true"
        else:
            goal = f"((({expr}).drop {off}).take {take}).all ({dead}) = true"
        parts.append(
            f"{DECIDE_HDR}noncomputable def {unit} : {{_u : Unit // {goal}}} :=\n"
            f"  ⟨{carry}, by decide +kernel⟩\n"
            f"theorem {thm} : {goal} := {unit}.2\n"
        )
        last_unit = unit
    unit = f"kids_t{t}_cend_w"
    thm_end = f"kids_t{t}_cend"
    carry = "()" if last_unit is None else f"{last_unit}.1"
    goal = f"(({expr}).drop {acc}).all ({dead}) = true"
    parts.append(
        f"{DECIDE_HDR}noncomputable def {unit} : {{_u : Unit // {goal}}} :=\n"
        f"  ⟨{carry}, by decide +kernel⟩\n"
        f"theorem {thm_end} : {goal} := {unit}.2\n"
    )
    rest = thm_end
    for i in range(len(sizes) - 1, 0, -1):
        off_i, take_i = sizes[i]
        j = off_i + take_i
        rest = (
            f"(all_next ({dead}) ({expr}) {off_i} {take_i} {j} rfl "
            f"kids_t{t}_c{i} {rest})"
        )
    n0 = sizes[0][1]
    if len(sizes) == 1:
        tree = f"all_first ({dead}) ({expr}) {n0} kids_t{t}_c0 {thm_end}"
    else:
        tree = f"all_first ({dead}) ({expr}) {n0} kids_t{t}_c0 {rest}"
    parts.append(f"theorem {ok} : ({expr}).all ({dead}) = true :=\n  {tree}\n")
    return "\n".join(parts), ok, unit


def default_stmt(n: int, size: int) -> str:
    return (
        "(¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, "
        "PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ "
        f"{size} ∧ PEqualNP.Represents.Represents "
        f"(fun u v : Fin 5 => ({n} : ℕ).testBit (5 * u.val + v.val)) C))"
    )


def emit_instance(
    gid: str,
    n: int,
    size: int,
    ins: list[int],
    cell_u: list[int],
    cell_v: list[int],
    tmax: int,
    min_c: int,
    kid_lens: list[int],
    stmt: str,
    k1: int,
) -> str:
    mod = short_mod(gid)
    bignats = "\n".join(emit_nat(f"bigNat_{i+3}", ins[i]) for i in range(10))
    parts = [
        bignats,
        "",
        "def inputs : List W := ["
        + ", ".join(f"BitVec.ofNat 256 bigNat_{i}" for i in range(3, 13))
        + "]",
        "",
        emit_list("cellU", cell_u),
        "",
        emit_list("cellV", cell_v),
        "",
        "def uOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)",
        "",
        "def vOf (k : Fin 256) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)",
        "",
        "def graph : Fin 5 → Fin 5 → Bool :=",
        f"  (fun (u : Fin 5) (v : Fin 5) => ({n} : ℕ).testBit (5 * u.val + v.val))",
        "",
        "theorem inputs_nodup : inputs.Nodup := by decide +kernel",
        "",
        "theorem inputs_len : inputs.length = 10 := rfl",
        "",
        "set_option maxRecDepth 32000 in",
        "theorem sample_inputs : ∀ k : Fin 256,",
        "    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by",
        "  decide +kernel",
        "",
        "set_option maxRecDepth 32000 in",
        "theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by",
        "  decide +kernel",
        "",
        "theorem circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)",
        "    (hrep : PEqualNP.Represents.Represents graph C) :",
        "    target ∈ execute C.gates inputs := by",
        "  let w := execute C.gates inputs",
        "  have project (k : Fin 256) : bit k (w.getD C.output zero) = bit k target := by",
        "    rw [← b_read]",
        "    change ((execute C.gates inputs).map (bit k)).getD C.output false = _",
        "    rw [execute_bits _ _ _ (fun g hg => (h g hg).1), sample_inputs k]",
        "    exact (hrep (uOf k) (vOf k)).trans (sample_target k)",
        "  have et : w.getD C.output zero = target := by",
        "    apply BitVec.eq_of_getElem_eq",
        "    intro i hi",
        "    exact project ⟨i, hi⟩",
        "  have rep := get_rep w C.output",
        "  rw [et] at rep",
        "  exact rep.resolve_right (fun hn => hn target_proper)",
        "",
        "theorem refuteA_t (k1 t : ℕ)",
        "    (h0 : t = 0 → (rootsA (k1 + 1) 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)",
        "    (hk : (allKidsA k1 t (inputs.map BitVec.toNat)).all (deadA k1 t) = true)",
        "    (m : ℕ) (hm : m ≤ k1 + 1) (S : Finset W) (hl : Live m t S) (hsub : ∀ a ∈ S, a ∈ inputs) :",
        "    False := by",
        "  classical",
        "  let v := inputs.filter (fun a => decide (a ∈ S))",
        "  have hv_nd : v.Nodup := inputs_nodup.filter _",
        "  have hv_eq : v.toFinset = S := by",
        "    ext a",
        "    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]",
        "    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩",
        "  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs",
        "  have hidx_lt : idx < 1024 := by simpa [inputs_len] using hidx",
        "  have hsz := live_size hl",
        "  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz",
        "  have hcov := live_cover hl hv_eq",
        "  have hroot : v.map BitVec.toNat ∈ rootsA (k1 + 1) t (inputs.map BitVec.toNat) := by",
        "    unfold rootsA",
        "    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩, ?_⟩",
        "    · rw [← pickBitsW_map, ← hvm]",
        "    · rw [Bool.and_eq_true]",
        "      refine ⟨?_, ?_⟩",
        "      · apply Nat.ble_eq_true_of_le",
        "        rw [List.length_map]; omega",
        "      · rw [ncuts_map, hcov, negOneP]",
        "        exact Nat.beq_refl _",
        "  let vs := isortW v",
        "  have hvp : vs.Perm v := isortW_perm v",
        "  have hvs_nd : vs.Nodup := hvp.nodup_iff.mpr hv_nd",
        "  have hvs_eq : vs.toFinset = S := (List.toFinset_eq_of_perm _ _ hvp).trans hv_eq",
        "  have hvs_map : vs.map BitVec.toNat = isort (v.map BitVec.toNat) := isortW_map v",
        "  induction hl using liveCases with",
        "  | stop =>",
        "    have h1 := List.all_eq_true.mp (h0 rfl) _ hroot",
        "    have hv_sing : v = [target] := singleton_list hv_nd hv_eq",
        "    rw [hv_sing] at h1",
        "    simp only [List.map_cons, List.map_nil, nisGoal_target] at h1",
        "    exact absurd h1 (by decide)",
        "  | @unary m' tn U a _ hf tail =>",
        "    obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k1) hvs_nd hvs_eq hf tail",
        "    have hmem_a : (true, cW.map BitVec.toNat) ∈ kidsA k1 (tn + 1) (isort (v.map BitVec.toNat)) := by",
        "      unfold kidsA",
        "      refine List.mem_append_left _ ?_",
        "      rw [if_pos (Nat.zero_lt_succ tn)]",
        "      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩",
        "      simpa [hvs_map] using hmem",
        "    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)",
        "    have hcp := isortW_perm cW",
        "    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp",
        "    have run := noptT_complete k1 m' tn cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl",
        "    rw [isortW_map] at run",
        "    rw [deadA_eq] at hd",
        "    simp [run] at hd",
        "  | @binary m' t U a b op _ _ hab hf tail =>",
        "    obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k1) hvs_nd hab hvs_eq hf tail",
        "    have hmem_a : (false, cW.map BitVec.toNat) ∈ kidsA k1 t (isort (v.map BitVec.toNat)) := by",
        "      unfold kidsA",
        "      refine List.mem_append_right _ ?_",
        "      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩",
        "      simpa [hvs_map] using hmem",
        "    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)",
        "    have hcp := isortW_perm cW",
        "    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp",
        "    have run := noptT_complete k1 m' t cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl",
        "    rw [isortW_map] at run",
        "    rw [deadA_eq] at hd",
        "    simp [run] at hd",
        "",
        "set_option maxHeartbeats 0 in",
        "set_option maxRecDepth 32000 in",
        "theorem min_card_cover :",
        "    ∀ m : Fin 1024,",
        "      Nat.beq (ncuts true (pickBitsN (inputs.map BitVec.toNat) m.val)) M60 = true →",
        f"      {min_c} ≤ (pickBitsN (inputs.map BitVec.toNat) m.val).length := by",
        "  decide +kernel",
        "",
        "theorem live_tmax {m t : ℕ} {S : Finset W} (hl : Live m t S) "
        f"(hm : m ≤ {size})",
        "    (hsub : ∀ a ∈ S, a ∈ inputs) : "
        f"t ≤ {tmax} := by",
        "  classical",
        "  let v := inputs.filter (fun a => decide (a ∈ S))",
        "  have hv_nd : v.Nodup := inputs_nodup.filter _",
        "  have hv_eq : v.toFinset = S := by",
        "    ext a",
        "    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]",
        "    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩",
        "  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs",
        "  have hidx_lt : idx < 1024 := by simpa [inputs_len] using hidx",
        "  have hcov := live_cover_true hl hv_eq",
        "  have hsz := live_size hl",
        "  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz",
        "  have hbeq : Nat.beq (ncuts true (pickBitsN (inputs.map BitVec.toNat) idx)) M60 = true := by",
        "    rw [← pickBitsW_map, ← hvm, ncuts_map, hcov, negOneP]",
        "    exact Nat.beq_refl _",
        "  have hmin := min_card_cover ⟨idx, hidx_lt⟩ hbeq",
        "  rw [← pickBitsW_map, ← hvm, List.length_map] at hmin",
        f"  change {min_c} ≤ v.length at hmin",
        "  omega",
        "",
        "set_option maxRecDepth 32000 in",
        "set_option maxHeartbeats 0 in",
        "theorem roots_ok_0 :",
        f"    (rootsA {size} 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by",
        "  decide +kernel",
        "",
    ]
    prev_unit = None
    ok_names: list[str] = []
    for t, nitems in enumerate(kid_lens):
        block, ok, unit = emit_kids(k1, t, nitems, prev_unit)
        parts.append(block)
        ok_names.append(ok)
        prev_unit = unit
    cases = " ∨ ".join(f"t = {i}" for i in range(tmax + 1))
    rcases = " | ".join(["rfl"] * (tmax + 1))
    refute_lines = []
    for t in range(tmax + 1):
        h0 = "fun _ => roots_ok_0" if t == 0 else "by decide"
        refute_lines.append(
            f"  · exact refuteA_t {k1} {t} ({h0}) {ok_names[t]} m hmk S hlive hsub"
        )
    parts.append(
        "theorem main (C : Circuit) (hlegal : PEqualNP.MetaComplexity.FanInTwo C)\n"
        f"    (hsize : C.size ≤ {size})\n"
        "    (hrep : PEqualNP.Represents.Represents graph C) : False := by\n"
        "  obtain ⟨m, t, S, hm, _, hlive, hsub⟩ := extract C.gates inputs hlegal (circuit_target C hlegal hrep)\n"
        f"  have hmk : m ≤ {size} := hm.trans hsize\n"
        "  have ht : t ≤ "
        f"{tmax} := live_tmax hlive hmk hsub\n"
        f"  have hcases : {cases} := by omega\n"
        f"  rcases hcases with {rcases}\n"
        + "\n".join(refute_lines)
        + "\n"
    )
    parts.append(f"end PEqualNP.Outside.{mod}\n")
    parts.append(
        f"theorem PEqualNP.Outside.{mod} : {stmt} := by\n"
        f"  rintro ⟨C, hlegal, hsize, hrep⟩\n"
        f"  exact PEqualNP.Outside.{mod}.main C hlegal hsize hrep\n"
    )
    return "\n".join(parts)


def forbidden_scan(text: str) -> list[str]:
    hits = []
    if '"' in text:
        hits.append("double quote")
    pat = re.compile(
        r"\b(inductive|sorry|axiom|native_decide|macro|syntax|notation|elab)\b"
    )
    for i, line in enumerate(text.splitlines(), 1):
        m = pat.search(line)
        if m:
            hits.append(f"{i}:{m.group(1)}")
    return hits


def generate(gid: str, n: int, size: int, stmt: str) -> tuple[str, list[str]]:
    t0 = time.time()
    ins, cell_u, cell_v = pack(n)
    min_c = min_cover(ins)
    if min_c == 0:
        raise RuntimeError("no true-cut subset; packing failed")
    tmax = (size + 1) - min_c
    if tmax < 0:
        tmax = 0
    k1 = size - 1
    log = [
        f"mask {n} pop={n.bit_count()} min_cover={min_c} tmax={tmax} size={size} k1={k1}"
    ]
    nopt_t.cache_clear()
    kid_lens = []
    for t in range(tmax + 1):
        t1 = time.time()
        kids = all_kids_a(k1, t, ins)
        kid_lens.append(len(kids))
        dead = sum(
            1
            for is_u, c in kids
            if not nopt_t(t - 1 if is_u else t, k1, tuple(isort(c)))
        )
        if dead != len(kids):
            raise RuntimeError(
                f"search not refuted at t={t}: dead {dead}/{len(kids)}"
            )
        log.append(f"t={t} kids={len(kids)} dead={dead} {time.time()-t1:.2f}s")
    engine = ENGINE_PATH.read_text(encoding="utf-8")
    mod = short_mod(gid)
    engine = engine.replace("L_meta_ENGINE", mod)
    inst = emit_instance(
        gid, n, size, ins, cell_u, cell_v, tmax, min_c, kid_lens, stmt, k1
    )
    text = engine.rstrip() + "\n\n" + inst
    hits = forbidden_scan(text)
    if hits:
        raise RuntimeError("forbidden tokens in emit: " + ", ".join(hits[:8]))
    log.append(f"emit {len(text)} bytes total={time.time()-t0:.2f}s")
    return text, log


def load_n_size_stmt(gid: str, n_cli: int | None, size_cli: int | None) -> tuple[int, int, str]:
    row = pnplib.fetch_desk_row(gid)
    stmt = ""
    if row:
        stmt = (row.get("statement") or "").strip()
    if n_cli is not None and size_cli is not None:
        n, size = n_cli, size_cli
        if not stmt:
            stmt = default_stmt(n, size)
        return n, size, stmt
    if stmt:
        n, size = parse_stmt(stmt)
        return n, size, stmt
    if n_cli is not None:
        return n_cli, size_cli or SIZE_DEFAULT, default_stmt(
            n_cli, size_cli or SIZE_DEFAULT
        )
    raise RuntimeError(f"no desk row and no --n for {gid}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Certify-exclusion prove-file generator")
    ap.add_argument("--id", default="L-meta-61083", help="gap id")
    ap.add_argument("--n", type=int, help="5x5 mask N")
    ap.add_argument("--size", type=int, help="gate cap (default 9)")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if not ENGINE_PATH.is_file():
        print(f"missing engine template {ENGINE_PATH}", file=sys.stderr)
        return 2
    try:
        n, size, stmt = load_n_size_stmt(args.id, args.n, args.size)
        text, log = generate(args.id, n, size, stmt)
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
