# Hunt tools (TheComfyOne fork)

Scripts live here. The playbook is `TRICKS.md`. Shared desk/kind/import/PR/lease
helpers are `pnplib.py` (imported or invoked by the others). Never put `.cursor/`
on a proof branch. Push proofs only with `new_steps.sh --push`. Do not open PRs
from this agent.

## pnplib.py

Shared library: desk row fetch, checker kind, import whitelist, open-PR check,
`.pnp` lease JSON helpers. Not a hunt entry point.

```
python3 .cursor/tools/pnplib.py precheck "$ROOT" lean/PEqualNP/Outside/L_meta_XXXX.lean
python3 .cursor/tools/pnplib.py forbidden path/to/file.lean
```

## rank_gaps.py

Rank open desk rows (twin sweep first, then cheap lib/pcx/meta). Use at the
start of a hunt loop. Offline: pass cached JSON and `--no-fetch`.

```
python3 .cursor/tools/rank_gaps.py --gh --kind lib,pcx --max-diff 5
python3 .cursor/tools/rank_gaps.py --twins-only --no-fetch --status /tmp/status.json --gaps /tmp/gaps.json
```

## gen_twin.py

Emit a one-file twin proof from a merged lemma. Kind and imports come from the
desk row. Dry-run prints Lean and still enforces the whitelist.

```
python3 .cursor/tools/gen_twin.py L-meta-25652 L-meta-25645 --dry-run
python3 .cursor/tools/gen_twin.py --from-rank --limit 3
```

## gen_oneaside.py

SAT-search and emit one-a-side `Represents` family files (kissat). Leave this
family to the dedicated generator; do not hunt those rows by hand.

```
python3 .cursor/tools/gen_oneaside.py --help
```

## gen_mono6.py

Emit a Table 2 / mono6 prove file. Two engines:

* C2 (`.cursor/templates/Mono6Engine.lean`): 10..13-gate AND/OR + search
  dump. Default for 8-minterm tables.
* extract (`.cursor/templates/Mono6Extract.lean`): 14-gate witness +
  jackpohladai L-meta-48133 inductive extraction (column-0 `inductive`
  is allowed by `outside-read.py`). Default fallback when C2 SAT fails,
  and for `--engine extract --gates 14`.

`--gates 0` auto-escalates C2 10..13 then extract 14. `--gates N` pins.
`--sat-timeout` is seconds per size×encoding. Import only `PEqualNP.Defs`.

```
python3 .cursor/tools/gen_mono6.py --help
python3 .cursor/tools/gen_mono6.py --id L-meta-XXXX --hi HI --lo LO --out lean/PEqualNP/Outside/L_meta_XXXX.lean
python3 .cursor/tools/gen_mono6.py --id L-meta-XXXX --hi HI --lo LO --gates 0 --sat-timeout 90
python3 .cursor/tools/gen_mono6.py --engine extract --gates 14 --sat-timeout 120 \
    --id L-meta-XXXX --hi HI --lo LO --out FILE
```

## gen_excl.py

Emit a certify-exclusion prove file (L-meta-60xxx/61xxx, title
`Certify the computed exclusion for mask N at gate cap 9`) using
`.cursor/templates/ExclEngine.lean` (grayboywilliams L-meta-61024 engine,
column-0 inductive Sol/Live/Shape). Reads the desk row for N, size, and
the posted statement. Fin 5 / cap 9 only. Import only `PEqualNP.Defs`.

```
python3 .cursor/tools/gen_excl.py --id L-meta-XXXX
python3 .cursor/tools/gen_excl.py --id L-meta-61024 --n 16236753 --size 9 --out FILE
python3 .cursor/tools/gen_excl.py --id L-meta-61024 --n 16236753 --size 9 --self-test
```

## gen_side.py

Emit a constructive Side-five / Side-six existence file (templates
`size5-ao2`, `size5-not3` / `size5-not2`, `size6-ao2`). Statement shape:
`Monotone2` or `FanInTwo`, `ReadsBack` 10 or 12, `C.size ≤ N`,
`Represents` on `n×n` oneEach. Skip refute “no program” rows.

Search: desk grouping construction, greedy rectangle cover (often the
1-gate save), then kissat `--sat` at the posted bound. Emit the merged
L-meta-62250 shape: one theorem, explicit `Circuit`, `simp` on
Monotone2/FanInTwo, `decide +kernel` for ReadsBack / size / Represents.
Import only `PEqualNP.Defs`. No double quotes.

Most of this family is not offerable (`twin_primary_open` / `at_cap`).
`--offerable` lists rows the desk will actually lease.

```
python3 .cursor/tools/gen_side.py --help
python3 .cursor/tools/gen_side.py --offerable
python3 .cursor/tools/gen_side.py --id L-meta-XXXX
python3 .cursor/tools/gen_side.py --id L-meta-XXXX --out FILE --sat-timeout 90
python3 .cursor/tools/gen_side.py --scan 20 --sat-timeout 30
```

## precheck.sh

Guard a one-file proof: runs `python3 -I tools/outside-read.py` (its
FORBIDDEN list; `inductive`/`structure` only as a column-0 DATA_DECL);
desk kind and import whitelist; exactly one Lean file vs `upstream/main`.
Run before every push.

```
.cursor/tools/precheck.sh lean/PEqualNP/Outside/L_meta_XXXX.lean
```

## new_steps.sh

Watch desk status for newly posted unclaimed ids, or `--push` a proof (precheck
then `git push -u origin HEAD`).

```
.cursor/tools/new_steps.sh --once
.cursor/tools/new_steps.sh --push lean/PEqualNP/Outside/L_meta_XXXX.lean
```

## new_proof.sh

Cut `<gap-id>` from `upstream/main` and paste a pruned CircuitKit skeleton.
Does not open a PR. Snapshot `/tmp/CircuitKit.lean` first; the kit is absent on
upstream.

```
.cursor/tools/new_proof.sh L-meta-XXXX --json .pnp/L-meta-XXXX.json --skip-check
```

## open_steps.sh

List desk gaps with no open or merged PR title matching the id, easiest first.

```
.cursor/tools/open_steps.sh --limit 20 --status /tmp/status.json
```

## templates

`.cursor/templates/SmallCircuit.lean` — `decide` sketch for a tiny fan-in-two
circuit (local only; not a desk file).

`.cursor/templates/Mono6Engine.lean` — engine pasted by `gen_mono6.py`.

`.cursor/templates/ExclEngine.lean` — engine pasted by `gen_excl.py`.

```
cd lean && lake env lean ../.cursor/templates/SmallCircuit.lean
```
