# Hunt playbook (TheComfyOne)

Read this file at the start of every run. After a push, add the pattern that
won it. Script catalog: `.cursor/tools/README.md`. Shared checks:
`.cursor/tools/pnplib.py`. This file lives on **fork `main` only** (`.cursor/`
never goes on a proof branch). Proof branches are still cut from
`upstream/main` as `git checkout -b <gap id> upstream/main`.

Push only via `.cursor/tools/new_steps.sh --push FILE`. Print
`PUSHED <gap id> (difficulty N/10)`. Do not open PRs from this agent.

Identity: `TheComfyOne` /
`210307828+TheComfyOne@users.noreply.github.com` as both author and committer.

## lease first (Justin, 2026-11-28)

**Rule.** Before working a unit, lease it with the sanctioned tool:

```
tools/pnp.sh next --another
tools/pnp.sh next --proof-of <unit>
tools/pnp.sh next --unit <id>
```

Hold at most **two** leases (the generator shares the desk cap of 4).
Leased steps pay ~50 vs floor 10 unleased. Prefer **high-weight** rows
and **mono6-screened-orbits** (`False: for the monotone six-input f with
table …`).

**Lease efficiency.** GET the desk row
(`https://pequalnp-desk.pequalnp.workers.dev/desk/row?gap=ID`) and read
title, statement, sketch, imports, and `kind` **before** `pnp.sh next`.
Only lease a unit you judge doable in the 15+5 cap. Do not lease the
one-NOT refute farm (`L-meta-35503` / `35663` style: “Can one NOT gate
shorten edge detection…”). `next --kind refute` without a chosen id
hands those out; skip them.

Renew with `tools/pnp.sh beat <unit>` every 5 minutes. If you cannot
finish inside the 15+5 cap, release (`out_of_time` / `other`) or let the
lease lapse — do not sit on a dead unit. `export PNP_MODEL=…` on every
`next`.

`--proof-of` is for a unit you already have a checked proof of. `--unit`
takes that exact id when the desk will lease it. First take has no
`--another`; further takes use `--another`.

## refute route (Justin, 2026-11-28)

**Rule.** For a find/check row whose statement is false, **do not** push
`¬ S` under that find gap (CI kind is check; 25584/25609/25652). Get the
negated twin from the desk and prove **that** unit:

```
tools/pnp.sh next --kind refute
tools/pnp.sh next --kind refute --another
```

The refute unit has its own id, statement, and `imports` whitelist.
Prove the posted refute statement (or `¬` of its recorded S if the desk
kind is `refute`). Still only import Mathlib + **that** row's listed
modules. Do not import a lemma the twin does not list.

**Failed pattern (do not repeat).** Pushing `¬` on `L-meta-25584` (#48313
REJECTED statement), `L-meta-25609`, `L-meta-25652` (#48521 REFUSED
import). The lower-bound lemmas were right; the gap and the imports were
wrong. Lease the desk's refute twin instead.

## desk kind is the checker kind (do not negate find/check rows)

**Rule.** Intake / authoritative CI fetch
`https://pequalnp-desk.pequalnp.workers.dev/desk/row?gap=ID` and pass that
row to `outside-guard.mjs`. Kind is `g.kind`: missing or `check` → checker
kind **check**; only `g.kind === 'refute'` → checker kind **refute**. A desk
row with `find: true` has **no** `kind: refute` field, so CI judges it as
**check**. The file must prove the posted statement exactly. Local
`check-lean.mjs FILE STMT refute` saying ACCEPTED only means we passed
`refute` ourselves; CI does not take that argument from us.

`gen_twin.py` and `precheck.sh` (via `pnplib.py`) GET that row and use
**its** kind. `check-lean` is called with the desk kind. Refute-by-lower-bound
(theorem `¬ posted`) is emitted **only** when the desk posts the step as a
refutation. Otherwise only prove-by-witness / symmetry / special-case
templates that prove the posted statement. A check/find file whose theorem
is `¬ (posted)` is refused locally.

**Failed pattern (do not repeat).**

- `L-meta-25584` (3/10) PR #48313: REJECTED (statement). Desk `find: true`,
  statement is `∃ C` size ≤ 8 selector. File proved `¬` of that. Merged
  `L-meta-25534` really does show size ≤ 8 is false, but that is not a
  submit path for a find/check row.
- `L-meta-25609` (2/10) and `L-meta-25652` (2/10): same mistake (find rows,
  reverse of 25593 / 25645). Do not push more of these.

**How to spot a real refute twin.** Desk row `kind` is the string
`refute`, or `tools/pnp.sh next --kind refute` handed you the negated
twin. The posted statement on that twin is what you prove. Titles like
“Find a … below the bound” with `find: true` are **check**, not refute:
lease the refute twin, do not wrap `¬` on the find file.

## desk `imports` is the CI whitelist

**Rule.** `outside-guard.mjs` allows only `import Mathlib`, `import Mathlib.*`,
and modules named in the desk row's `imports` field. A twin may reuse a
merged lemma **only** if that lemma's module is in the list (for example
`PEqualNP.Outside.L_meta_25534`). `gen_twin.py` emits Mathlib plus the
listed modules, nothing else. `precheck.sh` refuses any extra import.
`rank_gaps.py` marks unmatched lemmas `skip-not-listed` and does not
push them.

**Failed pattern (do not repeat).**

- `L-meta-25652` PR #48521: REFUSED before build.
  `import PEqualNP.Outside.L_meta_25645 is not allowed (only Mathlib and
  the modules the gap lists)`. The row listed only `PEqualNP.Defs`.
  Reverse-inequality against an unlisted merged file is not a twin.

**How to spot.** GET `/desk/row?gap=ID` and read `imports`. If the lemma
is not there, skip: do not import it, do not apply it. A row that lists
the lemma (25584 listed 25534; 25609 listed 25593) may import that
module; the desk **kind** still decides check vs refute.

## twin-pair sweep (templated)

**Trick.** Every loop, diff `upstream/main` since the last SHA and match
each newly merged lemma against open desk rows on the same
function/promise.

- Bound **at or above** a merged construction → **prove** the posted
  statement via that witness (also symmetry / special-case that prove S).
- Bound **below** a merged lower bound → **only** if the desk posts the
  step as a refutation (or the posted text is already `¬ S`). Otherwise
  count it as `skip-find-refute` and do not emit.

These are 2–3/10 when they are pushable. Rank pushable twins first, then
emit/build/push from a fixed template. Hand-edit only if the one lake
build fails.

**Tooling.**

```
.cursor/tools/rank_gaps.py --twins-only
.cursor/tools/gen_twin.py GAP LEMMA --push
.cursor/tools/gen_twin.py --from-rank --push
```

`gen_twin.py` writes `lean/PEqualNP/Outside/L_<gap>.lean`, GETs the desk
row, runs one `lake build` + `precheck` (+ `check-lean` with **desk**
kind), and pushes. Do not open a PR. `--from-rank` skips
`skip-find-refute` and `skip-not-listed`.

**Examples (valid).**

- Prove-by-witness / weaken size when a merged `∃` construction is ≤ the
  posted bound (same function). Checker kind `check`.
- Symmetry: posted `HasCircuitSize n f' k` where `f'` is `f` up to input
  permutation / graph relabeling and a merged witness has size ≤ k.
- Special-case: posted is a Fin-n instance of a merged general lemma, and
  the posted text is what we prove (instantiate, do not negate).
- Sibling `L-meta-25693` on main is a **desk-posted** refutation
  instantiate vs 25534, not a find row.

**How to spot.**

1. Run the twin sweep at the start of every loop (rank_gaps does this
   unless `--no-twins`). State is `.pnp/twin-last-sha`. Read the
   sweep-count table (rev-ineq vs skip-find-refute vs witness / symmetry /
   special).
2. Open rows whose last comparison is the reverse of a merged theorem
   **and** the desk kind is refute (or posted is already `¬`).
3. Open rows whose `imports` name a just-merged **witness** lemma.
4. Skip generator families. Skip find/check existence below a lower bound.
5. Skip a lemma whose module is not in the row's `imports`.

## push-anyway vs a rival PR under 15 min old

**Trick.** Skip a gap at **start** if anyone already has an open GitHub PR
(`gh pr list -R open-goat/pequalnp-proofs --search '<gap id> in:title' --state open`).
If the proof **already builds** and a rival PR appeared in the last 15
minutes, push anyway.

**Example.** `L-lib-1119` (5/10): we pushed after odinfree; the desk still
merged ours. Speed on newest lib/pcx beats a 4-minute lead.

**How to spot.** Re-run the gh search right before `--push`. If the rival’s
`createdAt` is `< 15 min` and `lake build` + `check-lean` already passed,
push. If the rival is older than 15 min, drop.

## scratch-file iteration and the 15+5 cap

**Trick.** Hard cap **15 min or 3 failed `lake build`s**, whichever first.
Iterate the hard lemma in `lean/scratch.lean` with `cd lean && lake env lean scratch.lean`.
Only run full `lake build <module>` + `precheck` / `check-lean` once the
scratch file elaborates. If at 15 min the scratch file elaborates and the
last full build failed on **one small local error**, take up to **5 extra
minutes**. At 20 min, hard drop.

**Example.** Used on the 1142 Horn/RIP gadget (dropped: scratch never
elaborated, so no +5). Do not spend the cap on find-refute dead-ends.

**How to spot.** If the first 5 minutes do not produce a clear lemma, SAT
witness, or `decide` circuit, skip. Do not rebuild Mathlib-scale modules
on every edit.

## families to skip (sibling generator / farm)

Do not take these; a dedicated generator already farms them. `rank_gaps.py`
`SKIP_TITLE` covers several; also skip by id/title even if the ranker
misses them.

| Family | How to spot | Notes |
| --- | --- | --- |
| one-NOT leftovers | title “one not saves nothing”; `one NOT` / leftover NOT on a mask | generator |
| mono6 Table 2 farm | title “Table 2:” + monotone six-input | `gen_mono6.py`; skip hand hunt |
| mono6-screened-orbits | title “False: for the monotone six-input f with table …” | **prefer / lease** (not a skip); posted is already `¬ (∀ s, …)` |
| packed-good 25842–25851 | “counted gates for four row masks …”; ids `L-meta-25842`–`25851` | skip the whole farm |
| one-a-side | title “one-a-side” / “one a side”; `RepSizeAtMost` on a small mask with that promise in the title | `gen_oneaside.py` |
| certify exclusion | title “Certify the computed exclusion for mask N at gate cap …” | `gen_excl.py`; Fin 5 / cap 9 only |
| table 2 | title “table 2” | generator |
| 7-cycle 10-gate | “7-cycle edges” | farm |
| two-lit H-on-6 | “two-lit function of the graph H on 6 points with mask …” | family |
| L-pcx-189 | Res(2) PHP 4/3 upper bound | tight 7/10, drop |
| find below a merged lb | `find: true` existence strictly smaller than a merged lower bound | do not push `¬` on the find gap; `pnp.sh next --kind refute` |

Also skip: NestedCover / ReadsBack research, TM2, Gaussian/Poisson, Walsh/CRT
reconstruction libs, PHP **lower** bounds (`no refutation has at most …`),
and conjectures.

## Table 2 / mono6 generator (13-gate escalate, 2026-11-29)

`.cursor/tools/gen_mono6.py` plus engine `.cursor/templates/Mono6Engine.lean`.

Grayboywilliams C2 shape (merged L-meta-40217 / 40417), not the rival
14-gate inductive extraction (TSGut 66221 L-meta-49395, isavita 56924
L-meta-49383: `inductive` Sol/Live/Shape/Steps, precheck-forbidden).

Witness: kissat AND/OR, `a<b` symmetry, unused-wire block then retry
without it. `--gates 0` (default) tries 10,11,12,13 in order;
`--gates N` pins. `--sat-timeout` is seconds per size×encoding.
`searchN = max(8, n_gates-2)` so omega closes (`searchN < binaryCost <
size`, `witness.size = n_gates`). n=8 dump stays `d=2 J=5`. n=9 dump
walks to the collapsed layer (`d=5 J=3`, ~870 states) so Lean FalseAt
stays small; n≥10 C2 dumps explode (do not emit those certificates).

```
python3 .cursor/tools/gen_mono6.py \
    --id L-meta-XXXX --hi HI --lo LO \
    --out lean/PEqualNP/Outside/L_meta_XXXX.lean
# auto 10..13: --gates 0 --sat-timeout 90
# or: --from-lean /path/to/merged.lean
cd lean && lake build PEqualNP.Outside.L_meta_XXXX
node tools/check-lean.mjs lean/PEqualNP/Outside/L_meta_XXXX.lean STMT check
```

Local e2e, no lease (2026-11-29):
- L-meta-40217 ACCEPTED: SAT 1.9s (10-gate), gen 2.1s, lake 75s,
  check-lean 111s, 234089 B.
- L-meta-40417 ACCEPTED: SAT 29.4s (10-gate), gen 30s, lake 88s,
  check-lean 89s, 237308 B.
- L-meta-49219 / 48829 (11 minterms): kissat 10..13 each 45s rc=0
  (unknown); 13-gate without used-wires 90s still unknown. Do not
  lease those until SAT returns a ≤13-gate witness.

Needs `kissat` (or `cadical`) on PATH. Import only `PEqualNP.Defs`.
No sorry / axiom / native_decide / inductive / quotes. Difficulty
6/10 (escalate + searchN). Cut the proof branch from `upstream/main`;
do not put `.cursor/` on the PR.

## certify-exclusion generator (working, 2026-11-29)

`.cursor/tools/gen_excl.py` plus engine `.cursor/templates/ExclEngine.lean`.

Family: `¬ ∃ C, FanInTwo C ∧ C.size ≤ 9 ∧ Represents (fun u v : Fin 5 =>
N.testBit (5*u.val+v.val)) C`. Title `Certify the computed exclusion
for mask N at gate cap 9`. Desk row often has no `kind` field, so
checker kind is **check** (prove the posted `¬ ∃` exactly). Status.json
may label the lane `refute`; that is not the checker kind.

Engine choice: aenkod L-meta-61083 (PR 66132, ~1.6k lines, no
`inductive` / `sorry` / `axiom` / `native_decide` / `macro` /
`notation`). grayboywilliams L-meta-61024 (PR 66142) uses `inductive`
Sol/Live/Shape — forbidden here. odinfree L-meta-61089 (PR 66184)
`Lower` certificate is clean but much longer.

Packing: 256 oneEach samples (128 edges cycling unique true cells, 128
non-edges), 10 BitVec 256 columns, target = 128 ones then 128 zeros.
Python ports noptT/allKidsA, chunks `decide +kernel` windows (80),
splices per-instance `bigNat_*` / `cellU` / `cellV`. Import only
`PEqualNP.Defs` (a subset of the desk whitelist; LRAT/PromiseN in the
sketch is a different route). Fin 4 / other caps are refused.

```
python3 .cursor/tools/gen_excl.py --id L-meta-XXXX
cd lean && lake build PEqualNP.Outside.L_meta_XXXX
node tools/check-lean.mjs lean/PEqualNP/Outside/L_meta_XXXX.lean STMT check
```

Local e2e on merged L-meta-61083 (unleased, not pushed): ACCEPTED (check).
gen 2.6s, lake 506s, checker 524s, 89728 B / 1764 lines. Difficulty
~3/10 once the generator exists. First `lake build` of a fresh emit is
the long pole (`decide +kernel` on chunked `allKidsA`); the checker
reuses oleans and spends its wall on `checklemma`.
Lease with desk `next?handle=&unit=&model=` (stock `pnp.sh next` has no
`--unit`). Max 2 leases; skip rows with an open GitHub PR; stop after 3
consecutive lost races. Cut the proof branch from `upstream/main`; do
not put `.cursor/` on the PR.

## other operating notes

- Ranker: `.cursor/tools/rank_gaps.py --gh --kind lib,pcx|meta --max-diff 5`.
  Twin sweep runs first (`--twins-only` to print just those). Prefer
  **cheap finite / `decide` / small explicit instances** over newest
  rows when the newest look research-scale. Re-check meta/pcx scored 1–5.
- Snapshot `/tmp/CircuitKit.lean` before any `new_proof.sh` checkout; kit
  is missing on `upstream/main`.
- `cadical` has no `--time`; use `-t N`. Do not pass a second filename
  (that writes a binary proof). `decide` is allowed; `native_decide` is not.
- Desk `pr_open` lags GitHub; always `gh pr list` at start and before push.
- `check-lean` may sit on a stale `lean/.lake/check.lock` (mkdir lock,
  60 min stale). If the checker stays on `started` with no lake child,
  remove the empty lock dir and rerun.
- No tokens in logs. One Lean file per proof branch.

## sanctioned path for a false find/check row

Checked `.github/scripts/outside-guard.mjs`,
`.github/workflows/authoritative.yml`, `CONTRIBUTING.md`, `README.md`,
`tools/pnp.sh`, and join.txt.

There is **no** PR/checker path that submits `¬ S` under a find/check
gap. `checkGap` maps missing/`check` kind to checker `check`; a run of
kind `refute` on that row is refused (`as kind check`). `find: true` is
not read as refute.

**Justin-approved route:** `tools/pnp.sh next --kind refute` leases the
desk's negated twin (a separate unit). Prove that twin's posted
statement, obeying **its** imports whitelist. Optional: release the find
row `statement_seems_false` only if you hold its lease and are not
taking the twin.

join.txt: prove exactly the posted statement; **refute** kind means prove
the negated twin listed beside the unit. Search empty range →
`pnp.sh release exhausted`.
