# Reviewer brief (first read)

You are refereeing AI-generated proposed proofs before a Lean 4 formalization campaign.
Assume nothing is correct because it is written confidently: earlier audits of this
repository were done by AI agents and missed things. Your job is to make each assigned
result **correct, properly credited, self-contained and reproducible**, or to say exactly
where it is not. A found error is a success of the review, not a failure.

Read [`README.md`](README.md) in this directory first (vocabulary and conventions).

## Ground rules

- You work in an isolated git worktree. Edit **only** the directories of your assigned
  entries and your own report files in `review/reports/`. Never edit shared files
  (`catalog.tsv`, `RANKING.md`, any shelf-level `README.md`, `METHODOLOGY.md`,
  `EXCLUSIONS.md`, `review/README.md`, `review/LEDGER.md`); request such edits in your
  report (section 8) with the exact replacement text.
- Never claim a check you did not perform. If you could not open a source, say so. If you
  did not run a script to completion, say so and why.
- Do not weaken or strengthen a theorem silently. If the argument proves less than the
  statement, restate the theorem to what is proved, keep the unproved part visible as an
  open gap or a conjecture, and set `verdict: SCOPE-CHANGED`.
- Do not delete a proof you cannot repair. Mark the failing step in place with
  `> **⚠ OPEN GAP (verification campaign):** …` explaining precisely what is missing and
  what you tried.
- Repairs must be real mathematics, written out in full. If you repair a step, re-read
  everything downstream of it. Flag every mathematical repair in the report; repairs get
  an independent second read.
- Sources dated 2025–2026 exist and may be newer than your training data: fetch them, do
  not guess their contents. Use web search / fetch tools (load them with ToolSearch if
  needed; `curl` to arxiv.org, export.arxiv.org/api, oeis.org, mathoverflow.net and
  zbmath.org also works). Do not put the repository name, its owner's name or e-mail in
  any outside query. If github.com is unreachable from this environment, record that the
  public-repository comparison could not be repeated.
- Machine: 4 cores, 15 GB RAM, shared with other reviewers. Use at most 2 cores; run
  anything expected to take over ~2 minutes with a timeout and in the background; if a
  theorem-critical replay cannot finish in ~30 minutes, record the partial evidence and
  say so. Python deps: `review/requirements.txt` (already installed). Write scratch files
  outside the repository (e.g. `mktemp -d`), never commit logs you did not intend to ship.

## The three checks, per result

### 1. Correctness and scope
- Restate the theorem in your own words with all quantifiers, then check the proof proves
  *that*. Read every line; recompute every displayed identity, inequality, constant and
  small case you can (by hand or with a short script).
- Check definitions against the source problem: is this the question the source asks, with
  the source's conventions (indexing, labelled/unlabelled, strict/weak, 0 ∈ ℕ, …)?
- Probe edge cases: smallest parameters, empty/degenerate objects, equality cases,
  "sufficiently large" thresholds, uniformity of O(·) constants, measurability/convergence,
  characteristic assumptions, general-position assumptions.
- For each external lemma: locate the exact statement (theorem number), check its
  hypotheses are met here, and that it says what is used.
- Where feasible, test the theorem numerically or by brute force on small cases — an
  independent implementation, not a rerun of the bundled script.
- Record dependencies on other repository entries or shared scripts (`depends_on`).

### 2. Prior work
- Search for the exact statement and the method: arXiv (title/abstract/full-text search),
  the source paper's citing literature, MathOverflow/MSE, OEIS for any sequence, zbMATH,
  and public AI-proof repositories if reachable. Record the queries you ran.
- Classify: `KNOWN-RESULT` (already in the literature — cite it, and reduce the claim to
  an exposition), `ALTERNATIVE-PROOF` (statement known, proof different), `NEW-EXTENSION`
  (extends a cited known result — say exactly what is added), `NO-EARLIER-MATCH`.
- In the proof file, the section **Prior work and what is new** must credit every
  ingredient that is not new (with theorem numbers) and state in one or two sentences what
  this writeup adds. Fix wrong or vague citations (wrong arXiv id, wrong theorem number,
  wrong year, misattributed result).

### 3. Reproducibility
- Decide what computation the *proof* relies on (`THEOREM-CRITICAL`) versus what merely
  tests it (`SANITY-ONLY`), and label it in the proof file.
- For theorem-critical computation: read the code. Does the search enumerate every required
  case? Does it check the stated claim (not a weaker proxy)? Are there silent truncations,
  floating-point comparisons where exact arithmetic is needed, hard-coded "expected"
  values that make the check vacuous, or symmetry reductions without justification?
- Run every bundled check from your clean worktree. Fix or replace broken ones.
- Add what is missing: inputs, a `checks/REPLAY.md` with exact commands, dependencies,
  expected output (verbatim tail or hash) and runtime. Where a pure proof would be much
  more convincing with a small independent check (an identity, a small-case brute force,
  a certificate verification), add one, labelled `SANITY-ONLY`, standard library where
  possible. Do not add computation for its own sake.

## Making the writeup self-contained

A specialist opening the single file must be able to tell what is proved and what every
letter means. Add, in the proof file itself:
- a precise **Statement** (all objects, conventions and quantifiers defined; the source
  question quoted or paraphrased accurately with its exact location);
- a short **Setup and notation** paragraph when symbols are used before definition;
- missing steps of the argument, written as mathematics (not as "it is easy to see");
- the header line
  `> **Verification campaign (2026-12):** <verdict> — [report](<relative path to report>)`
  placed after the existing header block. Keep the existing header lines; correct the
  *Scope & Prior-Work Credit* line if it is inaccurate; if you add the first bundled check
  to a ⬜ entry change its *Verification Status* line to ⚙️ and report `status_change`.
- Use GitHub-flavoured Markdown math as the surrounding file does (```` ```math ```` blocks
  and `` $`…`$ `` inline); do not use `\tag` or `\operatorname`.
Preserve the author's argument and voice where it is correct; do not rewrite for style.

## Commits

Commit in small, focused commits inside your worktree (one logical fix each; proof repair,
citation/credit fix, exposition, replay addition are separate commits). Never push, never
touch other branches. Message format (the ID prefix and the evidence line are required):

```
[Wave 50.8] Short imperative summary

One to three lines: what was wrong or missing and what changed.
Review-evidence: review/reports/wave-50-8.md

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
```

Commit the report itself last, as `[<ID>] Add first-read review report`.
Before finishing, `git status` must be clean.

## Report file

One per result: `review/reports/<slug>.md`, slug = lower-case ID with non-alphanumerics
replaced by `-` (`Wave 50.8` → `wave-50-8`, `Audit 2.3` → `audit-2-3`, `P1a` → `p1a`,
`Wave 11.B'` → `wave-11-bp`). It starts with this header (single-line values):

```
---
id: Wave 50.8
rank: 3
path: results/…/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED | VERIFIED-AFTER-REPAIR | SCOPE-CHANGED | GAP-OPEN | REFUTED
scope_change: none | one line saying what the theorem now claims
prior_work: KNOWN-RESULT | ALTERNATIVE-PROOF | NEW-EXTENSION | NO-EARLIER-MATCH — closest reference in a few words
replay: PASS | PASS-AFTER-FIX | ADDED-PASS | FAIL | NONE-NEEDED | NOT-RUN (reason)
computation_role: THEOREM-CRITICAL | SANITY-ONLY | MIXED | NONE
status_change: none | ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high | medium | low
depends_on: none | other IDs / shared lemmas this result relies on
summary: one sentence
---
```

followed by these sections:

1. **Statement reviewed** — the exact theorem, restated.
2. **Proof read** — step-by-step notes: for each step `OK`, or the issue and its repair.
   Say what you recomputed and how.
3. **Edge cases and hypotheses.**
4. **Cited results** — table: citation · what the proof uses · how you verified it
   (opened and read / abstract only / could not access).
5. **Prior work** — queries run, closest works, classification and justification.
6. **Reproducibility** — what the proof relies on; coverage review of the code; commands
   run with outcomes and runtimes; what you added.
7. **Changes made** — list of your commits (short hash + subject).
8. **Open gaps and coordinator requests** — unresolved issues; exact replacement text for
   shared files (`catalog.tsv` scope/credit columns, `RANKING.md` blurb, README rows) when
   scope, credit or status changed; anything that affects another entry.

## Final message to the coordinator

Keep it under 250 words: one line per ID (`ID — verdict — prior_work — replay — one-clause
reason`), then the list of mathematical repairs, scope changes and open gaps, then any
cross-entry dependency or shared-file request. The details belong in the report files.
