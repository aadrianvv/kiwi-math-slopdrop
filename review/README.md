# Literature assessments and proof reports

**✓ in the ranking means a novelty assessment is available.** It opens the prior-work section of an original report or a result-specific [literature note](PRIOR-WORK.md#leading-results-and-related-work). Reviews can identify overlap, a narrower contribution or uncertain priority. A dash means no assessment is linked.

**Status** records the proof method and [Lean verification](../formalization/SCOPES.md). Only ✅ denotes full Lean coverage of the ranked statement. The [ledger](LEDGER.md) separately preserves the original campaign’s proof verdicts. Those AI reports describe what the reviewers checked and do not constitute peer review.

- [Literature check on the top 20 and 22 related results](PRIOR-WORK.md#leading-results-and-related-work) — comparisons, qualifications and search limits.
- [Linked assessments with unresolved priority](INCUMBENT-HOLDS.md) — both mathematical proofs checked; exact priority remains unresolved.
- [`LEDGER.md`](LEDGER.md) — one row per ranked result except explicitly unreviewed drafts: verdict, scope change, prior-work class,
  replay status, and the evidence report.
- [`reports/`](reports/) — the evidence, one file per result ID.
- [`second-reads/`](second-reads/) — three additional independent reads made early in the
  campaign (Wave 36.4, Audit A6, Audit B10). Second reads were then discontinued; these are
  linked from the ledger as extra evidence.
- [`notes/`](notes/) — partial reads that ended without a verdict; they do not count in the
  ledger.
- [`RANKING-CHANGES.md`](RANKING-CHANGES.md) — every rank the campaign moved, with reasons.
- [`ZENODO-OVERLAPS.md`](ZENODO-OVERLAPS.md) — entries whose theorem is also stated in one author's
  Zenodo preprints of 30 November to 10 December 2026 (candidates from abstracts).
- [`ARCHIVE-REQUESTS.md`](ARCHIVE-REQUESTS.md) — material the original proof-development
  agent is asked to supply: unbundled replays, dropped or replaced references, scripts
  that do not run as shipped.
- [`computation-roles.tsv`](computation-roles.tsv) — for the original entries with bundled code, whether
  the proof depends on the computation (🖥️) or the code is a check the proof does not
  need (⚙️), and whether that comes from a review report or from a light reading.
- [Additional computation roles](../integration/computation-roles.tsv) and [replay results](replay-additions.tsv) cover the imported programs. The latter records an execution check, with no mathematical verdict.
- [`MOVES-2026-12.tsv`](MOVES-2026-12.tsv) — old and new location of the 115 entries moved out
  of the former `slop-corner/` shelf. [`tools/check_links.py`](tools/check_links.py) checks
  every relative link.
- [`replay-baseline.tsv`](replay-baseline.tsv) — exit code, runtime and last output line of
  every bundled Python check run with no arguments from a clean checkout of the
  pre-campaign tree (223 of 241 exit 0; the 18 others are listed in `ARCHIVE-REQUESTS.md`
  §C). Exit 0 means the script ran, not that a claim is verified. Regenerate with
  [`tools/replay_all.sh`](tools/replay_all.sh).
- [`tools/build_ledger.py`](tools/build_ledger.py) — regenerates `LEDGER.md` from the report
  headers.
- [`tools/sync_shared.py`](tools/sync_shared.py) and [`tools/build_readme.py`](tools/build_readme.py)
  — apply the reviewers' requested edits and status icons to the catalog, ranking and
  READMEs, and rebuild the generated parts of the READMEs (overview table, compact ranking,
  field table and review status in the root README; rank order in the folder indexes). After integrating a batch, run
  `sync_shared.py` and `check_links.py`. The sync command rebuilds both the ledger and the indexes. Use the stable id in [ranking.tsv](../integration/ranking.tsv) for new reports. Resolve scope changes before publishing a proof verdict. For literature-only assessments, add a result row to PRIOR-WORK.md with its novelty anchor, public ID and manuscript link, following the existing examples. Rebuild the indexes and ledger. The original campaign reports remain unchanged.

## What the original proof reports check

1. **Statement and scope.** The theorem is restated with all quantifiers and compared with
   the question in the source (conventions, indexing, edge cases) and, where a Lean
   formalization exists, with the Lean theorem. The reviewer decides whether what is
   established is the *exact* statement or a narrower one.
2. **Correctness.** How deep the read of the mathematics goes depends on what Lean already
   covers, and each report records it as its `correctness_basis`:
   - `full read` — every line of the proof was read and the displayed identities, constants
     and small cases recomputed. The first 43 reviews (December 2026) were all of this kind.
   - `Lean` — the ranked claim is fully verified in Lean (`✅`); the proof text was not re-read
     line by line.
   - `Lean + read` — Lean covers part of the claim (`🟡`, `🟢`); the rest was read.
   - `targeted read` — no Lean coverage: the steps where errors are likeliest (analytic and
     probabilistic estimates, limit arguments, external theorems used as black boxes,
     computations the proof depends on, edge cases) were checked in full, and the rest of
     the argument was read for coherence.
3. **Prior work.** The exact statement and method are compared with the closest papers,
   preprints, MathOverflow threads and OEIS entries. Each cited external result is opened
   and checked to say what the proof uses. The contribution is classified as one of
   `KNOWN-RESULT`, `PARALLEL-WORK`, `ALTERNATIVE-PROOF`, `NEW-EXTENSION`, `NO-EARLIER-MATCH`
   (a negative search result, never a priority certificate). `PARALLEL-WORK` is used when the
   same result is in another work made public between 2 December 2026 and this collection's
   public release (10 December 2026, 07:26 UTC); such an entry carries an "Independent
   overlapping work" notice in its proof file, in the repository owner's wording. A work made
   public after the release is cited as a later record and does not change the classification.
4. **Reproducibility.** Any computation the proof relies on is checked for case coverage
   and for testing the stated claim, then replayed from a clean checkout. Computations are
   labelled `THEOREM-CRITICAL` (the proof needs them) or `SANITY-ONLY` (they only test it).
   Missing commands, dependencies and expected outputs are added.

## Verdict vocabulary

| Field | Values |
|---|---|
| `verdict` | `VERIFIED` (only expository edits were needed) · `VERIFIED-AFTER-REPAIR` (a gap or error was found and repaired; statement unchanged) · `SCOPE-CHANGED` (the argument proves a narrower or different statement; theorem restated) · `GAP-OPEN` (an unresolved gap remains and is marked in the proof) · `REFUTED` (the main claim is false or the proof is not repairable as stated) |
| `correctness_basis` | `full read` · `Lean` · `Lean + read` · `targeted read` (see above; reports without the field are `full read`) |
| `prior_work` | `KNOWN-RESULT` · `PARALLEL-WORK` · `ALTERNATIVE-PROOF` · `NEW-EXTENSION` · `NO-EARLIER-MATCH` |
| `replay` | `PASS` · `PASS-AFTER-FIX` · `ADDED-PASS` (new replay written in this campaign and passing) · `FAIL` · `NONE-NEEDED` · `NOT-RUN` (with reason) |
| `computation_role` | `THEOREM-CRITICAL` · `SANITY-ONLY` · `MIXED` · `NONE` |

Unresolved gaps are marked in the proof text itself with a block beginning
`> **⚠ OPEN GAP (verification campaign):**`.

## Conventions added to each proof file

- A self-contained **statement** with every symbol defined (a specialist should not need
  another file to know what is being proved).
- A **Prior work and what is new** section with precise citations.
- A **Reproducibility** section (or `checks/REPLAY.md`): role of the computation, exact
  commands, dependencies, expected output, approximate runtime.
- A header line `> **Verification campaign (2026-12):** <verdict> — <report link>`.

## Replay environment used by the campaign

Linux x86-64, Python 3.13 with `sympy 1.14`, `numpy 2.5`, `scipy 1.18`, `mpmath 1.3`,
`networkx`, `z3-solver 5.5` (`pip install -r review/requirements.txt`), `g++` (C++17),
Node.js 22.
