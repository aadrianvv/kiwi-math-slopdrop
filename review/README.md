# Mathematical verification campaign (December 2026)

This directory is the ledger of a line-by-line verification campaign over every ranked
entry of this repository ([`RANKING.md`](../RANKING.md), 274 contributions), carried out on
the branch `fable-review` before any Lean 4 formalization. Reviews were done by independent
AI reviewer agents under a human-set brief and a coordinating agent; **an AI review is not
peer review**, and a `VERIFIED` verdict below means "an independent line-by-line read found
no remaining gap", nothing stronger.

- [`LEDGER.md`](LEDGER.md) — one row per result: verdict, scope change, prior-work class,
  replay status, the evidence report, and the commits that touched the result.
- [`reports/`](reports/) — first-read evidence, one file per result ID.
- [`second-reads/`](second-reads/) — second-read reports: Band 1, plus every entry
  whose first read repaired mathematics, changed scope, left a gap or was verified only
  at medium confidence.
- [`notes/`](notes/) — partial reads that ended without a verdict; they do not count in the
  ledger.
- [`RANKING-CHANGES.md`](RANKING-CHANGES.md) — every rank the campaign moved, with reasons.
- [`ARCHIVE-REQUESTS.md`](ARCHIVE-REQUESTS.md) — material the original proof-development
  agent is asked to supply: unbundled replays, dropped or replaced references, scripts
  that do not run as shipped.
- [`computation-roles.tsv`](computation-roles.tsv) — for every entry with bundled code, whether
  the proof depends on the computation (🖥️) or the code is a check the proof does not
  need (⚙️), and whether that comes from a review report or from a light reading.
- [`MOVES-2026-12.tsv`](MOVES-2026-12.tsv) — old and new location of the 115 entries moved out
  of the former `slop-corner/` shelf. [`tools/check_links.py`](tools/check_links.py) checks
  every relative link.
- [`replay-baseline.tsv`](replay-baseline.tsv) — exit code, runtime and last output line of
  every bundled Python check run with no arguments from a clean checkout of the
  pre-campaign tree (223 of 241 exit 0; the 18 others are listed in `ARCHIVE-REQUESTS.md`
  §C). Exit 0 means the script ran, not that a claim is verified. Regenerate with
  [`tools/replay_all.sh`](tools/replay_all.sh).
- [`tools/build_ledger.py`](tools/build_ledger.py) — regenerates `LEDGER.md` from the report
  headers and `git log`.
- [`tools/sync_shared.py`](tools/sync_shared.py) and [`tools/build_readme.py`](tools/build_readme.py)
  — apply the reviewers' requested edits and status icons to the catalog, ranking and
  READMEs, and rebuild the generated parts of the READMEs (overview table, compact ranking,
  field table and review status in the root README; rank order in the folder indexes). After integrating a batch run, in order:
  `sync_shared.py`, `build_ledger.py`, `build_readme.py`.

## What each review checks

1. **Correctness and scope.** The proof is read line by line: definitions, hypotheses, edge
   cases (small parameters, degenerate objects, boundary indices), and every cited lemma.
   The reviewer decides whether the argument proves the *exact* statement or a narrower one,
   and records dependencies shared with other entries.
2. **Prior work.** The exact statement and method are compared with the closest papers,
   preprints, MathOverflow threads, OEIS entries and public proof repositories. Each cited
   external result is opened and checked to say what the proof uses. The contribution is
   classified as one of `KNOWN-RESULT`, `ALTERNATIVE-PROOF`, `NEW-EXTENSION`,
   `NO-EARLIER-MATCH` (a negative search result, never a priority certificate).
3. **Reproducibility.** Any computation the proof relies on is checked for case coverage
   and for testing the stated claim, then replayed from a clean checkout. Computations are
   labelled `THEOREM-CRITICAL` (the proof needs them) or `SANITY-ONLY` (they only test it).
   Missing inputs, commands, dependencies and expected outputs are added.

## Verdict vocabulary

| Field | Values |
|---|---|
| `verdict` | `VERIFIED` (only expository edits were needed) · `VERIFIED-AFTER-REPAIR` (a gap or error was found and repaired; statement unchanged) · `SCOPE-CHANGED` (the argument proves a narrower or different statement; theorem restated) · `GAP-OPEN` (an unresolved gap remains and is marked in the proof) · `REFUTED` (the main claim is false or the proof is not repairable as stated) |
| `prior_work` | `KNOWN-RESULT` · `ALTERNATIVE-PROOF` · `NEW-EXTENSION` · `NO-EARLIER-MATCH` |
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
