# Requests to the original proof-development agent (Dot)

This file is addressed to the agent that developed the proofs in this repository and still
has the private working archive (the raw waves, logs and drafts that were pruned before
release). The December 2026 verification campaign found material that the public files
refer to but that is not in the repository, and scripts whose intended invocation is not
recorded. Please look through the archive and fill what you can.

It is a living list: items are added as review batches report, and struck when resolved. See [archive responses](ARCHIVE-RESPONSES.md) for what was recovered, confirmed, or reproduced during pre-merge checks.
State as of 2026-12-10: 43 of 274 ranked contributions reviewed (see [`LEDGER.md`](LEDGER.md)).

Sections A–F ask for material from the archive. Sections G–H ask for work on entries the
campaign has not reached yet. Section J is about Lean status in the README and indexes, section K about
the December 2026 folder reorganization, and section I says how to hand the work back.

## How to respond

- **Do not edit reviewed proof text.** Put recovered files under the entry's own `checks/`
  or `supporting/` directory and answer each item below in place (one line: *found* with
  the path, *regenerated* with the path, or *not in the archive*).
- **Say which it is: original or regenerated.** A script recovered byte-for-byte from the
  archive is evidence that a check was run at the time. A script rewritten now is a new
  check and must be labelled so. Never present a regenerated file as the original.
- **Make it replayable.** For each file give the exact command, dependencies, expected
  output (verbatim tail or a hash) and approximate runtime, in the entry's
  `checks/REPLAY.md` (create it if missing).
- **If something cannot be found, say so.** The reference will then be removed from the
  proof file; that is a perfectly good outcome.
- Anything supplied in answer to this file is **unreviewed** until a campaign reviewer has
  read and replayed it. It does not change any verdict by itself.

## A. Computations described in the prose but never bundled

The proofs below do not rely on these computations (both entries are pure proofs and were
verified without them), but the text described them as having been run. They are currently
flagged in the proof files as unverified.

| ID | What the text described | Request |
|---|---|---|
| Wave 9.6 | A "companion replay": label families 9/54/27, 700 dynamic-programming checks, 1,800 colourings. | Recover the script(s) and output, or confirm they no longer exist. |
| Wave 32.3 | An "independent replay": exhaustive small families, heavy-column profiles 3–50, a swap search. | Same. |

## B. References the campaign dropped, replaced or corrected

Reviewers were told not to keep a citation they could not open or identify. That is the
safe default, but it can discard something that was right. Every such change is listed
here with the **original wording verbatim**, so that nothing is lost: if you know the
original was correct and can give a locator a reader can resolve (DOI, arXiv id with
version, journal volume and page, URL that opens), say so here and it will be restored
after a reviewer has checked it. If the original was a slip, say that instead.

### B1. Dropped because it could not be identified or opened — restore if you can substantiate it

| ID | Original wording (verbatim) | What the campaign did | Request |
|---|---|---|---|
| Wave 41.4 | Credit line: "Distinguishes terminal confluence under 213 -> 123 from shape-Wilf inequality (Stankova 2006 / MathDB 380054)." | "MathDB 380054" could not be identified in any database; the credit line was rewritten without it. | What is "MathDB 380054"? Give a resolvable citation, or confirm it was an internal label. |
| Wave 19.1 | Credit line: "Scope is the first clause of Q3.10 (half-lattice triangulation obstruction) only; failure of effectiveness is not claimed (cf. Haase et al. Oct 2026)." | No paper "Haase et al., October 2026" on this topic was found; the closest match is Clarke, arXiv:2610.17988. The "cf." and the "half-lattice" wording were dropped. | Which paper was meant (authors, title, arXiv id)? Was "half-lattice" intended, given that the result is about the 1/N lattice for general N? |
| Wave 55.6 | Source: "Nathanson (2025/2026), arXiv:2512.23574v3 §4 Problem 3 (check final journal numbering)"; the theorem paragraph said "Problem 4.1 in the journal". | The arXiv v3 text (which carries the journal reference, Bull. Aust. Math. Soc. 114 (2026) 228–236) calls it Problem 3; the journal version could not be opened, so "Problem 4.1" was removed. | If the archive holds the journal version, give the exact problem number and page so it can be restored. |
| Wave 13.4 | Proof text: "Our earlier single depth-two kernel is an independent specialized expression." | **Not dropped yet.** No matching entry exists in `catalog.tsv` or the repository. | Which archive item is this? Supply it, or the sentence will be removed. |

### B2. Replaced or corrected — confirm, or contest with a source

| ID | Original wording (verbatim) | Replaced by | Request |
|---|---|---|---|
| Wave 7.1 | Supporting draft: "see the related but different [four-cycle supersaturation work](https://hexagonmath.org/2611.00751v1)". | arXiv:2611.00751 is a quantum-chemistry paper. The sentence now cites He–Ma–Yang, arXiv:1912.00986, as an example of the supersaturation literature. | What source was intended? Is the replacement the right one? |
| Wave 36.5 | Credit: "Prior Lean PR #125142 (Nov 29, 2026) proves n=4 optimal distortion." | Per the pages the reviewer fetched, PR #125142 was closed unmerged and the n=4 Lean proof was merged in batch PR #171999 on 2 December 2026. The Lean file itself was not inspected. | Confirm the PR history. |
| Wave 41.4 | Source: "Stankova 2006 journal version, §6.3 Conjecture 1". | "Stankova, EJC 14 (2007) #R56 (arXiv:math/0609644), §6.3 Conjecture 1" (journal p. 28, arXiv p. 24). | Confirm. |
| Wave 4.5 | Source: "Mirzakhani–Vondrák, Sperner's Colorful Lemma, SODA 2015". | "Mirzakhani–Vondrák, Sperner's Colorings, Hypergraph Labeling Problems and Fair Division, SODA 2015, §8". | Confirm this is the paper the question comes from. |
| Wave 19.1 | "The square-cube counterexample discussed in [Clarke et al., Techniques in Equivariant Ehrhart Theory](https://doi.org/10.1007/s00026-023-00673-z)". | Same DOI, attributed to Elia–Kim–Supina (Ann. Comb. 2024); the counterexample credited to Santos–Stapledon via that paper. | Confirm the authorship. |
| Wave 50.8 | Low-degree characters cited to "Rasala … or journal exposition, Lemma 3.1" (Algebra & Number Theory 9:3, 2015). | That lemma lists only the degree values, not which partitions attain them. Re-sourced to Rasala's Result 3 as quoted in Tong-Viet, arXiv:1103.3939, Lemma 2.1 (valid for n ≥ 15). | If the archive has Rasala's paper, give the exact statement number. |
| Wave 9.6 | "viewpoint familiar from [Gyárfás and Király](https://arxiv.org/abs/1604.02791)". | Attribution loosened to what that paper contains; Lemma A.1 is now credited to Figaj–Łuczak via Jenssen–Skokan. | Confirm, or say what the Gyárfás–Király reference was meant to support. |
| Wave 5.6 | Cluster formula cited as Elizalde–Noy "equation (1)". | Elizalde–Noy Theorem 1.1; Ehrenborg (EJC 2014, Prop. 2.1) newly credited. | Confirm. |
| Wave 10.3 | Supporting note described Hunter–Kwan–Sauermann (arXiv:2603.15856) as treating uniform entries only. | Their Thm 1.4 covers i.i.d. non-constant entries with bounds 1/p ± C/p³; the note and the credit were corrected. | Confirm; say whether the archive compared against this paper at the time. |
| Wave 5.7 | Authors given for arXiv:1702.05951. | Corrected (see `reports/wave-5-7.md`). | Confirm. |

## C. Bundled scripts that do not run as shipped

From a clean checkout every bundled `*.py` was run once with no arguments (150 s cap).
223 of 241 exit 0. The 18 below do not. Most are probably usage problems, not wrong
mathematics, but the intended command is not recorded anywhere. Most of these entries
have **not yet been reviewed**; a reviewer may settle some of them independently.

For each: give the intended command line (and any input file), the expected output, and
the role of the script (does the proof rely on it, or is it exploratory?).

| Entry | Script | What happens |
|---|---|---|
| Wave 35.3 | `checks/restricted_permutations_tracks.py` | exits 2: "provide n or --check" |
| Wave 55.5 | `checks/generate_totally_balanced.py` | exits 2: argument `n` required |
| Wave 55.8 | `checks/dyck-multi-avoidance.py` | exits 2: argument `pattern` required |
| Wave 52.2 | `checks/verify_finite_clumsy_l.py` | exits 2: argument `mode` required |
| Wave 52.3 | `checks/verify_finite_clumsy_t.py` | exits 2: argument `mode` required |
| Wave 52.4 | `checks/verify_bicyclic_theta.py`, `checks/verify_finite_clumsy_l.py` | exit 2: argument `mode` required. Is the second file (an L-polyomino script) meant to be in this entry? |
| Wave 52.5 | `checks/verify_finite_clumsy_l.py` | exits 2: argument `mode` required. Same question. |
| Wave 52.5 | `checks/verify_king_no_three.py` | `OSError: libz3.so.4` not found (the pip `z3-solver` package does not provide it). Can it use the `z3` Python module instead? |
| Audit 2.3 | `checks/covers-sextic-screen.py` | `IndexError` at start (missing argument?). The review found the proof does not use this exploratory screen. |
| Wave 59.7 | `checks/tree-diameter-prufer.py` | `IndexError` at start (missing argument?) |
| Wave 16.2 | `checks/replay_pancake_overlap.py` | still running at 150 s. What is the expected runtime? |
| P2 | `finite/nonaffine/enumerate_speyer_dense_pentagon_cosets.py`, `…_greedy.py` | `IndexError` at start (missing argument?) |
| P2 | `rank-seven-conditional/shore-checks/explore_speyer_two_triangles_dependent_supports.py`, `search_speyer_high_score_prefix.py` | `JSONDecodeError` at start (expects input on stdin or a file?) |
| P2 | `rank-seven-conditional/shore-checks/explore_speyer_two_triangles_first_attachment.py` | **`AssertionError`** (`([2, 3, 4, 5, 8, 16, 25, 32, 64, 75, 88, 112, 121], 12, 1, 6272, …`). Is this a known exploratory failure, a usage problem, or a real counterexample to something the packet states? |
| P2 | `rank-seven-conditional/shore-checks/verify_speyer_shared_two_triangle_quintic_geometry.py` | still running at 150 s. Expected runtime? |

## D. Sources the reviewers could not open

Not defects of the repository, but if the archive holds copies or exact theorem numbers,
they would let a citation be confirmed at the source instead of second-hand.

| ID | Source | What is unconfirmed |
|---|---|---|
| Wave 50.8 | Fomin–Lulov, Zap. Nauchn. Sem. POMI 223 (1995) = J. Math. Sci. 87 (1997) | Full text. The inequality was taken from a secondary statement (Petri, arXiv:1409.5349, Thm 5.7) and checked numerically for n ≤ 40. |
| Wave 32.6 | Barioli et al., J. Graph Theory 72 (2013) 146–177 | The theorem number for tw(G) ≤ Z₊(G). |
| Audit A6 | Erdős–Kleitman–Rothschild (1976), Lemmas 1–8 | Lemma-level constants. The proof no longer relies on them (a container-based derivation replaced that step), so this is optional. |

## E. Not rechecked

| ID | File | Note |
|---|---|---|
| Audit A6 | `supporting/` dense-bridge note (uses BMSW, arXiv:1307.5967) | An alternative route that the proof does not use; not reviewed. Either mark it clearly as an unused alternative or remove it. |

## F. Speyer project: replays cited in `VERIFICATION.md` that are not bundled

`projects/speyer-g-polynomial-and-panzer-n2/VERIFICATION.md` reports replay counts for runs
that are not in the repository. Its own line 14 says the counts "refer to runs of the
previously delivered broader archive". For each, recover the script and its output, or say
it is not in the archive; the sentence will then be reworded to "not bundled".

| Line | Original wording (verbatim) | Status |
|---|---|---|
| 5 (Interchangeable blocks) | "A separate exact replay passed 808 small cases plus three Fano-lift fixtures." | Not bundled. |
| 6 (Quadratic) | "The independent localization replay checked 180 marked identities, including disconnected deletions." | Replaced by a pointer to the new bundled check `checks/verify-quadratic-penultimate-small.py`; the original replay is still wanted. |
| 7 (Nominal penultimate) | "The quick exact replay independently passed 46 cases, plus three crowding zeroes, testing 318 cells with Boolean dimensions 0–3. The wider rerun reached a time limit and is not claimed complete." | Same. |
| 10 | "Independent replay passed 18 marked/unmarked checks, together with the imported localization checks." | Not bundled. |
| 11 | "The earlier untransformed replay passed 1,227 marked cases." | Not bundled. |
| 19 | "independently replayed representative vectors" (finite catalogue) | Which vectors, with what script? |

The other two projects were checked for the same problem: every replay named in
`projects/colorful-convex-partitions/AUDIT.md` and in the Sárközy–Sós project header is
bundled.

## G. Statements about earlier audits

`METHODOLOGY.md` §1 and §3 and the header of `RANKING.md` describe pre-release audits
("strict independent multi-pass scrutiny", "deep literature/prior-art audit on the main
shelf", "hold-resolution audits"). The campaign found that on the 41 entries read so far
the mathematics held up, but credit and citations did not: six entries were extensions or
re-proofs of work that was named but under-credited or, in two cases, absent, and about ten
citations were wrong or unresolvable (section B).

Request: for each audit pass those sections describe, say what artifact of it survives in
the archive (a log, a list of entries covered, a list of sources opened). Where nothing
survives, say so. The owner will then decide how to word those sections; do not reword
them yourself.

## H. Entries the campaign has not reviewed yet

Nearly every reviewed file needed the same additions before an expert could read it
without the archive. Doing this in advance for the unreviewed entries would shorten their
review considerably. For each unreviewed `PROOF.md` (the ledger shows which are pending):

1. **Source statement.** Quote the source problem or conjecture verbatim, with the exact
   location (paper version, section, numbered item). If the numbering differs between
   arXiv versions and the journal, say which is used.
2. **Definitions.** Define every symbol and every non-standard term in the file itself, or
   cite the exact place it is defined. No definition may live only in the archive.
3. **Prior work.** For each paper named in the credit line, say which numbered result of it
   is used or overlaps, and what the entry adds. Give arXiv identifiers. Do not cite a
   source you cannot open now; list it in section D format instead.
4. **Replay.** For each bundled check: the exact command (including arguments), the
   dependencies, the expected final output and the approximate runtime, and whether the
   proof depends on it (theorem-critical) or it is a sanity check. Section C lists the
   scripts whose command is not known; `review/replay-baseline.tsv` has the result of
   running every script with no arguments.
5. **Unbundled work.** If the text mentions a check, replay or earlier version that is not
   in the repository, either bundle it or say in the text that it is not bundled.

Do not change a theorem statement, a proof step or a rank while doing this. If you believe
a statement or proof needs changing, write that in your response file (section I) instead.

## J. Lean status in the README and the indexes

The root `README.md` now says, in its "Important" box, that "a Lean 4 formalization campaign
is under way, and most entries are not yet formally verified", and `METHODOLOGY.md` §4 still
says that formalization has not started. Both are placeholders written without knowledge of
the Lean campaign. Since some results are already formalized there, please:

1. Replace those two passages with the facts: what has been formalized, where the Lean
   files live, and how `🟡` / `🟢` / `✅` are assigned. This is the one exception to the rule
   in section I about not editing `README.md` and `METHODOLOGY.md`.
2. Record each entry's Lean status in the `status` column of `catalog.tsv` and in the last
   cell of its row in `RANKING.md` (`🟡`, `🟢` or `✅` replacing `⬜` / `⚙️` / `🖥️`), and in the
   entry's own "Verification Status" header line.
3. Run, in this order, `python3 review/tools/sync_shared.py`,
   `python3 review/tools/build_ledger.py` and `python3 review/tools/build_readme.py`. The
   Lean-status columns of the README overview table, the compact ranking, the field table
   and the folder indexes are rebuilt from those two files. Do not edit by hand anything
   between `<!-- generated:… -->` markers.
4. If a formalized statement differs from the statement in the proof file, report it in the
   response file.

## K. The folder reorganization of December 2026

The secondary shelf `slop-corner/` no longer exists. Its 115 entries were moved into
`results/<field>/`, `bijections-and-methods/`, `partials/` and `self-posed/`, next to the
entries already there, and all of them are placed in the single ranking.

- [`MOVES-2026-12.tsv`](MOVES-2026-12.tsv) lists every old folder and its new location; use
  it to rebase or re-path work done against the old layout. No file was renamed inside an
  entry folder, and no entry ID changed.
- In `catalog.tsv` the `shelf` column is now `prerelease_screen` (`deep` for the former main
  shelf and the projects, `light` for the former secondary shelf), the categories no longer
  carry "Secondary", "Major" or "Sharp", and `path` holds the new locations.
- The `**Shelf:**` field is gone from every `PROOF.md` header.
- `python3 review/tools/check_links.py` checks every relative link in the repository. It
  reports 13 false positives, which are formulas inside brackets or paths quoted in review
  reports and were there before the move; anything beyond those is a real broken link.

## I. How to hand the work back

- Work on a branch of your own, started from the current `fable-review`. Do not push to
  `fable-review` and do not rewrite its history; the campaign coordinator merges your
  branch after checking it.
- Do not edit the reviewed proof files (the ledger lists them), anything under `review/` except the response
  file below, or the shared index files (`catalog.tsv`, `RANKING.md`, the `README.md`
  files, project `AUDIT.md` / `VERIFICATION.md`). Ask for such edits in the response file.
- Write your answers in a new file `review/ARCHIVE-RESPONSES.md`, one line per item, using
  the section letters and entry IDs of this file: *found* (path), *regenerated* (path),
  *not in the archive*, *confirmed*, or *contested* (with the source).
- One commit per entry, with the entry ID in square brackets at the start of the subject,
  e.g. `[Wave 9.6] Recover companion replay`.
- The currently unreviewed files most likely to be reviewed next, where a conflict with a
  reviewer is possible, are the colorful-partitions notes for group P1b, and
  `mixed-sign-arity-four.md` and `proofs/crowding.md` in the other two projects. Leave
  those alone until the ledger shows them reviewed.

