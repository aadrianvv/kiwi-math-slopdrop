# Requests to the original proof-development team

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
| Wave 35.3 | `checks/restricted_permutations_tracks.py` | **Resolved by the review (12 Dec 2026):** run with `--check`; the command is now in the proof file. |
| Wave 55.5 | `checks/generate_totally_balanced.py` | exits 2: argument `n` required. **Resolved by the review:** run `python3 checks/generate_totally_balanced.py <n>` (documented in PROOF.md). |
| Wave 55.8 | `checks/dyck-multi-avoidance.py` | exits 2: argument `pattern` required |
| Wave 52.2 | `checks/verify_finite_clumsy_l.py` | **Resolved by the review (12 Dec 2026):** the mode argument is documented in the proof file, and the loader now falls back to the `libz3.so` of the pip `z3` module. |
| Wave 52.3 | `checks/verify_finite_clumsy_t.py` | **Resolved by the review (12 Dec 2026):** as for Wave 52.2. |
| Wave 52.4 | `checks/verify_bicyclic_theta.py`, `checks/verify_finite_clumsy_l.py` | **Resolved by the review (12 Dec 2026):** the script takes a mode (`upper`, `I` or `II`), now documented in the proof file; the second file is the helper it loads. The review also made its loader fall back to the `libz3.so` of the pip `z3` module. |
| Wave 52.5 | `checks/verify_finite_clumsy_l.py` | exits 2: argument `mode` required. Same question. |
| Wave 52.5 | `checks/verify_king_no_three.py` | `OSError: libz3.so.4` not found (the pip `z3-solver` package does not provide it). Can it use the `z3` Python module instead? The loader fallback added to Wave 52.4's helper may fix this one too; not tried. |
| Audit 2.3 | `checks/covers-sextic-screen.py` | `IndexError` at start (missing argument?). The review found the proof does not use this exploratory screen. |
| Wave 59.7 | `checks/tree-diameter-prufer.py` | `IndexError` at start (missing argument?). **Resolved by the review:** run `python3 checks/tree-diameter-prufer.py 6` (documented in `checks/REPLAY.md`). |
| Wave 16.2 | `checks/replay_pancake_overlap.py` | still running at 150 s. What is the expected runtime? |
| P2 | `finite/nonaffine/enumerate_speyer_dense_pentagon_cosets.py`, `…_greedy.py` | `IndexError` at start (missing argument?). **Resolved by the review:** the scripts need a lower bound and an output directory (`… 35 OUTDIR`), now documented in the nonaffine note and `finite/REPLAY.md`. |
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
| 5 (Interchangeable blocks) | "A separate exact replay passed 808 small cases plus three Fano-lift fixtures." | Replaced by a pointer to the new bundled check `checks/verify-clone-terminal-flat-small.py`; the original replays are still wanted. |
| 6 (Quadratic) | "The independent localization replay checked 180 marked identities, including disconnected deletions." | Replaced by a pointer to the new bundled check `checks/verify-quadratic-penultimate-small.py`; the original replay is still wanted. |
| 7 (Nominal penultimate) | "The quick exact replay independently passed 46 cases, plus three crowding zeroes, testing 318 cells with Boolean dimensions 0–3. The wider rerun reached a time limit and is not claimed complete." | Same. |
| 10 | "Independent replay passed 18 marked/unmarked checks, together with the imported localization checks." | Replaced by a pointer to the new bundled check `checks/verify-clone-terminal-flat-small.py`; the original replays are still wanted. |
| 11 | "The earlier untransformed replay passed 1,227 marked cases." | Replaced by a pointer to the new bundled check `checks/verify-clone-terminal-flat-small.py`; the original replays are still wanted. |
| 19 | "independently replayed representative vectors" (finite catalogue) | Answered by the review (12 Dec 2026): the vectors are named in `finite/AUDIT.md`; the evaluator script is not bundled; the review reproduced them with the bundled scorers and cross-checked the scorer against localization (`finite/REPLAY.md`). |
| `structured-short-circuit/README.md` | "Fresh exact replays passed the 12 paving-deletion cubic examples in ranks four through six, the 56 live circuit-hyperplane fixtures (24 with disconnected restriction after contraction), and the structural rank-table checks of the uniform-core, nullity-two and laminar examples." | Not bundled. |
| Peeling note (`structured-short-circuit/`) | `verify_spanning_short_circuit_triangle.py` | Not bundled. |
| `structured-interfaces/README.md` | The six `shore-checks/…` scripts it lists | Not bundled; the links are broken. |
| `rank-six/rank-six-audit-map.md` §5 | "all 500 GF(3) ordinary rank-four kernel pencil fixtures … another 500 GF(3) independent 3+3 seed/growth comparisons … exact enumeration of 5,000 rank-two three-group optional-slot models" | No script bundled. |
| `balanced/AUDIT.md` ("Exact support and limitations") | "four dense-cut fixtures (nested series, invalid closure, signed saturated direct sum, atomic boundary), the dense-core multiplier script (7,658 configurations) and the two-bases receiver-cell replay" | No script bundled. |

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

## L. Found in the second phase of the review (from 11 December 2026)

Items the reviewers could not settle from the repository or from the open web.

| Entry | What is needed |
|---|---|
| Wave 51.6 | The "Prior and scope" section cites an "attached uniformity-three computation" that is not bundled. Supply it, or confirm the sentence should go. |
| Wave 59.2 | The proof mentions a forward-difference check that is not bundled. Low priority: Lean covers the claim. |
| Wave 36.1 | The credit line says a prior Lean proof in `open-math-agents` covers a dimension-3 rank-stratum support. GitHub is unreachable from the review environment, so this was not re-checked; give the repository path or commit. |
| Wave 38.1, Wave 27.8 | Parallel-work notices "FlareZ123/sniper, Dec 8 2026". Not inspectable from the review environment; give a link or commit so the dates can be confirmed. |
| Audit A4 | The entry credited a "Wave 52", which does not exist anywhere in the repository. What was it, and is anything from it needed here? |
| Wave 47.3 | Credits "Left to Solve PR 73183" (Lean-checked negative answer, 2026-11-29). The project page was opened; the pull request itself is on GitHub and could not be. |
| Audit D7 | The entry pointed to a "Wave42.7" (strongly Rayleigh / determinant-squared weighted results), which does not exist in the repository; the pointer was removed. What was it? |
| Wave 37.1 | The proof cited an "included rational replay" that was not bundled; the review added `checks/inertia_replay.py` in its place. Supply the original if it exists, and the source of the "39-element" description of the Left to Solve counterexample (PR 91025, not inspectable from here). |
| Wave 16.2 | **Date needed.** The full classification is Theorems 4–5 of Blanco et al. II (arXiv:2612.09987, 6 Dec 2026). When was this entry's proof first written? Give the archive timestamp or commit, so that the entry can be described as independent or not. A credit to "Kolin Huang" could not be traced to any source and was removed; say what it referred to. |
| Wave 53.1 | **Date needed.** The same reduction and joint cycle polynomial are in He (Zenodo 24797658, 3 Dec 2026). When was this entry first written? Also: the "separate literal C++ replay at n = 5" (AABB, AABAB) is described but not bundled. |
| Wave 55.8 | The source's multi-pattern open question (Discrete Math. 321 (2014), concluding problems) could not be opened; confirm its wording. |
| Wave 50.3 | The numerical discovery scripts `probe-rank-eight.py` and `contract-rank-eight.py` (original path `Screens/SOS/`) are referenced but not bundled; not needed for the proof. `formalization/replay/wave50_3.py` needs the certificate path as an argument; document the command. |
| Wave 36.6 | Vidar–Manalang 2017 (DLSU proceedings, CENSER-III-041) could not be opened (HTTP 403). Someone with access should confirm it contains no finite-group sphere counts. |
| Wave 43.8 | The Barnes–Savage link was dead and is replaced by the paper's DOI. Original wording: `[Barnes–Savage](https://eliza.csc.ncsu.edu/papers/Barnes-Savage-Count-EJC-1995.pdf)`. Nothing needed unless a different paper was meant. |
| Wave 40.3 | The finite test for 8 ≤ n < 80, which the proof depends on, existed only as inline text; the review bundled it as `checks/check_arithmetic_pair_circulants.py`. If the original script survives, supply it. |
| Wave 15.3 | **Date needed.** The same theorem is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24799219 (3 Dec 2026), by a closely parallel construction. Supply the archive timestamp of this entry's first draft; without it the text cannot say "independent". |
| Wave 11.C | The count and its proof are Gao–Kitaev (EJC 2019), Thm 2.5, which the source (Yap–Wehlau–Zaguia) cites. Was that paper seen when the entry was drafted? |
| Wave 41.1 | Two scripts described in the proof are not bundled: the subset-DP check (d = 1, 2, 3; n ≤ 18) and the one-succession mixed-moment check (orders 4–9). |
| Wave 57.5 | The open-math-agents Lean credit (29–30 Nov 2026) could not be traced from the review environment (GitHub unreachable). Supply the PR link. |
| Wave 37.3 | Left to Solve calls the m = 3 statement C(3) = ζ(2)/2 a known result but names no source, and the review could not trace one. If the archive has a reference, supply it for the credit line. |
| Wave 26.2 | The text cited a finite check that was not bundled; the review added `checks/` with a new one. If the original script survives, supply it. |
| Wave 13.7 | Two corrections for confirmation: the description of what Ulas proved (maximum for t > 2, minimum for 0 < t ≤ 2) and the authorship of arXiv:2511.03847 (Altizio, not "Dilcher et al."). |
| P3f | The grouped-count checks quoted in `mixed-sign-composite-graded-fillers.md` are not bundled: 116 admissible choices (32 with e > t); 46 choices with 2 ≤ p ≤ 7, 2 ≤ t ≤ 17; 790 choices in the no-progression version. The review's replacement check does not cover the progression family. |
| Wave 58.3 | The theorem-critical lower-bound replay must be run as `icosahedron-pencil-lower-bound-replay.py 2` (about 20 s); without the argument it does not perform the exclusion. Document the command next to the script. |
| Wave 43.6 | The source, MathOverflow 515045, now returns 404. Supply the question text as captured when the entry was drafted. |
| Wave 47.7 | Left to Solve PR 30498 (the earlier refutation credited here) could not be opened from the review environment; confirm it covers the denominator-two triangle at every period. |
| Wave 33.1 | **Date needed.** Both directions of Conjecture 32 are refuted in T. Newton, Zenodo 10.5281/zenodo.24876832 (5 Dec 2026). Supply the archive timestamp of this entry's first draft. Any other entry on Archer–Laudone's Conjectures 22, 28–31 or Question 33 should be checked against that note and against He's records 25033302 and 25064062. |
| Wave 41.6 | **Date needed.** The same formula is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.25030142 (created 10 Dec 2026). Supply the archive timestamp of this entry's first draft (also requested in section M). |
| Wave 43.5 | **Unsupported clause removed.** The catalog, ranking and folder index said "linear-density log-count within O_epsilon(n) of the universal upper bound". No version of the proof file states or proves this, and the file's error term at k = n/100 is of order n², not O(n). The clause was dropped and the entry's verdict is `SCOPE-CHANGED`. If the archive holds a proof of a linear-density statement, supply it as a separate file for review; otherwise confirm the removal. |
| Wave 28.6 | For d = 1 the upper bound is a special case of Henrion–Safey El Din, arXiv:2609.20544, Thm 1 (September 2026), now credited. Confirm or contest. |
| Wave 46.6 | The fixed-shape theorem, the avoider equation and its dependence on the shape size only are Wang–Huang, arXiv:2507.16730 (2025), which the file did not cite before. Confirm or contest. |
| Wave 13.2 | The proof describes a replay of the bijection for n ≤ 7 that is not bundled. Supply it if it exists. |
| Wave 34.8 | The same 3×5 witness pair and negative answer are in Z. He, Zenodo 10.5281/zenodo.25030476 (created 10 Dec 2026, 03:23 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 26.6 | The same criterion, algorithm and certificates are in Z. He, Zenodo 10.5281/zenodo.25029815 (created 10 Dec 2026, 02:26 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. The review also corrected a DOI and the authors of two citations; confirm. |
| Wave 54.3 | The source of Problem 5.1 could not be opened by the review. Confirm that the problem is about path grids with at least three factors, with the definition the entry uses. |
| Wave 41.3 | The supporting minimum-order companion is the source's own Thm 2.7 / Cor. 2.9 and is now credited as such; confirm or contest. |
| Wave 55.4 | The source is now given as MathOverflow 475104 (2024), where the question is asked, and "congruent" is dropped from the scope line: the proof does not use congruence. The statement is asserted without proof in Deza–Shtogrin (1999), so the entry is an alternative proof. Confirm or contest. |
| Wave 46.4 | The generic minimum and maximum are already computed exactly by a program on OEIS A354702 (13 Nov 2026), now credited. Confirm or contest. |
| Wave 49.6 | The Left to Solve pull-request link could not be opened from the review environment. |
| Wave 10.1 | The same question is answered by an equivalent formula in Z. He, Zenodo 10.5281/zenodo.24859268 (created 5 Dec 2026, 10:13 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 58.2 | The two-sided theorem follows from Tague's September 2026 theorem (Zenodo 10.5281/zenodo.23018085) by a pendant-vertex reduction, which the review wrote into the proof file; rank 179 → 246. Confirm or contest. |
| Wave 54.5 | The citation "Smirnov, *Deletion and palette size in the domatic number game*, §6" could not be located anywhere (arXiv, Zenodo, web); it is still in the file. Supply a link, or confirm it should go. The union parity lemmas the entry rests on are English–Swan, arXiv:2603.13522 (March 2026), now credited. |
| Wave 17.3 | The credit to "the Omega Institute's later tracked induced-host double-star and odd-cycle results" could not be traced and was removed; the original sentence is quoted in the review report. Supply a source to have it restored. |
| Wave 16.3 | **Proof step repaired.** The reduction cited Marx (ESA 2005) "Theorem 2"; it is Theorem 3, and it is stated for open unit-diameter disks. The review added the rescaling to closed radius-1 disks that the reduction needs. Confirm. |
| Wave 50.4 | **Unsupported clause removed.** The header and catalog claimed Conjecture 4 (finiteness at each fixed k) from a "companion finiteness note" that is not in the repository or its history; `checks/check-binary-clustered-trimming.py` refers to it too. The scope is now Conjectures 1–3. Supply the note to have Conjecture 4 reviewed and restored. The review also wrote out the proof that r = 2 attains ⌈n/2⌉, which the entry had left to a sketch in the source. |
| Wave 13.6 | **Proof step repaired.** One bound was off by a factor N², which left the k = 3 case unproved; fixed with the source's Lemma 3.2. Confirm. Also: the same sharp rate is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24806653 (v1.0, created 4 Dec 2026, 01:20 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 11.B' | The univariate theorem is credited to a Troyka–Vatter talk (Permutation Patterns 2025); no preprint could be located. Supply a reference if the archive has one. |
| Wave 40.2 | Two credits could not be traced and were replaced: "Wave 39's … explicit height-four example" and "Arévalo's finite census … through 15 elements". The original wording is in the review report. Supply their sources to have them restored. |
| Wave 42.3 | The replay described in the "Checks and prior art" paragraph is not bundled. Supply it if it exists. |
| Wave 10.6 | The text cited arXiv:1706.06994 as "Frankl–Kupavskii"; it is Girão–Snyder, now corrected. The source link now points to the Barbados 2016 problem list. Confirm. |
| Wave 45.1 | The source link now points to MathOverflow 498714, where the recurrence is asked about, instead of the OEIS wiki page. The proof is a short corollary of published pyramid and product rules for order polytopes (Freij-Hollanti–Lundström 2024; Lundström–Saud Maia Leite 2026), now credited. Confirm or contest. |
| Wave 53.8 | The constructed order meets the literal wording of Problem 2 of arXiv:2604.00245 but not the authors' stated aim (equality with A_λ(q,t,1)), which fails at λ = (2,1); the file and the scope line now say so. Confirm or contest. |
| Wave 17.6 | Lean covers only the six-element crown. Suggested wording for its `formalization/SCOPES.md` row (yours to apply): "Lean: for the six-element crown, γ = (1,6,9,1) and no coherent choice of matchings is flag. The prose extends this to all crowns and to arbitrary flag complexes (not in Lean)." |
| Wave 55.7 | The same phase-averaged theorem, by the same method, is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24768075 (created 3 Dec 2026, 09:30 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 14.7 | The review could not open Wood, Trans. AMS 354 (2002) 1007–1026, which may already classify the constant Lee/Euclidean-weight modules over Z/NZ. Someone with access should check whether it contains the mixed-modulus classification or the π²/4 bound. The citation arXiv:2112.06635 was corrected to Byrne–Weger. The source link now points to the Oberwolfach report. |
| Wave 15.4 | The source is now given as §6 of De Loera–Valencia–Villarreal–Wang, which poses the question, instead of "Self-posed". The 3D scans mentioned in the text are not bundled (not needed for the theorem). |
| Wave 12.3 | The index line claimed results on roots that are not in the file; removed from the scope. The replay the text cited was not bundled; the review added a brute-force check (133 trees). The header's source link is a Google Sites mirror; the Princeton page is the one the review could open. |
| Wave 54.4 | The index line said sharp constants are not addressed, but the file proves the odd/even leading constant; the scope line now says so. |
| Wave 44.2 | The same count, in a single closed form, is in Z. He, Zenodo 10.5281/zenodo.25034121 (created 10 Dec 2026, 05:38 UTC); the entry now carries the overlap notice. The rearrangement companion is Huczynska–Rakhmonov–Yip, arXiv:2609.07855 (Sep 2026), now credited. Supply the archive timestamp of the first draft. The replay described in the text is not bundled. |
| Wave 57.7 | The zero characterization and finiteness are also in the Left to Solve Lean record mo-501319 (PR #177295, opened 2 Dec, merged 5 Dec 2026), which the entry already credited; it now carries the overlap notice. The review could not read exact times from GitHub. Supply them, and the archive timestamp of the first draft. |
| Wave 45.4 | The sharp exponent equals Shparlinski's 2007 upper exponent (Inform. Process. Lett. 103), which the file did not cite; now credited. The replays described under "Replays" are not bundled. |
| Wave 49.4 | Listed under "Analysis, probability and optimization"; the reviewer reads it as extremal graph theory. Classification only; yours to change or keep. |
| Wave 37.2 | A stronger bound (0.8436 against the entry's 1.067) by the same method is in Z. He, Zenodo 10.5281/zenodo.25026330 (created 10 Dec 2026, 00:47 UTC), and a weaker strict improvement already follows from Pittel, arXiv:2505.05365v2 (2025). The entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 43.7 | The same recurrence, with a weaker (9/5)^n bound, is in Z. He, Zenodo 10.5281/zenodo.24981967 (created 8 Dec 2026, 17:10 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 46.7 | The recursion and the value 1233 were a public Lean target on Left to Solve (mo-402670, statement of 29 Nov 2026) and were proved there in Lean on 6–7 Dec (PR #215173). The entry now carries the overlap notice and its scope names the growth law and the single-core version as what is new. Supply the archive timestamp of its first draft. |
| Wave 32.2 | It extends A. C. Li, Zenodo 10.5281/zenodo.22554171 (Sep 2026), whose results are now credited precisely; the scope line was rewritten. Confirm or contest. |
| Wave 47.5 | A Garey–Johnson citation was corrected from Theorem 4.3 to 4.4. |
| Wave 16.7 | The replay described in the text ("2,116 complete multipartite profiles … 2,200 clique-remainder packing instances") is not bundled. Supply it or mark the sentence "not bundled". |
| Wave 18.2 | The entry said a universal multiplicative constant was open; Z. He, Zenodo 10.5281/zenodo.24914222 (7 Dec 2026) proves the upper bound 32. The remark is corrected and the record credited; the 4/3 obstruction is not in that record, so there is no overlap notice. Confirm or contest. |
| Wave 5.5 | The same strictness theorem is Thm 1 of Z. He, Zenodo 10.5281/zenodo.25035390 (created 10 Dec 2026, 06:24 UTC); the entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 48.3 | The even-order strictly balanced growth rate is Hershko–Zhukovskii, arXiv 2405.09146, Thm 2.1, now credited; the entry's own part is odd orders, strict strong balance and logarithmic girth. Confirm or contest. |
| Wave 49.8 | The "secondary replay" for n = 269 (root-of-unity triple enumeration) is described but not bundled. The theorem-critical C++ check is bundled but is outside `review/replay-baseline.tsv` and `replay_all.sh`, which cover Python only; its command is in the entry's report. |
| Wave 9.1 | The source link pointed at Gessel's Miki-identity paper, which does not contain the identity; it now points at ECA 2022 S3I8. The same formal route was outlined, without proof, in a public task issue of 1 Dec 2026, and the same proof is in a Zenodo record created after the public release; both are credited, no notice. Confirm or contest. |
| Wave 31.6 | An earlier edit had called the citation iis:2611.00399 a bogus segment; it is a real note (isitsolved.com journal, 29 Nov 2026) and has the mean for all shapes. The citation is restored and the scope narrowed to the limit law and the Rayleigh regime. Confirm or contest. |
| Wave 48.4 | The reviewer could not open Wright, J. London Math. Soc. (2) 11 (1975) 13–16 and Bull. AMS 79 (1973). If the b = 2 case of statement (ii) is there, that leading term is a known result. |
| Wave 12.7 | The 29 November manuscript associated with O. Roland and the open-math-agents repository may bear on other entries about OEIS congruence conjectures (Bala). Not checked beyond this entry. |
| Wave 53.2 | The same recurrence, counts to n = 7, lower bound and completion test are in Z. He, Zenodo 10.5281/zenodo.24807904 (created 4 Dec 2026, 01:53 UTC), which proves more; only the n = 8 count is not there. The entry now carries the overlap notice. Supply the archive timestamp of its first draft. |
| Wave 56.1 | The text described a replay that was not in the repository; the review bundled an independent check (status ⬜→⚙️). Supply the original if it exists. |
| Wave 47.1 | The header dated the public Lean proof of the M = 9n case to 5 Dec; the pull requests were opened on 1 Dec 2026 (the second was merged on 5 Dec). Corrected in the file and the index lines. |
| Wave 17.4 | The credit "explicitly formalized by the Omega Institute" for the dimension-three atlas-thickness separation could not be traced and was removed; the separation is now credited to Fishburn, SIAM J. Discrete Math. 3 (1990) 489–501. The source's "Lemma 2.13" is Lemma 11 in arXiv v3 (corrected). Supply a source to have the removed credit restored. |
| Wave 7.7 | The index line's "linked nonuniform junctions" had no counterpart in the proof file; the line now states the family the file proves. Confirm or contest. |
| Wave 47.4 | The Kac–Ward citation pointed at the wrong arXiv paper; it is now Cimasoni–Duminil-Copin, arXiv:1209.0951, Prop. 2.1. |
| Wave 36.3 | Verified at medium confidence: step (ii) is an intricate case analysis checked by hand and by random search, not exhaustively. A formalization or expert read of (ii) is the natural next check for this entry. |
| Wave 34.3 | Two Zenodo records of 10 Dec 2026 (10.5281/zenodo.25029547 at 02:11 UTC and 25030319 at 03:13 UTC) overlap: the first computes f(63) by the same cancellation, the second has a different formula for all n. The entry now carries the overlap notice. The question is Stanley's, not Amdeberhan's, and f(63) was already in a 2022 MathOverflow comment (corrected). Supply the archive timestamp of its first draft. |
| Wave 37.8 | Formula (1) is already in Gaiffi–Interdonato, arXiv 2601.17945v2, Remark 5.15 (27 Sep 2026), now credited; the entry keeps the EGF, the variance obstruction and the small-defect classification. Confirm or contest. |
| Wave 60.3 | The square limit it extends has a public Lean proof merged 4 Dec 2026, now credited; the entry's own part is the second-order correction. |
| Wave 52.5 | The lower bound ⌈n/3⌉ and the supporting file's "three landmarks never suffice" statement are already in Zelenskiy–Kovalska–Darmosiuk–Smorzhevsky, Zenodo 10.5281/zenodo.23509363 (20 Oct 2026), now credited; the exact formula is not there. `verify_king_no_three.py` fails as shipped (it needs libz3 under the name libz3.so.4; with that it returns UNSAT in 88 s), and the theorem-critical C++ certificate is outside the Python replay baseline. |
| Wave 35.7 | The search behind "26 is minimal among circulants" was not bundled; the review added an exact replay (`checks/check_every_vertex_determinant.py`, status ⬜→⚙️). Supply the original if it exists. |
| Wave 49.7 | A nauty-based cross-check and an exact screen for n = 7, 8, 9 are mentioned but not bundled. |
| Wave 32.8 | The index credit "Stacey triple-products" is not reflected in the proof file and the reference could not be located; the credit now names the Hesse SIC sources. Supply the Stacey reference to have it restored. |
| Wave 32.1 | The split-at-maximum identity is Zhang–Zhang, arXiv:2611.28619, Lemma 2.1, for any arms (the file credited it for monotone arms only), and unimodality for (a,b)^m, which includes the binary (2,1)^m case, is in Yonezu, Zenodo 10.5281/zenodo.23954556 (4 Nov 2026). Both credits are corrected; the index line no longer says "binary exceptions", which suggested counterexamples. Confirm or contest. |
| Wave 12.5 | The text described a replay that was not in the repository; the review added `checks/check_triangular_arrays.py` (status ⬜→⚙️). Supply the original if it exists. |
| Wave 49.5 | The cited Random Structures & Algorithms paper is by He, Müller and Verstraaten, not He alone; corrected in the file and the index line. |
| P1e | Reviewed as notes 21 (lead), 08, U8, 09, 10, 10b, 11, 12, 15, 16 and the two-center check. Notes 08, 09 and 10b rely on Akopyan–Avvakumov–Karasev Theorem 7.1, an appendix result whose published proof is a sketch; its hypotheses were checked, its proof was not. Note 10 is now labelled support-level and note 16 conditional. Notes 05, 17, 18 and the eight-block section of U2 belong to no ranked group and had no review when P1e was integrated; a separate review of them is recorded in `review/notes/p1-register-notes.md` (all four verified; note 17's three-dimensional consequence is a special case of note 01, and 13 of U2's 15 eight-group profiles are also covered by note 08). The "convex-necklace result" that note 17 builds on is not in this edition and could not be traced: supply it or its source. |
| P2f | **Scope changed.** Positivity for uniform cores, connected nullity-two cores and three pairwise intersecting short circuits follows from Fink–Shaw–Speyer v2 Thm 1.5 on the dual with Berget–Fink Thm E, and the split-parent deletion inequality is Gao–Xie Thm 1.2 (28 Sep 2026); the register now marks these as consequences of known theorems. The three-short-circuit base case leaned on the uncleared rank-six chain and was repaired to use `low-rank.md`. The disjoint-minimum-rank-cocircuit and independent-attachment theorems are now stated as conditional on the mixed Chern comparison. The cocircuit and interface proofs were not read step by step. Do not formalize the two conditional theorems as unconditional. |
| P2g | **Gap open** (as the entry's own label says). The rank-six quartic is not proved: three obligations remain (mixed Chern comparison, single displacement, integrated case analysis), now listed in the audit map. Anything that cites the rank-six quartic is conditional on them. |
| P2h | **Gap open.** The files propose nonnegativity of the coefficient of t^(r−2) for every balanced matroid; the index line said no such theorem was claimed and is corrected. The reduction, branch split and dense-set structure were checked; the local two-ray, packet and word-count steps were not, and are listed in `balanced/README.md`. `dense-cuts.md` also proposes a theorem for unequal rank and corank, equally uncleared. |
| P2i | Reviewed as `exact-tools/` and `structured-abstract/`. No result uses the rank-six quartic or the balanced chain. The scripts cited in the notes are not bundled; the review added three sanity replays in `exact-tools/checks/`. Inline mathematics that had been stripped from `full-two-ray.md` was restored. |
| P2j | **Scope changed.** The rank-seven quintic theorem is now stated for simple matroids: a non-simple input with a parallel-class component reduces to a rank-six binary quartic, which is known only for corank at most five or at most 17 elements. The proof uses the finite catalogue (P2l) below 17 points and rests on a long chain of working notes that has had no line-by-line review. Of the 40 shore-check scripts, 37 pass; the three that fail are documented in `rank-seven-conditional/shore-checks/REPLAY.md` (two need a JSON input of which no sample is bundled). A formalization should target the simple case. |
| P2l | Verified at medium confidence. Every catalogue was regenerated with a different nauty build and rescored, except the 17-point rank-seven slice: one generation shard in 256 was replayed, and its count (3,622,591), hash and minima rest on the shipped logs. For 16-point rank seven all six shard counts match, but the final set comparison against the file was not completed. A full replay of the 17-point slice needs a few CPU-hours; the 171 MB list would at least allow the hash check. Supply the list, or run the replay. |
| Wave 31.8 | The text mentions a size-250 search that is not bundled; it is now marked "not bundled" in the file. Supply it if it exists. |
| Wave 2.1 | The exact-set replay scripts for notes 01b–01e, cited in the old note, are not bundled. Supply them or mark the sentence "not bundled". |
| Audit 1.1 | `formalization/SCOPES.md` calls the Poisson-summation premise a "published input"; the reviewer reads it as a standard identity. Wording only; yours to change or keep. |

## I. How to hand the work back

- Work on a branch of your own, started from the current review branch. Do not push to
  the review branch and do not rewrite its history; the campaign coordinator merges your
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

## M. Overlap with Zenodo preprints by one author (found 11 December 2026)

[`ZENODO-OVERLAPS.md`](ZENODO-OVERLAPS.md) lists 30 entries whose headline theorem is also
stated in a Zenodo record by Zixuan He (30 November to 10 December 2026), and 11 with a partial
overlap. The calls are from abstracts, not yet from the PDFs.

For every entry in tables A and B of that file, supply from the original archive:

1. The timestamp of the entry's first complete draft (file creation or first log line), in UTC.
2. Whether the Zenodo record, or any other note by that author, was seen while the entry was
   being written.
3. Whether the entry and the Zenodo record could share an upstream source (the same problem
   list, the same agent platform, or a shared draft).

**Owner's decision of 12 December 2026.** Entries whose result is also in a work made public
between 2 December 2026 and the public release (10 December 2026, 07:26 UTC) carry an
"Independent overlapping work" notice in the header of their proof file; the list is
`review/overlap-notices.tsv` and the handling is described at the top of `ZENODO-OVERLAPS.md`.
The drafting timestamps asked for above are still wanted: they are the evidence behind the word
"independently". The notice's last sentence ("The accompanying Lean 4 formalization is original
to this project") is written only where the catalog shows a Lean status; after a Lean status
lands for one of these entries, run `python3 review/tools/overlap_notices.py` to add it. Overlaps
with work made public before 2 December 2026 are still under decision.

Do not edit the entries' credit lines for this; answer in `review/ARCHIVE-RESPONSES.md`. The
credit lines will be updated once the PDFs have been compared.

## N. Entries removed or rescoped on 12 December 2026

Owner's decision: an entry whose result was already public before 2 December 2026 is removed
when it adds nothing to that work, and otherwise kept with a narrower scope and a lower rank.
The log is [`RANKING-CHANGES.md`](RANKING-CHANGES.md); the public record is section 3a of
`EXCLUSIONS.md`.

| ID | What happened | What a branch based on an older state must do |
|---|---|---|
| Wave 2.3 | Removed (folder `results/posets-and-topology/wave-2-3-rowmotion-full-trapezoid/` deleted; report kept in `review/pruned/`) | Drop any link, catalog row or formalization target for it. |
| Wave 11.C | Removed (folder `bijections-and-methods/wave-11-c-pk-ordered-holes-tiling-bijection/` deleted; report kept in `review/pruned/`) | Same. |
| Wave 20.4 | Retitled and rescoped to its Section 4 (every fixed y0 > 0); rank 42 → 219 | A formalization should target the Section 4 statement, and say so in `formalization/SCOPES.md`. |
| Wave 13.4 | Credit to an earlier record added; rank 36 → 85 | Nothing beyond the new rank. |
| Wave 54.7, 56.2, 10.5 | Removed (folders under `results/enumerative-combinatorics/` deleted: `wave-54-7-flattened-equal-stirling-runs/`, `wave-56-2-recognizing-rubey-pipe-dream-tableaux/`, `wave-10-5-four-rotation-chains-rational/`) | Drop any link, catalog row or formalization target for them. |
| Wave 19.3 | Removed (folder `self-posed/wave-19-3-polygon-ehrhart-low-coefficient-asymptotics/` deleted); the earlier work is B. Zuo, Zenodo 10.5281/zenodo.24554683 (26 Nov 2026) | Same. |
| Wave 52.4 | Retitled "Closed-form local multiset dimension of bare theta graphs" and rescoped to that classification; rank 182 → 246. Its check script now runs from a clean checkout. | A formalization should target the bare-theta statement. |
| Wave 32.5 | Retitled "The asymptotic constant 1/8 for 321-avoiding two-level alpha-comb extensions"; rank 194 → 223 | A formalization should target the asymptotic equivalent, not the growth rate alone. |
| Wave 54.2 | Compared and unchanged (one credit sentence added) | Nothing. |
| Wave 8.6 | Removed (folder `partials/wave-8-6-grid-no-five-coplanar/` deleted; report kept in `review/pruned/`). Its bound is weaker than Ghosal–Goenka–Keevash (arXiv:2509.06935, 2025), and the dimension-four N² construction its index line claimed is not in the entry. | Drop any link, catalog row or formalization target for it. If the archive has the dimension-four construction, supply it; note that an explicit Ω(N²) construction is in Y. Yu, Zenodo 10.5281/zenodo.24805449 (4 Dec 2026). |
| Wave 58.2 | Credit sharpened; rank 179 → 245 | Nothing beyond the new rank. |
| Wave 24.6 | **Refuted in part.** The cone, wheel and fan formulas are false (F4 needs 9 colours, not 10; W5 12, not 13; `checks/counterexamples_cone.py`). Retitled "Packing total coloring of complete multipartite graphs", which is the part that is verified; rank 188 → 243. | Do not formalize the cone, wheel or fan statements. If a corrected cone formula is wanted, it needs a new proof; exact values found by the review: fans 2n+1 for 2 ≤ n ≤ 11, wheels 2n+3 except 2n+2 at n = 5, 8, 11. |
| Wave 53.3 | Removed (folder `results/algebra-and-coding/wave-53-3-rsk-cyclotomic-matrix/` deleted; report kept in `review/pruned/`). The whole theorem is B. Zhang, Zenodo 10.5281/zenodo.23655610 (26 Oct 2026), Thm 1.1. | Drop any link, catalog row or formalization target for it. |
| Wave 12.7 | Retitled "Balanced binary arrays: the asymptotic with its first correction" and rescoped; rank 225 → 242. The congruence in the file is weaker than a congruence proved earlier (manuscript of 29 Nov 2026; Lean proof merged 2 Dec 2026) and is no longer claimed. | A formalization should target the asymptotic, not the congruence. |
| Wave 54.1 | Retitled "Linear modulus error for semimagic permutation length": the quadratic bound is in M. Öztürk's preprint of 6 Dec 2026; the entry carries the overlap notice and keeps the O(m) error. | Supply the archive timestamp of its first draft. The folder name still says "quadratic". |
| Wave 51.1 | Retitled "First-moment asymptotics for 132 and 312 occurrences on (12;1→3)-avoiders" and rescoped; rank 224 → 241. The recurrence is in Z. He, Zenodo 10.5281/zenodo.24668598 (30 Nov 2026) and is no longer claimed. | A formalization should target the asymptotics, not the recurrence. |

The ranking has 266 contributions and the catalog 244 entries. Every rank after 36 has changed by
up to eight places: take ranks from `RANKING.md`, never from an older copy. To remove or move
an entry use `python3 review/tools/rerank.py`, then `build_ledger.py` and `build_readme.py`.
The comparison behind the last seven rows is
[`notes/zenodo-compare-pre-dec2.md`](notes/zenodo-compare-pre-dec2.md). Later reviews may find
more entries of this kind; they will be added to this table.
