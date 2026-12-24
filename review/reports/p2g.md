---
id: P2g
rank: 198
path: projects/speyer-g-polynomial-and-panzer-n2/rank-six/rank-six-audit-map.md
date: 2026-12-12
verdict: GAP-OPEN
correctness_basis: targeted read
scope_change: none (already labelled proposed); the audit map now lists the open obligations explicitly and separates proved coefficients from the proposed quartic
prior_work: NO-EARLIER-MATCH — closest Larson 2026 notes (rank ≤ 3), Gao–Xie and Wang Sept 2026 (state rank ≥ 4 open), FSS v2 Thm 1.5 class
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 3
confidence: medium (for the status assessment); the quartic chain itself was not read line by line
depends_on: P2a, P2b, P2c (all coefficients except g4 at d = 6); Berget–Fink Thm E; FSS v2 Thms 3.6, 3.8, Lemma 4.1; Berget–Eur–Spink–Tseng Props 5.3, 7.4; Fink–Speyer 2012 §9; used by structured-short-circuit/three-short-circuits.md (now repaired) and, via the mixed comparison, by two structured-interfaces theorems (P2f)
summary: Everything except g4 at min(r,c) = 6 is proved elsewhere in the packet. The quartic is a proposed chain of working drafts whose central mixed Chern comparison still has the open obligations listed in its own source file, so the "proposed; not cleared" label is accurate. The audit map now states these obligations explicitly.
---

## 1. Statement reviewed

**Files in the group.** These are the lead files `rank-six/rank-six-audit-map.md` and `rank-six/rank-six-verification-update-2026-12-09.md`, and every file they route through, all in `rank-six/`:
* `rank-six-compatibility.md`
* `exact-one-rank-five-join-exclusion.md`
* `speyer-g-polynomial-proof-drafts-2026-12-03.md` (only §§6, 7, 9 are present)
* `speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md`
* `speyer-rank-three-cocircuit-reduction-2026-12-03.md`
* `speyer-quartic-rank-three-cocircuit-complete-2026-12-03.md`
* `speyer-rank-six-fourteen-and-two-blocks-2026-12-03.md`
* `speyer-rank-six-through-nineteen-2026-12-03.md`
* `speyer-rank-six-through-seventeen-2026-12-03.md`
* `speyer-quartic-actual-line-and-through-twenty-one-2026-12-03.md`
* `speyer-quartic-single-point-overlap-2026-12-03.md`
* `speyer-rank-six-unrestricted-quartic-proof-draft-2026-12-03.md`

The bundled check `checks/verify-rank-six-novelty-witness.py` also belongs to this group.

**Claim.** The claim is the proposed theorem: if $`\min(\mathrm{rk}\,M,\mathrm{cork}\,M)\le6`$, then every coefficient of $`g_M`$ is nonnegative. This is a case of Speyer's conjecture (FSS v2 Conjecture 1.2).

**What is proved:**
* All coefficients for $`d\le5`$ (P2c).
* For $`d=6`$, the coefficients $`g_1`$ ($`\beta`$), $`g_2`$ (P2a), $`g_3`$ (P2c), $`g_5`$ (P2b) and $`g_6`$ (Berget–Fink Thm E). All of these were reviewed and VERIFIED in this campaign.
* The reduction of the remaining quartic to simple 3-connected rank six (audit map §1: duality, direct sums, 2-sums with factor ranks at most five). It is correct.
* The exclusion lemma in `exact-one-rank-five-join-exclusion.md`. I checked it line by line (§2).

**What is proposed:** $`g_4\ge0`$ at $`d=6`$, via the chain in audit map §§2–4.

**What is only a plan or historical:**
* The conclusion paragraph of the composite draft ("complete proof draft of full triangle-free rank-six positivity"). It cites sections that are not in the packet.
* The all-rank theorem of the rank-three cocircuit reduction (used only at rank six).

**Wording check.** The wording matches this status:
* the ranking row ("Proposed; not cleared … A complete proof of the rank-six quartic is not claimed");
* the project README ("**Proposed:** nonnegativity of the remaining quartic in rank or corank six");
* the audit map header and the verification update ("Candidate proof, not an independently cleared theorem").

`catalog.tsv` says "proposed rank/corank <= 6 positivity", which is also accurate.

What was inaccurate is narrower. Audit map §2 says the mixed-degree comparisons "are geometric comparisons" and that the threshold-gap argument "justifies nonnegative common deletions". But its own source file, `speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md`, keeps a boxed list of **open obligations (i)–(iii)** for exactly that step, plus the single-displacement obligation. The verification update says it addresses them "at draft level". So the open obligations were not stated where the chain is assembled. They are now listed in a new "Status of each part" section of the audit map.

## 2. Correctness

**Read in full:**
* `rank-six-audit-map.md`
* `rank-six-verification-update-2026-12-09.md`
* `exact-one-rank-five-join-exclusion.md`. Every step was checked: the rank-two flats of $`A_X\oplus C_X`$, the submodularity bound $`r(D)\le3`$, the component matching via $`M/J_F`$, and $`C_H=A_F\cup A_G\subseteq U`$. It is correct.
* §1 of the mixed-degree note: the threshold-gap formula and the symmetric two-hyperplane inequality.

**Read for coherence:**
* `rank-six-compatibility.md` (center uniqueness, $`F_0`$ uniqueness, $`F_0`$–center incompatibility)
* §§6, 7, 9 of the composite draft

**Read for statement and structure only:** the remaining drafts (rank-three cocircuit, two-block cases, actual line, one point, disjoint blocks). I did not verify the budget allocations, displacement choices or event counts in them.

**Open obligations (now recorded in the audit map):**
1. **Mixed Chern comparison.** $`B(U,V)\ge B(U-e,V-e)+B(U-e,V/e)`$ (and the two-witness hyperplane comparison built on it). Its source lists obligations (i)–(iii):
   * star factorization of $`\mathcal Q_U`$;
   * nonnegativity of the mixed degrees;
   * pushforward of the right-threshold branch.

   The update sketches an argument via the Berget–Eur–Spink–Tseng fixed-point pushforward and Props 5.3, 7.4. It is plausible, but it is a sketch.

   **Numerical test (mine):** with $`B(U,V)=\deg(c_{r(V)-1}(\mathcal Q_U)\cap\mathrm{Berg}(V))`$ computed by the bundled localization code:
   * I first checked $`B(N,N)=\omega(N^+)`$ on 97 matroids.
   * The inequality held on all elementary strong quotients $`U=W\setminus p`$, $`V=W/p`$ with $`|W|\le7`$: 6074 cases, 0 failures (5340 with equality), 108 s.
   * This covers only elementary quotients on at most 6 elements, and it is evidence, not proof.
2. **One displacement for all receivers** in the spanning-core branches. The update describes the choices; a full proof is not written.
3. **Integrated case analysis.** It has not been checked line by line by anyone. The project's own records say the same.

**Other findings:**
* **Dangling references.**
  * The composite draft cites §§1, 2, 4, 8, which are not in the packet.
  * The audit map cites "§1" of the fourteen-element note, which has no §1.
  * The audit map cites "§6 … K=1 actual point" in the nineteen-element note. The nearest is "Joint-rank lemma for the actual one-point overlap".

  These are now listed.
* **Broken links.** `rank-six-compatibility.md` had two malformed nested links; I fixed them.
* **All-rank statement.** `speyer-rank-three-cocircuit-reduction-2026-12-03.md` states a general-rank theorem (positivity in rank $`r`$ follows from lower ranks when some line is nonexceptional). It now carries a note that only its rank-six use is part of the chain and that it is unreviewed.

## 3. Edge cases and hypotheses

* The 2-sum reduction requires both factor ranks to be at least 2 with sum 7. This holds for genuine 2-sums.
* Loops and coloops give 0.
* Duality to rank six is valid.
* The branch split is: there is a rank-three cocircuit, or every cocircuit has rank $`\ge4`$. In a simple 3-connected rank-six matroid every cocircuit has rank $`\ge3`$, so the split is exhaustive.
* Negative terminal splits $`2+2,1+2,1+1`$ at terminal ranks 2, 3, 4: I checked the rank count.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| P2a, P2b, P2c proofs | all coefficients except $`g_4`$ at $`d=6`$ | VERIFIED in this campaign |
| Berget–Fink arXiv:2412.11759, Thm E | $`g_6\ge0`$ | as in p2b |
| FSS v2 arXiv:2411.19521v2 Thms 3.6, 3.8, Lemma 4.1 | signed flag formula | as in p2a/p2b |
| Berget–Eur–Spink–Tseng arXiv:2103.08021 §4, Props 5.3, 7.4 | mixed deletion (update) | not opened |
| Lemos–Oxley Thm 11 / Thm 1.5 | cubic (via P2c) | checked in p2c |
| Fink–Speyer 2012 §9 | 2-sums | checked in p2a |

## 5. Prior work

**Queries.** I ran the same arXiv listing, web and Zenodo queries as for P2f (see `p2f.md` §5), plus "rank six" and "balanced" web variants. No rank-specific $`g`$-positivity result beyond rank three was found.

**Closest prior work:**
* Larson's 2026 notes (rank $`\le3`$; as read by the P2a reviewer).
* Wang, arXiv:2609.30597v1 (24 Sep 2026 22:20:12 UTC), and Gao–Xie, arXiv:2609.35550v1 (28 Sep 2026 16:25:02 UTC). Both state that the conjecture is open in rank four and higher.
* FSS v2 (25 Mar 2026 08:35:28 UTC), Thm 1.5.

**Classification: NO-EARLIER-MATCH.** No record of the rank-six quartic was found, whether before 2 Dec 2026, between 2 Dec and the 10 Dec release, or after it.

**Witness.** The bundled witness (`verify-rank-six-novelty-witness.py`) lies outside the three baselines. I recomputed its polynomial as $`11t+39t^2+49t^3+23t^4+3t^5`$, matching PRIORITY.md. The coordinator's prompt mentions a "Ferroni–Schröter–Speyer preprint". The project builds on Fink–Shaw–Speyer (arXiv:2411.19521). Ferroni–Schröter (arXiv:2208.04893) is the sparse-paving and valuative-invariants paper. I found no Ferroni–Schröter–Speyer preprint.

## 6. Reproducibility

The proposed proof uses no computation.
* `python3 -I checks/verify-rank-six-novelty-witness.py`: exit 0, 0.03 s, output "FSS outside both orientations; incompatible split flacets; Fano minor." It checks only the witness's baseline exclusions (SANITY-ONLY).
* Scratch, not bundled:
  * recomputation of the witness polynomial (6 s);
  * the mixed-comparison test (§2, 108 s).
* Audit map §5 cites 500 GF(3) pencil fixtures, 500 GF(3) seed/growth comparisons and 5,000 optional-slot models. No script for these is bundled.

## 7. Changes made

* `a7d7f0d` [P2g] State the open obligations of the proposed rank-six quartic:
  * "Status of each part" and "Prior work and what is new" sections in the audit map;
  * campaign headers in the audit map and the update;
  * historical-conclusion note in the composite draft;
  * link fix in the compatibility note;
  * scope note on the all-rank cocircuit theorem.
* (this report) [P2g] Add review report

## 8. Open gaps and coordinator requests

**Open gaps:** the three obligations of §2 (mixed comparison; single displacement; integrated case analysis). The quartic at $`d=6`$ remains unproved.

**Requests:**
1. **RANKING.md row 198 (P2g).** The wording is accurate. Optionally replace "This placement credits the documented reductions and repaired local arguments." by: "All other coefficients at min(rank, corank) six are proved in P2a–P2c; the quartic chain has open obligations listed in the audit map (mixed Chern comparison, single displacement, integrated case analysis)."
2. **VERIFICATION.md**, "Completed follow-up checks", first bullet. After "The integrated proof remains proposed." add: "Its open obligations, including obligations (i)–(iii) of the mixed-degree comparison, are listed in the audit map."
3. **ARCHIVE-REQUESTS.md §F.** Add a row for audit map §5: "all 500 GF(3) ordinary rank-four kernel pencil fixtures … another 500 GF(3) independent 3+3 seed/growth comparisons … exact enumeration of 5,000 rank-two three-group optional-slot models". Status: no script bundled.
4. **Dependencies on this group.**
   * `structured-short-circuit/three-short-circuits.md` used this chain as its base case; P2f replaced it with `low-rank.md`.
   * The disjoint-minimum-rank-cocircuit and independent-attachment theorems (P2f) use the mixed comparison and are now marked conditional.
   * `rank-seven-conditional/` files and `finite/` cite the rank-six result. The P2j and P2l reviewers should check whether they use it as a premise.
5. **Rank.** 198 is appropriate for a proposed, uncleared chain whose other coefficients are credited to separate entries.
