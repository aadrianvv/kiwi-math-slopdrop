---
id: P2a
rank: 8
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Gao–Xie 2026 (split matroids, positive deletion–contraction), Larson 2026 notes (rank ≤ 3), Speyer 2009 (C-realizable)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: inputs/marked-localization.md; FSS v2 Thms 3.6, 3.8, Cor 2.12; Fink–Speyer 2012 Props 9.1–9.2, Thm 9.3; Oxley Thms 4.3.1, 7.1.16, Props 4.3.7, 7.1.15, 7.1.17
summary: The mixed identity g_i(M)−g_i(M∖e)−g_i(M/e)=⟨c_{r−i}(S*_{M∖e})e_{i−2}(y'),M/e⟩ and its effective i=2 case are correct; g_2 ≥ 0 for all matroids and connected-minor monotonicity follow; no gap found, statement and citations made self-contained.
---

## 1. Statement reviewed

For every matroid $`M`$ (Speyer's $`g`$-polynomial in the Fink–Speyer / Fink–Shaw–Speyer normalisation: $`g_\varnothing=1`$, $`g=0`$ for nonempty matroids with a loop or coloop, multiplicative on direct sums, $`g_{U_{1,2}}=t`$), $`g_2(M)=[t^2]g_M\ge0`$. If $`M`$ is connected and $`N`$ is a connected minor of $`M`$ with $`|E(N)|\ge2`$, then $`g_2(M)\ge g_2(N)`$. Intermediate claims: for connected $`M`$ with $`|E|\ge3`$ and $`M\setminus e`$, $`M/e`$ connected, the all-degree identity (1) and $`g_2(M)\ge g_2(M\setminus e)+g_2(M/e)`$; if exactly one minor is connected, $`g_M`$ equals its polynomial. Nothing is claimed for $`g_i`$, $`i\ge3`$. The statement is exactly the $`t^2`$ case of Speyer's conjecture (FSS v2 Conjecture 1.2), with the same normalisation.

## 2. Proof read

* **Normalisation.** The packet's $`g`$ is that of FSS §1 (= Speyer 2009 / Fink–Speyer 2012): checked against FSS v2 §1 (properties, uniform formula, $`g_1=\beta`$ [Spe09, Thm 5.1]) and by my independent implementation (uniform formula $`n\le8`$; $`M(K_4)`$: $`2t+2t^2+t^3`$; Fano: $`3t+5t^2+3t^3`$; $`U_{2,4}^{\oplus2}`$: $`4t^2+4t^3+t^4`$). OK.
* **Imported formula.** FSS v2 Theorem 3.8 (quoting BEST Thm 10.12) for coloop-free $`M`$ on $`n\ge2`$ elements; the product form used is the last display before "Using Theorem 2.11" in its proof. I diffed v1 and v2: Theorems 3.6 and 3.8 are **identical**; the v2 correction ("a sign error in v1 invalidated the proof of the main Theorem 1.5 … adds a hypothesis") adds the factor $`(-1)^{c(M_p)-1}`$ in Lemma 4.1 and the hypothesis "$`M/F`$ connected for all proper flats $`F`$" to Theorem 1.5. P2a uses neither. FSS is an arXiv preprint (no journal version found), so "published" in RANKING.md is inaccurate (request in §8). OK.
* **Pivot and root identities (§1).** Re-derived by hand: with $`j`$ the first prefix spanning $`e`$, $`r_K(P_k)=r_D(P_k)-[k\ge j]`$, so $`B_K=B_D\setminus\{\sigma_j\}`$; $`j<n`$ because $`D`$ is coloop-free; the three identities follow. Written out in the file. OK.
* **Marked localization identity** (`inputs/marked-localization.md`). Re-derived the three insertion ranges and checked the grouped numerator symbolically (sympy): $`E-A\,H(t)\equiv0`$, and the $`j=n`$ case. The two-line cancellation is now written in the input. Numerically confirmed on 1154 pairs $`(M,e)`$, $`n\le7`$ (including disconnected deletions). OK.
* **Identity (1).** Recomputed the algebra (subtracting the diagonal formulas, transporting $`u`$ to $`\mathrm{Berg}(K)`$). OK; numerically confirmed in every degree on all 614 connected triples with $`n\le7`$. The $`n=8`$ pass was cut off; see §6.
* **Sign for $`i=2`$.** $`\langle c_{r-2}(\mathcal S^*_D),K\rangle=\deg\big((c_{r-2}(\mathcal S_D^*)c_{\rm top}(\mathcal Q_K))\ast[\Sigma]\big)`$; both factors give nonnegative weights (FSS Thm 3.6) and FSS Cor 2.12 gives nonnegativity. Dimensions match. OK.
* **§2 disconnected minors.** Checked with Oxley 2nd ed.: Thm 4.3.1 (one of $`M\setminus e`$, $`M/e`$ connected), Thm 7.1.16 (packet said "Proposition" — fixed), 7.1.15(iv) ($`S/p=P\setminus p=`$ 2-sum), 7.1.17 (connectivity of pieces), and FS12 Thm 9.3 ($`F^0_{\rm ser}=F^0_{\rm par}=F^0_{2\text{-sum}}`$) giving $`g_{S(A,B)}=g_{A\oplus_2B}=g_Ag_B/t`$. The iterated-series description is not needed; one split $`M\setminus e=M_1\oplus M_2`$ suffices (written out). Dual case via (G3). OK; 540 such equalities confirmed numerically ($`n\le7`$).
* **Induction / disconnected $`M`$.** Base cases ($`U_{1,2}`$, singletons, empty) and the two-/three-component computation ($`\beta\beta`$, resp. 0). OK.
* **Monotonicity.** Oxley Prop. 4.3.7/Cor. 4.3.8 chain; each step is a §1 case or a one-minor-disconnected equality; intermediate matroids have $`\ge2`$ elements. OK.

## 3. Edge cases and hypotheses

Empty and one-element matroids; $`|E|=2`$ ($`U_{1,2}`$, $`g=t`$); loops/coloops ($`g=0`$); rank $`\le1`$ or corank $`\le1`$ ($`g_2=0`$); $`M\setminus e`$ or $`M/e`$ on a single element cannot occur in §1 since $`|E|\ge3`$; $`K`$ cannot acquire coloops from connected $`M`$; ties in $`z`$ handled by defining $`u=c_1(\mathcal Q_K)-c_1(\mathcal Q_D)`$. Theorem 3.8's hypothesis (coloop-free, $`n\ge2`$) holds for $`D`$, $`K`$. Disconnected $`M`$ with two components: $`g_2=\beta(M_1)\beta(M_2)`$, consistent with data.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Fink–Shaw–Speyer arXiv:2411.19521v2, Thm 3.8 | coefficient formula | opened (HTML v2), read statement and proof; diffed against v1 |
| FSS Thm 3.6 (= BEST Prop. 7.4) | Bergman/thickened Bergman weights | opened and read |
| FSS Thm 2.11, Cor 2.12 | products ↔ stable intersection; effectivity | opened and read |
| FSS §1 (Conj. 1.2, Prop. 1.3, properties) | normalisation, multiplicativity | opened and read |
| Fink–Speyer 2012 (arXiv:1004.2403) Props 9.1, 9.2, Thm 9.3 | duality, direct sum, series/parallel/2-sum | opened and read (PDF) |
| Speyer 2009 (arXiv:math/0603551) Thm 5.1, Props 6.3–6.5 | $`g_1=\beta`$, duality, $`g(-1)`$ | opened and read |
| Oxley, Matroid Theory 2nd ed. 4.3.1, 4.3.7, 4.3.8, 7.1.14–7.1.17 | connectivity, series/parallel | opened and read (PDF); numbering corrected |
| Katz–Payne arXiv:math/0703672 | toric localization | abstract only (standard) |
| Berget–Fink arXiv:2412.11759 Thm E; Larson 2026 notes Cor 5.39 | prior-work comparison | opened and read |

## 5. Prior work

Queries (arXiv API): `all:"g-polynomial" AND matroid`; `abs:Speyer AND abs:matroid`; `abs:"omega invariant" AND abs:matroid`; `abs:"f-vector conjecture"`. Web searches: "Speyer g-polynomial matroid quadratic coefficient nonnegative arXiv 2026"; "g-polynomial matroid Speyer second coefficient / coefficient of t^2 / penultimate coefficient nonnegativity"; "Fink Shaw Speyer The omega invariant of a matroid journal". MathOverflow and zbMATH were not searched separately; the public AI-proof-repository comparison was not done.

Closest works read: FSS v2 (top coefficient $`\omega`$, Theorem 1.5 conditional positivity); Berget–Fink (Theorem E, $`\omega\ge0`$; its "f-vector conjecture" remark relied on FSS v1); Eur–Fink–Larson arXiv:2510.05207 (v2 Cor 1.2, second proof of $`\omega\ge0`$; v1's reduction corrected in v2); M. Larson, lecture notes on K-theoretic positivity (May 2026): Cor 5.39 rank $`\le3`$ positivity, and the statement that the conjecture is open in rank $`\ge4`$ and no positive formula is known for coefficients other than $`\beta`$; Gao–Xie arXiv:2609.35550 (Sept 2026; split matroids g-positive, Thm 1.2 positive deletion–contraction for connected split matroids — the closest method; their introduction says positivity is open in general); Wang arXiv:2609.30597 (paving matroids); Wang arXiv:2608.09844 (Grothendieck weights; nothing on $`g_2`$); Hasani arXiv:2611.22754 (linear level); Ferroni–Schröter arXiv:2208.04893 (Thm 9.21 sparse paving); Ferroni arXiv:2311.01397; Panzer arXiv:2506.18788.

Classification **NO-EARLIER-MATCH**: no statement of $`g_2\ge0`$ for all matroids (rank and corank $`\ge4`$), nor of connected-minor monotonicity of $`g_2`$, was found. Overlaps (rank/corank $`\le3`$, C-realizable, sparse paving, split, paving, FSS Thm 1.5 class) are credited in the proof file. This is a negative search result, not a priority certificate; the field is active.

## 6. Reproducibility

The proof relies on no computation (`SANITY-ONLY`). No check was previously bundled for this result (VERIFICATION.md mentions "180 marked identities" from a script that is not in the packet). I wrote an independent standard-library replay, `checks/verify-quadratic-penultimate-small.py`, with my own matroid enumeration (single-element extensions via linear subclasses, isomorphism by backtracking; counts 1, 2, 4, 8, 17, 38, 98, 306 match OEIS A055545) and my own localization evaluation of $`g`$ (exact, modulo $`2^{61}-1`$ at two points), and added `checks/REPLAY.md`.

**Commands run (from the clean worktree).**

* `python3 -I checks/verify-quadratic-penultimate-small.py 7` (in `projects/speyer-g-polynomial-and-panzer-n2/`): **ALL CHECKS PASSED**, `failures: 0`, 55.8 s wall. 474 matroids; $`g_2\ge0`$ on all 474; marked identity on 1154 pairs $`(M,e)`$; identity (1) in every degree and the quadratic inequality on 614 connected triples; the one-minor-disconnected equality on 540 pairs. The verbatim tail is in `checks/REPLAY.md`. `NMAX=5` takes about 3 s.
* **Scratch replays (not shipped, same implementation family):**
  * **all matroids with $`n\le7`$** (474 matroids, 1154 pairs): the same checks with separate scratch code, 0 failures, 244 s. **$`n\le7`$ is the largest $`n`$ fully covered for the P2a claims.**
  * **all 1724 matroids on 8 elements: not completed.** The exhaustive $`n=8`$ pass covered $`g_2\ge0`$, the marked identity, identity (1), the inequality and the equality. At the coordinator's request it was stopped after about 29 min wall time (about 18 CPU-minutes on a shared machine), before it finished. No failure was printed in the part that ran; FAIL lines are flushed immediately. How far it got was not logged.
  * 12 random representable and extension-chain matroids on 8–10 elements and their duals: 24 matroids, 51 connected deletion–contraction triples, 0 failures (284 s).
  * Over all $`n\le7`$ data, no connected triple had $`g_i(M)-g_i(D)-g_i(K)<0`$ in any degree. (This is not claimed and not needed.)

**Coverage review.** The script checks the stated claims themselves ($`g_2\ge0`$; the inequality; the equality), not proxies.
* Enumeration completeness is certified by the OEIS counts.
* The $`g`$ computation is validated against the uniform formula, $`\beta`$, $`g(-1)`$, duality and multiplicativity.
* Arithmetic is exact modulo a 61-bit prime at two evaluation points. The values are small integers, so a wrong value would need a coincidence modulo $`2^{61}-1`$ at both points.
* Nothing is hard-coded except the OEIS counts and the uniform formula.

## 7. Changes made

* `69fe3fc` [P2a] Fix FSS version note and Oxley/Fink-Speyer citations
* `300c408` [P2a] Make quadratic proof self-contained
* `8c771fe` [P2a] Write out the telescoping cancellation in marked localization
* `86ee9e9` [P2a] Add independent small-matroid replay for quadratic and penultimate
* `5aa7e30` [P2a] Add prior-work credit, reproducibility section and campaign header
* (this report) [P2a] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Requests:

1. **RANKING.md row 8 (P2a)** — replace "Uses the corrected published Fink–Shaw–Speyer formula; no claim of coefficientwise positivity." by: "Uses the Fink–Shaw–Speyer formula (arXiv:2411.19521v2, Thms 3.6, 3.8; unchanged from v1) and a new marked localization identity; no claim of coefficientwise positivity."
2. **VERIFICATION.md line 6** — replace "The independent localization replay checked 180 marked identities, including disconnected deletions." by: "The bundled replay [`checks/verify-quadratic-penultimate-small.py`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/verify-quadratic-penultimate-small.py) (see [`checks/REPLAY.md`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/REPLAY.md)) checks the marked identity, identity (1) in every degree and the quadratic inequality on all matroids with at most seven elements; the earlier 180-identity replay is not bundled."
3. **catalog.tsv P2 credit column** — "Fink–Shaw–Speyer (2024)" is an arXiv preprint (v2, March 2026), not a publication; suggest "Fink–Shaw–Speyer (arXiv:2411.19521v2, 2026)".
4. **`checks/REPLAY.md`** is new and currently documents only this script; other reviewers of P2 should append their sections (possible merge conflict).
5. **Dependencies for other entries** (an error here would propagate): identity (1) of `quadratic.md` (all degrees) is used by `proofs/low-rank.md` (cubic correction, $`i=3`$), `proofs/terminal-corank.md` and `structured-short-circuit/mixed-terminals.md`; the one-minor-disconnected equality (§2, part 4) by `structured-short-circuit/forest.md`, `laminar-closures.md`, `nullity-two-core.md`; the theorem itself by `proofs/low-rank.md` ($`d\le4`$). `inputs/marked-localization.md` is used only through `quadratic.md`. My numerical check confirmed identity (1) in all degrees, which is what `low-rank.md` needs at $`i=3`$.

## Addendum (25 December 2026): strict unconditional Lean replay

A fresh scope audit confirmed that `KiwiLean.Speyer.Structure.speyer_p2a_quadratic` itself contains both ranked obligations for every finite ground type: arbitrary-matroid quadratic nonnegativity and monotonicity for every connected minor of a connected matroid when the minor has at least two elements. The actual normalized basis-cone `actualG`, its chart independence and diagonal law, the rebuilt positivity pair, component reduction, and connected-minor chain are all supplied locally; no published-interface or positivity premise remains in the final theorem.

The strict source-hashed 191-module cold replay passed with warnings as errors and `--error=hasSorry`. All 285 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, and the whole-closure scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/P2A-SCOPE.md` and `formalization/replays/check-speyer-p2a-cold.sh`.
