---
id: P2e
rank: 74
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Gao–Xie 2026 Thm 1.2 (same-shape identity for split matroids), FSS v2 Lemma 4.1 (block-local flag factors), Ferroni/Panzer cyclic-flat formulas
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P2a (identity (1), marked version of terminal-corank); P2b, P2c (clone consequences); inputs/cyclic-free-coextension.md and inputs/ballot-kernels.md (ordinary-flat); Speyer 2009 §1 and Prop 10.1; Fink–Speyer 2012 §9; FSS v2 Lemma 3.3, Thm 3.6, 3.8, Cor 3.10, Thm 1.5
summary: The clone-block slab recursion, the terminal-block local factors and the ordinary-flat convolution are correct as stated; all three were checked exhaustively on matroids with at most seven elements by a new bundled replay, and the clone recursion was read in full.
---

## 1. Statement reviewed

The group consists of the three notes in the README register rows "Interchangeable blocks", "Terminal corank" and "Ordinary-flat convolution". The ranking row links only `clone-recursion.md`.

* **Clone recursion.** $`T`$ is a block of $`m\ge2`$ elements on which every permutation fixing $`E-T`$ is an automorphism. Put $`a=r(T)`$ and $`d=r-r(E-T)`$. If $`d<a`$, identity (1) holds: $`g_M=\sum_{j=d}^{a-1}g_{L_j}\,g_{U_{j+1,m+1}}/t+\sum_{j=d+1}^{a-1}g_{D_j}\,g_{U_{j,m}}`$. If $`d=a`$, then $`M=D_a\oplus U_{a,m}`$. This holds for every matroid. Special case (2): for an independent clone pair $`p,q`$ with spanning complement, $`g_M=g_{M\setminus q}+g_{M/p}+t\,g_{M/p\setminus q}`$. Consequences:
  * a smallest counterexample to coefficientwise positivity is clone-free;
  * a smallest counterexample to the nominal antepenultimate coefficient is clone-free (given top and penultimate);
  * $`g_M\ge0`$ if $`M`$ has at most 7 clonal classes (using rank $`\le3`$), or at most 11 (using P2c).
* **Terminal corank.** For the polynomial $`H(t)`$ ($`=g_M/t`$ in the ordinary version, $`(g_M-g_{M\setminus e}-g_{M/e})/t^2`$ in the marked version), the weight of each codimension-$`D`$ cone of the permutahedral fan is the product (1) of block factors: $`\beta(A_i)t^{c(A_i)-1}(1+t)`$ for nonterminal nonsingleton blocks and $`(-t)^{c(T)-1}`$ for the terminal block. $`H`$ is the multiplicity-weighted sum over transverse intersections with $`\mathrm{Berg}(K)`$. The note also gives a reversed form.
* **Ordinary flat.** For connected $`M`$ and any $`p`$: $`g_M(t)=\sum_{A\text{ flat}\ni p}(-1)^{r-r(A)+b(M/A)}g_{M/A}(-1-t)\,g_{(M|A)^+}(t)`$, where $`^+`$ is the rank-preserving free extension. The note also gives the point-weighted and reciprocal forms.

All three are signed or positive identities, not positivity theorems, and the blurb says so ("reusable proof machinery; each is not a distinct positivity solve"). No source question exists; these are tools.

## 2. Correctness

**Clone recursion: read in full.**
* $`D_j`$ and $`L_j`$ are well-defined because the block symmetry fixes $`O`$ pointwise.
* $`r(O\cup J)=r`$ for $`j\ge d`$.
* The integer cuts create no new vertices, and the exchange graph shows every intermediate value is attained.
* The slab bases equal the 2-sum bases. I checked both cases of the uniform basis.
* The interface is the direct sum.
* $`w`$ is neither a loop nor a coloop: $`j<a`$ makes every $`(j+1)`$-subset of $`T`$ independent, and $`j\ge d`$ gives $`r(D_j)=r-j`$.
* The interior faces are exactly the slabs and the interfaces.
* Covaluativity sign: Speyer §1 states $`g_M=\sum g_N`$ over interior faces with all signs $`+`$. I checked this on the split of $`U_{2,4}`$ ($`t+t+t^2`$).
* A disconnected $`L_j`$ is handled by applying the 2-sum rule to its $`w`$-component (this was implicit; I added it to the note).
* Specialising to $`T=\{p,q\}`$, $`a=2`$, $`d=0`$ gives (2).
* The minimal-counterexample argument holds since $`|L_j|\le n-1`$. For the degree bookkeeping, $`u(L_j)+u(U)\le u(M)+1`$ in a 2-sum and $`u(D_j)+u(U)\le u(M)`$ in a direct sum, so only top, penultimate and antepenultimate coefficients of the smaller matroids enter.
* Clonal classes are equivalence classes ($`(pr)=(pq)(qr)(pq)`$), and later classes stay blocks in the minors.

**Terminal corank: read for coherence.** In full I checked the following:
* identification of $`H`$ with (1) of `quadratic.md` ($`b=i-2`$) and with FSS Thm 3.8 ($`b=i-1`$), and the claim that the marked numerator has no linear term (Crapo's $`\beta`$ deletion–contraction);
* the product decomposition of the weight via FSS Lemma 3.3 and Whitney sums, where only degree $`s_i-1`$ per block survives;
* that $`\alpha`$ restricts to the hyperplane root of the last block;
* the reversed form (the exponent $`\ell`$ counts singleton loop blocks).

The two block-factor claims were checked by machine, not by re-deriving the Cremona and truncation argument. I did not re-derive the displacement rule (standard Fulton–Sturmfels). I replaced the phrase "the local polynomial, multiplied by the intersection lattice multiplicity, is (1)", which read as if (1) already included the multiplicity, by an unambiguous wording.

**Ordinary flat: read in full** given its input. I checked:
* the parallel-doubling argument: flats of $`N`$ are doubled flats, all cyclic;
* the complement duality for $`N^*`$;
* that $`p'\notin F`$ is equivalent to $`p\in A`$;
* $`(N^*|F)^*=N/A_{\rm double}=Q`$, which has only the empty independent flat;
* $`c(F)=r-r(A)`$ in $`N^*`$, $`b(Q)=b(M/A)`$, and $`g_Q=g_{M/A}`$;
* that the positive factor is the free extension of a parallel extension of $`M|A`$;
* the reciprocal form, re-derived from $`z=t/(1+t)`$, $`-1-t\mapsto z^{-1}`$;
* the explicit first layers $`-(1+t)`$, $`(1+t)((s-2)-(s-3)(1+t))`$ and $`(1+t)^2`$, from $`g_{U_{2,s}}=(s-2)t+(s-3)t^2`$.

The claim "free-extension factors are nonnegative" was unjustified in the note. I added the justification: proper-flat contractions of $`K^+`$ are $`(K/F)^+`$ or the truncation of $`K`$, all connected, so FSS v2 Thm 1.5 with $`\omega\ge0`$ applies. The inputs `cyclic-free-coextension.md` and `ballot-kernels.md` were read **for coherence only**. Their displayed formulas were tested numerically by the P2b reviewer (see p2b.md §8, 679 and 1358 cases); the end identity is tested here.

No errors found.

## 3. Edge cases and hypotheses

* **Clone recursion.** Degenerate blocks (all loops, all coloops, $`d=a`$) and disconnected $`M`$ are all covered by the replay. In (2), parallel and series pairs are the endpoint cases.
* **Ordinary flat.** The term $`A=E`$ uses $`g_\varnothing=1`$ and $`b=0`$. $`M`$ must be connected; I did not test disconnected $`M`$.
* **Terminal corank.** Blocks with loops or coloops give 0. The terminal block is a singleton loop exactly when $`c=1`$. The note requires the terminal block to be coloopless, and it is, as a contraction of a coloopless matroid.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Speyer arXiv:math/0603551 §1 (covaluativity, all signs +), Prop 10.1 (uniform formula) | (1) | opened PDF, read both |
| Fink–Speyer arXiv:1004.2403 Prop 9.2, Thm 9.3, Thm 8.5 | 2-sum/direct sum; K-class (input) | statement as quoted in quadratic.md (checked by P2a reviewer); not reopened |
| FSS v2 Lemma 3.3, Lemma 4.1, Cor 3.10, Thm 1.5 | block splitting; analogous local formula; $`\beta`$; free-extension positivity | opened HTML, read Lemma 3.3, 4.1, Cor 3.10 |
| Gao–Xie arXiv:2609.35550 Thm 1.2 | closest same-shape identity | opened, read statement |
| Ferroni–Schröter doi:10.1112/jlms.12984 (arXiv:2208.04893) Thm 9.13 | covaluative split formula (credit) | as cited by Gao–Xie; not opened |
| Ferroni arXiv:2311.01397, Panzer arXiv:2506.18788 Thm 3.5 | prior exact all-matroid formulas (credit) | Panzer opened (P2d) |

## 5. Prior work

Queries:
* arXiv API: `abs:clones AND abs:matroid`, `abs:valuative AND abs:matroid AND abs:"deletion-contraction"`, `abs:"free extension" AND abs:"g-polynomial"`, `abs:Speyer AND abs:"free extension"`, `abs:"tautological classes" AND abs:matroid`, plus the P2c/P2d queries.

Hits:
* The only clone hit is "Clonal cores and flexipaths" (2405.15207), which is unrelated to $`g`$.

Closest works:
* **Gao–Xie Thm 1.2:** the same three-term shape as (2), for split matroids, with a constructed auxiliary matroid. Neither identity contains the other.
* **Specialization of (2):** on uniform matroids, (2) is the uniform recursion.
* **FSS v2 Lemma 4.1:** the same block-local technique on Bergman cones, with $`\omega`$ in the terminal block; terminal-corank is its all-degree analogue on permutahedral cones.
* **Ferroni (Schubert), Panzer (cyclic-flat chains), FSS §8:** other exact all-matroid formulas with different kernels.

The project's PRIORITY.md already records these distinctions correctly. Classification **NO-EARLIER-MATCH** for the three identities as stated, with ingredients credited in each note. This is a negative search, not a priority certificate.

## 6. Reproducibility

No note relies on computation. `VERIFICATION.md` cites three replays (808 cases plus Fano fixtures; 18 checks; 1,227 and 1,425 cases) that are not bundled (ARCHIVE-REQUESTS §F). `ordinary-flat.md` named an unbundled script as if present. I reworded that.

**Added:** `checks/verify-clone-terminal-flat-small.py`, standard library only. It reuses the enumeration and localization code of the P2a/P2b script.

**Command:** `python3 -I checks/verify-clone-terminal-flat-small.py 7`. It finished with ALL CHECKS PASSED in 49 s and these counts:

| Check | Cases |
|---|---|
| (1), $`d<a`$ | 4417 |
| (1), $`d=a`$ | 1316 |
| (2) | 952 |
| nonterminal block factors | 471 |
| terminal block factors | 305 |
| ordinary-flat (connected $`M`$, mark $`p`$) | 1156 |
| weighted form | 176 |

I documented the script in `checks/REPLAY.md`.

Not tested: the global assembly of terminal-corank over the cones of the stable intersection.

## 7. Changes made

* `c99d297` [P2e] Add small-matroid replay for the clone, terminal-block and ordinary-flat identities
* `c053525` [P2e] Add statements, exact citations and prior-work credit to the three notes
* (this report) [P2e] Add review report

## 8. Open gaps and coordinator requests

No open gaps. Requests:

1. **VERIFICATION.md**, "Interchangeable blocks" bullet. Replace "A separate exact replay passed 808 small cases plus three Fano-lift fixtures." by:

   "The bundled replay [`checks/verify-clone-terminal-flat-small.py`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/verify-clone-terminal-flat-small.py) (see [`checks/REPLAY.md`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/REPLAY.md)) checks identities (1) and (2) for every clone block of every matroid with at most seven elements; the earlier 808-case replay and the Fano-lift fixtures are not bundled."
2. **VERIFICATION.md**, "Terminal corank" bullet. Replace "Independent replay passed 18 marked/unmarked checks, together with the imported localization checks." by:

   "The bundled replay [`checks/verify-clone-terminal-flat-small.py`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/verify-clone-terminal-flat-small.py) checks the nonterminal and terminal block factors on every matroid with at most seven elements, but not their assembly over cones; the earlier 18-check replay is not bundled."
3. **VERIFICATION.md**, "Ordinary-flat convolution" bullet. Replace "The earlier untransformed replay passed 1,227 marked cases. A fresh exact rational evaluation of the reciprocal form passed 1,425 cases." by:

   "The bundled replay [`checks/verify-clone-terminal-flat-small.py`](../../projects/speyer-g-polynomial-and-panzer-n2/checks/verify-clone-terminal-flat-small.py) checks the identity for every connected matroid with at most seven elements and every mark (1,156 cases), and the point-weighted form; the earlier 1,227- and 1,425-case runs are not bundled."
4. **ARCHIVE-REQUESTS.md §F.** Rows for lines 5, 10 and 11: status "Replaced by a pointer to the new bundled check `checks/verify-clone-terminal-flat-small.py`; the original replays are still wanted."
5. **computation-roles.tsv.** Add `checks/verify-clone-terminal-flat-small.py` as ⚙️ (P2e, from this report) and `checks/panzer-n2.mjs` as 🖥️ (P2d).
6. **Rank.** 74 is reasonable for proof machinery whose one positive consequence (the reduction to clone-free matroids) is new. The ranking blurb is accurate as is.
