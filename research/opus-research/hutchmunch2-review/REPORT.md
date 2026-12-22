# Referee report on `hutchmunch2` (averaged Hutchcroft–Münch diffusion)

**AI-generated review draft, not peer reviewed.** The referee did not write the note. Reviewed: PROOF.md, STATUS.md and check.py as of 22 December 2026.

## Verdict

**No mathematical error was found.** Every step of Lemmas 1–5 and Theorems A–D was rederived by hand.
**Most of the note is not new.** It is anticipated by, or follows quickly from, M. Kripner, V. Rozhoň, R. Šámal, M. Šindelář and A. Zámečník, *Stationary diffusion on nonnegatively curved graphs*, [hexagonmath.org/2611.00052v1](https://hexagonmath.org/2611.00052v1), 4 November 2026 ("KRSSZ" below).
The conjecture for every vertex stays open. Neither the note nor KRSSZ claims it.

| Statement | Correct? | New relative to KRSSZ and arXiv:2512.03968? |
|---|---|---|
| A, moments of every order | correct | **No.** KRSSZ Theorem 1.3 (4Dn, Gaussian tail) and Corollary 4.3 (all moments, better constants) |
| A, averaged log-doubling | correct | Not stated there. Short corollary of KRSSZ (16) and Lemma 5, in a stronger form (below) |
| B, displacement 94dn | correct | **No.** KRSSZ Theorems 1.3 and 1.4 give 4dn. The bound with no explicit constant was 2512.03968v2, Corollary 1.2 |
| B, doubling e^{Cd²} | correct | The explicit constant is not stated there. Doubling without it is 2512.03968v2, Corollary 4.9. Short corollary of 4dn and Lemma 5 |
| B, m vertex orbits | correct | Not stated there. Short corollary of KRSSZ and the 2-Lipschitz property (2512.03968v2, Lemma 2.7) |
| C, unimodular graphs | correct | **No.** KRSSZ Theorem 1.4 and Corollary 4.3 |
| C, balls in infinite graphs | correct | Not stated there. Follows from KRSSZ Theorem 1.4 by a local limit (below) |
| D, a good center near every vertex | correct | **Yes, as far as I found.** It does not follow directly from KRSSZ, whose estimates are averages over the whole graph |

So what remains of the note is Theorem D, the explicit doubling constant e^{Cd²}, the averaged doubling statement, and a different proof of the averaged bound. The every-moment statements do **not** go beyond KRSSZ.

## The failing numerical check: an error in my test, not in the note

My script stopped at `cube6` (the 6-dimensional hypercube). The quantity was the ratio of the two sides of (3.1), and it exceeded one by 2.0e-9 against a tolerance of 1e-9.
On that graph with k=1 and W=V, (3.1) is an **equality** at every time tested, because the heat kernel decreases with distance. The excess is therefore rounding.
`exact_exchange.py` confirms this in integer arithmetic. (3.1) holds with no violation for k=1,…,4 and all balls about a vertex on the hypercube, a circulant, a strip, a grid and an irregular 7-vertex graph. Equality on the hypercube occurs exactly at k=1, W=V.
The tolerance is now 1e-6 and the full script passes.
(My first guesses, a different graph and near-zero denominators, were wrong. The exact computation is what settles it.)

## What was rederived

* **Curvature notion.** The source uses W₁(P_x,P_y) ≤ 1 on edges with P=(I+Q)/2, and so does the note. The passage to J=(3I+Q)/4 is valid. The source allows loops and multiple edges and the note assumes simple graphs. I see no step that needs simplicity.
* **Lemma 1.** The atom at (x,y) is at least 1/2 and the column at y⁻ has mass at most 1/4, so the switch is feasible. It costs at most (r−1)+1−r=0. The case r=1 is fine. The drift of h is at most −1/(4D). The final constant is 4√8 ≤ 12, and the excluded cases have bound above one.
  KRSSZ Lemmas A.1 and A.2 are essentially the same argument. The total variation bound itself is older (2512.03968v2, Theorem 2.1).
* **Lemma 2.** On each block [r,2r] the survival factor is applied at time 2r, and Cauchy–Schwarz uses E[Z²_{2r}|F_r] ≤ Z_r²+4r. Then E[1{τ>r}(Z_r+2√r)] ≤ 1+2B is bounded, which is why no logarithm appears. The blocks cover [0,t] and the sum of √r is geometric. The change of centre for the second walk costs at most one. Correct for all q ≥ 1.
* **Exchange (Lemmas 3 and 4).** The measure is degree-weighted throughout: π(y)p_t(y,z)=J^t(z,y). The factor k/8 is right. Enlarging the y-sum to all of V is legitimate since the terms are nonnegative. Passing to the uniform average costs a factor at most D.
* **Theorem A.** The recursion closes by Jensen. In the doubling part, the case R<13M and the tail integral with k>2p are correct, and the bound is uniform in R.
* **Theorem B.** Recomputed: 6.25√(dn), then 39.0625dn+n/4 ≤ 40dn, then (√80+√½)²=93.2 ≤ 94. For doubling: t ≥ 13R−1 ≥ 12R, R²/t ≤ 1250d, exponent 576·1250d²=720000d², and 16250d² at small R. The orbit argument is correct.
* **Lemma 5.** The chance of not having met is at most 8/36=2/9. The density bound uses μ ≤ 4D·J_v, also after averaging over the first walk, and gives exp(576DR²/t).
* **Theorem C.** The radii r_j exist by polynomial growth and serve all n and k at once. The boundary term t^{k−1}π(W^{+(t+1)}∖W) vanishes in the limit. The mass transport step is correct.
* **Theorem D.** Pigeonhole gives V(r+s+1) ≤ 2V(r) with r ≤ C√n(log n)^{3/2}. Edges with no endpoint in W^{+s} contribute at most 1/(4n) per start and step. The sum is ½+12√(Dn), and r does not depend on ε. For the second part, n ≥ 12R holds for large R. D relies on the December 2026 polynomial growth theorem (2612.15157, Theorem 2.1). I read its short proof but did not referee it in detail.
* **Section 6.** The change of clock is correct, including the constant for k=2.

## How the remaining statements follow from KRSSZ

* **Averaged doubling, stronger form.** KRSSZ (16) says π{b_n ≥ c_D√n+u} ≤ exp(−4u²/n), where b_n is the mean displacement of the P-walk and c_D=√(D/2)+√3/2.
  Lemma 5 for the P-walk is inequality (3) of `hutchcroft-munch/stationary/local-duality.md`. It gives π-ratio at most 4exp(512DR²/t) if t ≥ 16R and a_t ≤ R/4; I rechecked it.
  Take t=⌊R²/M⌋ with √M ≥ 8c_D and R ≥ 17M. Outside a π-fraction e^{−M/16}, log(π(B(x,2R))/π(B(x,R))) ≤ log 4+1024DM. For R<17M the logarithm is O(M log(D+1)) at every vertex.
  So the logarithm has a bounded **exponential** moment, not only power moments, and Lemma 2 is not needed.
* **Balls in infinite graphs.** Choose r_j as in the note and root at a π-random vertex of B(o,r_j). Subsequential local limits are stationary and reversible because the boundary fraction tends to zero. Moments at a fixed n are continuous under local convergence, so KRSSZ Theorem 1.4 and Corollary 4.3 apply to the limit.
* **Transitive case.** A single infinite transitive graph is a stationary rooted graph, so Theorem 1.4 gives 4dn at every vertex.
* Even without KRSSZ, inserting the published bound 2512.03968v2, Theorem 2.1 in the exchange argument for P directly gives about 24dn in place of 94dn.

I read KRSSZ's proof of the finite case and found no problem, but this is not a referee report on it. That paper says it was made with AI systems and had only limited human checking. The hand check of the present note is independent support for its averaged bounds, with worse constants.

## Fixes needed in the note

1. Rewrite "What was known" and STATUS.md. The sentence saying a search did not find Theorems A–D elsewhere is misleading now, and the results must be attributed as in the table. The title should not suggest a new theorem.
2. The priority note cites KRSSZ for second moments and tails. Add that Corollary 4.3 has all moments.
3. Credit 2512.03968v2, Remark 1.5, which extends the unimodular and quasi-transitive cases there.
4. "The averages cannot be localized … without already having doubling there" is a statement about this method, not a proved impossibility.
5. Replace "unverified" in the priority note, and the matching README entry, by the outcome above.
6. Optional: use 4dn and the exponential form of averaged doubling.

## Numerical evidence (floating point unless stated)

* All 820 connected graphs on 3 to 7 vertices with nonnegative curvature (806 irregular), 11 further families (paths, tori, hypercube, circulants, strips, grid, K₅×C₉, transpositions of S₄) and 7 irregular products.
* Lemma 1: the modified coupling was built explicitly on three of the families and all 820 small graphs. Marginals, drift, chance at least 1/(4D) of moving closer, and survival bound all hold. The largest ratio to the claimed survival bound is 0.074.
* Lemma 2: the block inequality holds on the same chains. Normalised sums stay bounded for q ≤ 4 and t ≤ 2048 at interior and boundary points of a strip and a quadrant.
* Lemma 4: tested for k ≤ 4 on V and on balls, and the cut-off version used in D on balls. The exact test is described above.
* Lemma 5: the chance of not having met was computed exactly for the joint chain, at most 0.058 of the claimed 2/9. The final inequality is very weak at these sizes, so its test means little.
* The author's `check.py` also passes.

## Not checked

* The density bound in Lemma 5 and the conclusion of Theorem D were checked by hand only.
* The proofs of the cited growth theorem and of KRSSZ Theorem 1.4 (Appendix B) were not refereed.
* The heuristics in STATUS.md, items 2–4, and its "dead ends" were not assessed.
* Novelty: I read or searched the cited papers, one arXiv listing for "Ollivier curvature", and one web search. Theorem D may exist elsewhere.

## Rerun

With numpy, scipy and networkx, from this folder:

    python3 exact_exchange.py     # a few minutes; five lines "... exact (3.1) holds ..."
    python3 referee_check.py      # about 10 minutes, 1.5 GB address space; last line: ALL REFEREE CHECKS PASSED
