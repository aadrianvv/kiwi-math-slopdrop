# Referee report on `dwyer/PROOF.md` (Dwyer's conjecture, 1991)

*AI-generated review; not peer reviewed. 22 December 2026.*

## Verdict

| Part | Verdict |
|---|---|
| (a) E S_n ~ C_d n for every convex body, d ≥ 2 (the conjecture itself) | **correct** |
| (b) error O(n^{1−1/d} log n) | **correct** (log n probably not needed) |
| (c) all k-faces, 0 ≤ k ≤ d | **correct** |
| (d) Poisson input, and transfer to fixed n | **correct** |
| Priority | **open**: Dwyer's 1993 paper has not been read by anyone here, and Section 9 understates the reason for concern |

I looked for an error in every step and found no mathematical gap. The required changes concern Section 9 only.

## 1. Statement and constants

- Checked in the paper: the quotation (p. 365), (2.3) (p. 355, read from the page image), Theorem 1 for the unit ball, and the definition of S_n (Fact 1). The formula printed for μ_d on p. 355 is indeed a misprint; p. 350 defines it as the volume of the ball.
- (2.3) evaluates to C_2 = 2, C_3 = 24π²/35 = 6.76773, C_4 = 286/9 = 31.7778. A Monte Carlo value of v_d (10⁶ samples) gives 6.765 and 31.764.
- c_{d,d} = C_d: rederived by Mecke and (1.4). The step from "smallest vertex in a set" to "circumcentre in a set" is a valid mass-transport argument.

## 2. Steps rederived

- **(1.1)–(1.4).** Correct. The powers in (1.4) add up: d + 1 + (d+1)(d−1) = d² + d.
- **Lemma 1.** Correct. The halfspace argument uses only that y lies in C and in the half-size core S_i, and that both sets are sections of the same convex Q. Neither minimality of caps nor compactness of Q is used. The count in Step 4 gives |C| ≥ 2γ·8^{−N}|M_i|, hence γ ≤ 16^N α/2, and Λ suffices. One fixed core per C must be chosen, as the text does.
- **(3.1), Lemma 2.** Correct, including p at a vertex or on an edge (u is then any normal at p) and arbitrarily large t.
- **Proposition 3, Case 1 (H > 2D²; nearly flat spheres).** Correct. K∩B lies between the caps {δ ≤ κ} and {δ ≤ 2κ} of K, and these have comparable volume.
- **Proposition 3, Case 2.** Correct. ℓ is affine, so C_B is a halfspace section of the epigraph Q and projects exactly onto K∩B. The bounds HV/(d+1) ≤ ∫φ ≤ HV hold. H_0 cancels in |W|/β. By V ≤ ωH^{d/2} there are O(1 + log 1/s) classes. The count is s^{1/d−1}·s^{d+1} = s^{d+1/d} per class.
- **The danger named in the referee's brief** (K∩B of volume ~s not contained in a cap of K of volume O(s)) is real for H ≤ 2D². The proof does not need such a cap: it covers in R^{d+1} and then projects.
- **Consistency with the wet part.** Lemma 2(b) places K∩B in the layer of depth C s^{1/d}, of volume O(s^{1/d}). This is cruder than the wet-part bound s^{2/(d+1)}, and there is no conflict because 2/(d+1) ≥ 1/d.
- **Corollary 4, (4.1), (4.2), Lemma 5.** Correct. In (b), z ranges over all of R^d, and the ε^d term of the Steiner bound is handled.
- **Section 5.** Correct. The comparison needs only one d-simplex containing the face, so no degree bound for points near a facet is needed. The case |X'| ≤ d is covered. All expectations are finite.
- **k-faces.** Correct. In general position every k-face lies in a d-simplex, so faces in no outer simplex are common to both complexes, and the rest number at most 2^{d+1} per outer simplex.
- **Lemma 6.** Correct. New faces contain the new point Y, and exchangeability gives a bounded mean. Lost faces need Y in a circumball, and C(m,d+1)·E[V(1−V)^{m−d−1}] = O(1) by Lemma 5(c). Then E|N−n| ≤ √n ≤ n^{1−1/d} for d ≥ 2.
- **Remark on bounded densities.** Correct.

## 3. Numerical checks (floating point; evidence only)

- `simulate.py` was rerun and reproduces the table in PROOF.md exactly.
- `sim3.py` (d = 3, independent code, n = 10³ to 10⁵; at n = 10⁵ a single sample): cube, tetrahedron, box 1×1×0.01, needle 1×0.01×0.01, cylinder, cone, ball. S_n/n increases towards 6.768 for all seven. The number of simplices with exterior circumcentre, divided by n^{2/3}, levels off:

| body | 10³ | 8·10³ | 3.2·10⁴ | 10⁵ |
|---|---|---|---|---|
| cube | 11.7 | 13.5 | 14.3 | 14.4 |
| tetrahedron | 15.7 | 18.0 | 18.7 | 18.9 |
| flat box | 57.9 | 100.1 | 108.8 | 109.7 |
| needle | 37.5 | 42.7 | 44.5 | 44.9 |
| cylinder | 10.7 | 12.8 | 13.5 | 13.9 |
| cone | 14.2 | 16.7 | 17.3 | 17.9 |
| ball | 7.3 | 9.0 | 9.8 | 10.2 |

- `cover2.py` (d = 2) estimates 𝓜(s) of Proposition 3 directly, by importance sampling over exterior balls, for s = 2^{−2}, …, 2^{−16}. 𝓜(s)/s^{5/2} levels off near 5.3 (square), 6.2 (triangle) and 26 (sliver triangle), with standard errors of about 5–9%. This agrees with Proposition 3 and suggests its log factor is not needed there.
- Lemma 1 was not tested as a covering; only its consequence 𝓜(s) was.

## 4. Priority

**Main open point: R. A. Dwyer, *The expected number of k-faces of a Voronoi diagram*, Comput. Math. Appl. 26(5) (1993), 13–19.** I could not read it: ScienceDirect returned 403, the NCSU repository copy of TR-93-01 answered "Access Denied" to automated access, and CiteSeerX dropped the connection. The indirect evidence is mixed:

- For the ball only: Erickson (arXiv:cs/0110030) says "in the unit ball".
- For more than the ball:
  - Devillers' encyclopedia article cites it for Θ(n) "in a compact convex of fixed volume".
  - **Devillers–Glisse–Goaoc, RR-8168, introduction, p. 4**, state the k-face bound for "a smooth convex body in R^d" and say that this bound is weaker than the earlier one proven by Dwyer (their reference is the 1993 paper). PROOF.md cites only their Section 4, which concerns the ball, as evidence for "unit ball".
  - Its reference list (Crossref) includes F. Affentranger, *Random spheres in a convex body*, Arch. Math. 55 (1990), 74–81, which I could not read either.
- Its abstract, seen only through a search summary, says that the expected number of k-faces grows as C_{k,d} n for fixed k and d, for "uniformly distributed sites in R^d". So it does give constants. The region is not visible in what I saw.

The 1993 paper may therefore contain the ball case of the k-face statement with its constant, and possibly more. **A person should open it (it is listed as free to read on ScienceDirect) before any novelty claim.**

Other sources:

- Bienkowski et al. (2005) state that even the linear bound for convex domains had no explicit proof. They cite only Dwyer's 1991 paper.
- Golin–Na treat points on the surface of a polytope, a different problem.
- Zenodo 24775942 (3 December 2026), on Delaunay cells crossed by a segment, has a result for solid convex bodies, but only for segments at distance ≥ A n^{−1/d} from the boundary. I searched its text for Dwyer and for size bounds and found no overlap; I did not read it in full.
- Reitzner–Strotmann, arXiv:2410.23003 (abstract only), concerns volume approximation, not face counts.
- No proof of the conjecture turned up in web searches, the arXiv API, Zenodo, or the titles of papers citing Dwyer 1991 and 1993 (OpenAlex lists saved by the author).
- hexagonmath.org: not properly searched. The feed of recent items shows nothing relevant. I also sent four queries to its `/search` page before seeing that robots.txt disallows automated use of it; I stopped and did not use the results.

## 5. Changes requested

1. Section 9: report the Devillers–Glisse–Goaoc introduction as evidence that the 1993 paper may cover smooth convex bodies, and remove their paper from the evidence for "unit ball".
2. Section 9: the page range of the 1993 paper is 13–19 (Crossref), not 13–21.
3. Until the 1993 paper has been read, describe the result as "a proof", not "the first proof".

## 6. Not checked

- The full texts of Dwyer 1993 and Affentranger 1990.
- For Penrose–Yukich, Har-Peled–Harb, Edelsbrunner–Nikitenko–Reitzner, Schulte–Thäle and Calka: the descriptions in Section 9 were not verified against the papers. None is used in the proof.
- The internal repository note on the surface correction. The proof does not use it.
- No formal (machine-checked) verification.
