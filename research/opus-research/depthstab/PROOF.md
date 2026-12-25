# Stability of the minimal halfspace depth for probability measures

*AI-generated research draft. Not peer reviewed.*

## Source question

S. Nagy, C. Schütt, E. Werner, *Halfspace depth and floating body*, Statistics Surveys 13 (2019), [arXiv:1809.10925](https://arxiv.org/abs/1809.10925), section "Minimality and
stability" (fourth problem of the source file), verbatim:

> "As far as we are aware, no results corresponding to stability theorems can be found for probability measures and the halfspace depth.
> **Problem.** Does a variant of a stability result such as Theorem [Groemer's] hold for probability measures and depth medians?"

The theorem referred to is H. Groemer's: if P is uniform on a convex body K and Π(P) ≤ (d/(d+1))^d+ε, then K contains a cone C with |KΔC| ≤ λ_d|K|ε^{1/(2d²)}. Here D(x;P) is the infimum of P(H)
over closed halfspaces H∋x and Π(P)=sup_xD(x;P). The survey calls a measure of symmetry stable if a value within ε of the minimum forces distance at most cε from a minimiser.

**Verdict: SOLVED for the class of all Borel probability measures on ℝ^d and the sharp bound Π(P) ≥ 1/(d+1): yes, with the total variation distance to the set of minimisers and
a linear, two-sided estimate.** The "depth median" cannot be stable as a point (Proposition 4). For s-concave measures, s finite, only a qualitative statement is given (Proposition 5).

**The proof is short** (Helly's theorem plus counting), and the result should be presented accordingly.

## The minimisers, and a misquotation in the survey

The survey says (same section): "Grünbaum (1960) also determined the collection of measures such that Π(P)=1/(d+1) […] by showing that this can happen if and only if P is a uniform distribution on
the vertices of a non-degenerate simplex". This is not what Grünbaum wrote and it is false. B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific J. Math. 10 (1960),
[p. 1260, Remark (i)](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p18-s.pdf): 𝒞(m, 1/(n+1)+ε)=∅ for all ε>0 "only if the support of m is contained in the 'vertex-regions' of some (possibly degenerate) simplex, and all
the 'vertex-regions' have the same measure." Example: P uniform on three small discs, of mass 1/3 each, centred at the vertices of a triangle has Π(P)=1/3 (Lemma 1), and P is absolutely continuous. So a stability theorem has
to measure the distance to the larger set

  𝓜_d={L: Π(L)=1/(d+1)},

and closeness to uniform measures on d+1 points fails already for η=0.

## Results

dist(P,𝓜_d)=inf_{L∈𝓜_d}‖P−L‖, ‖P−L‖=sup_A|P(A)−L(A)|. Put η=Π(P)−1/(d+1) ≥ 0.

**Theorem 2.** Let d ≥ 1 and let P be any Borel probability measure on ℝ^d.

(a) η ≤ dist(P,𝓜_d) ≤ C_dη, with C_d=2d if η<1/(d(d+1)), and C_d=max(2d,d²) without restriction.

(b) (*Structure.*) If η<η′<1/(d(d+1)), there are open halfspaces H_0,…,H_d covering ℝ^d, with P(H_i)<1/(d+1)+η′, such that the pairwise disjoint nonempty convex sets V_i=H_i∖⋃_{j≠i}H_j (the vertex regions of a simplex, possibly
degenerate) satisfy 1/(d+1)−dη′ < P(V_i) < 1/(d+1)+η′ and P(ℝ^d∖⋃V_i) < (d+1)η′. The measure L that gives mass 1/(d+1) to each V_i, proportionally to P there, is in 𝓜_d, and ‖P−L‖ ≤ 2dη′. It is absolutely continuous with respect to P.

(c) The order η is optimal, and the constant cannot be below d: for each 0<η<1/(d(d+1)) some P has dist(P,𝓜_d) ≥ dη.

So the exponent 1/(2d²) of Groemer's theorem is replaced by 1. This is no contradiction and no improvement of it: for uniform measures on convex bodies and d≥2, Π is bounded away from 1/(d+1), and Theorem 2 is empty there.

**Proposition 4 (medians).** Let S be a simplex with vertices v_0,…,v_d, d≥1, L uniform on the vertices, y any interior point of S and 0<η′<1. Then P=(1−η′)L+η′δ_y has Π(P)=1/(d+1)+η′d/(d+1), and y is its only halfspace median. As η′→0
the measures tend to L in total variation while the median is an arbitrary prescribed interior point of S. So near a minimiser the median is not determined, even approximately, by the measure up to small errors.

**Proposition 5 (s-concave measures, qualitative).** Let d≥2, s∈(−∞,1/d], and let 𝒞 be the set of s-concave probability measures on ℝ^d not carried by a hyperplane. Then Π attains its minimum m on 𝒞, and for every ε>0 there is η>0 such that every P∈𝒞 with Π(P)≤m+η
has ‖P−Q‖≤ε for some Q∈𝒞 with Π(Q)=m. For s=1/d (uniform measures on convex bodies) this is Groemer's theorem without rate, and the minimisers are the cones. For s=−∞ the infimum 1/(d+1) is not attained in 𝒞.

*Not claimed:* the best constant between d and 2d in (a) (for d=1 it is 1, see Section 2); a rate, the minimisers or the value m in Proposition 5 for s≠1/d.

## 1. Lemmas

**Lemma 1.** If ℝ^d is covered by d+1 (open or closed) halfspaces H_i with L(H_i) ≤ 1/(d+1), then L∈𝓜_d.
*Proof.* Each x lies in some H_i; the closed halfspace {y: u_i·y≥u_i·x}⊂H_i contains x (u_i the inner normal of H_i). So D(x;L)≤1/(d+1) for all x. The bound Π(L)≥1/(d+1) holds for every probability measure (Rado; Birch; Grünbaum). ∎

(Three small discs: for x in or near a disc some closed half-plane contains x and misses the other two discs; the hulls of the three pairs of discs have no common point, so such a half-plane, of mass ≤1/3, exists for every x. This gives Π=1/3 directly.)

**Lemma 3.** Let c>Π(P). Then ℝ^d is covered by at most d+1 open halfspaces, each of P-mass <c.
*Proof (the standard argument for the centre-point theorem).* Let 𝓕 be the set of closed halfspaces F with P(F)>1−c. For each x there is a closed halfspace K∋x with P(K)<c. Its complement is an open halfspace of mass >1−c not containing x, and by continuity
from below it contains a closed parallel halfspace F∈𝓕; x∉F. So ⋂𝓕=∅. Since c>0, for each of the 2d directions ±e_i a sufficiently large closed halfspace is in 𝓕, so a finite subfamily has compact intersection. By compactness a finite subfamily has empty intersection,
and by Helly's theorem so do at most d+1 of its members. Take complements. ∎

**Lipschitz property.** |Π(P)−Π(L)| ≤ ‖P−L‖, because |P(H)−L(H)|≤‖P−L‖ for each H.

## 2. Proof of Theorem 2

*Lower bound in (a):* the Lipschitz property.

*(b).* Let c=1/(d+1)+η′<1/d. By Lemma 3 at most d+1 open halfspaces of mass <c cover ℝ^d. At least d+1 are needed, as d of them have total mass <1. So there are exactly d+1, H_0,…,H_d. Let p_i=P(H_i), V_i as stated, q_i=P(V_i), N(x)=#{i: x∈H_i}≥1, o=P(N≥2). Then

 q_i ≥ 1−Σ_{j≠i}p_j > 1−dc = 1/(d+1)−dη′ > 0, q_i ≤ p_i < 1/(d+1)+η′,
 1+o ≤ ∫N dP = Σp_i < 1+(d+1)η′, so o<(d+1)η′. (1)

V_i is an intersection of halfspaces, so it is convex; it is nonempty as q_i>0. Let L=Σ_iP(·∩V_i)/((d+1)q_i). It is a probability measure, and L(H_i)=L(V_i)=1/(d+1), since V_j∩H_i=∅ for j≠i. By Lemma 1, L∈𝓜_d.

*Distance.* L−P is ≤0 off the V_i and on the V_i with q_i≥1/(d+1). Hence ‖P−L‖=Σ_{i∈A}(1/(d+1)−q_i), A={i: q_i<1/(d+1)}. Let J be the complement of A and j=|J|. As Σ_iq_i=1−o,

 ‖P−L‖ = o+Σ_{i∈J}(q_i−1/(d+1)). (2)

 - j=d+1: ‖P−L‖=0 as A=∅.
 - j=d: every point with N≥2 is in some H_i with i∈J, and outside V_i. So Σ_{i∈J}p_i ≥ Σ_{i∈J}q_i+o, and (2) gives ‖P−L‖ ≤ Σ_{i∈J}(p_i−1/(d+1)) ≤ dη′.
 - j≤d−1: by (1) and (2), ‖P−L‖ ≤ (d+1)η′+jη′ ≤ 2dη′.

This proves (b), and (a) for η<1/(d(d+1)) by letting η′↓η.

*(a), no restriction.* Let η≥1/(d(d+1)). For ε>0 let B be a ball with P(B)≥1−ε, and choose d+1 closed halfspaces covering ℝ^d, bounding hyperplanes passing through one point and any d of the normals independent, with this point so placed that B lies in one of the resulting regions V_0. Let
L=P(·∩B)/((d+1)P(B))+(1/(d+1))Σ_{i=1}^dδ_{x_i}, x_i an interior point of the region V_i. Then L∈𝓜_d by Lemma 1. Since P(B)≤1, L ≥ P(·∩B)/(d+1), so P and L have a common part of mass at least (1−ε)/(d+1) and
‖P−L‖ ≤ 1−(1−ε)/(d+1). So dist(P,𝓜_d) ≤ d/(d+1) ≤ d²η.

*(c).* Let P have mass 1/(d+1)+η at each of d vertices of a simplex and 1/(d+1)−dη>0 at the last vertex. We claim Π(P)=1/(d+1)+η. The depth at x is at least P({x}), which gives "≥". Conversely, for x∉S some closed halfspace contains x and misses S. For x∈S let λ_i be its barycentric
coordinates and λ_i>0 for some i; the closed halfspace {barycentric coordinate i ≥ λ_i} contains x and, among the vertices, only v_i. So D(x;P) ≤ max_iP({v_i}). Now let L∈𝓜_d. Since D(x;L)≥L({x}), every atom of L has mass ≤1/(d+1). With A the set of the d heavy vertices,
‖P−L‖≥P(A)−L(A) ≥ d(1/(d+1)+η)−d/(d+1)=dη. ∎

*d=1, constant 1.* Let m be a median of P, α=½−P(−∞,m) ≥0, β=½−P(m,∞) ≥0, say α≤β. Then Π(P) ≥ D(m;P)=min(½+β,½+α)=½+α, so α≤η. The covering halflines (−∞,m), [m,∞) have masses ½−α, ½+α. Moving mass α from the second to the first gives L∈𝓜_1 (Lemma 1) with ‖P−L‖=α≤η.
(If (−∞,m) carries no mass, then α=½, and one places the mass α at any point of it.) The case α>β is symmetric.

## 3. Proof of Proposition 4

D(y;P) ≥ (1−η′)/(d+1)+η′: every closed halfspace containing y∈S contains a vertex. Let x≠y. If x∉S, some closed halfspace contains x and misses S, so D(x;P)=0. If x∈S, the barycentric coordinates of x and y differ, and both sum to 1, so x_i>y_i for some i. The closed halfspace {coordinate i≥x_i} contains x, not y, and
no vertex except v_i (x_i>0). So D(x;P)≤(1−η′)/(d+1). ∎

## 4. Proof of Proposition 5

Let P_n∈𝒞, Π(P_n)→m:=inf_𝒞Π. Fix a finite s′<0 with s′≤s. The P_n are s′-concave. The compactness argument in Section 3 of [nsw-depth](../nsw-depth/PROOF.md) (John position of a level set, uniform growth, Blaschke selection) shows: after affine changes of coordinates T_n, a subsequence of T_nP_n converges in total variation to an s′-concave Q not
carried by a hyperplane. The inequality defining s-concavity passes to limits in total variation, for each triple of sets (when Q(A)Q(B)>0, the case required, the masses of A, B, λA+(1−λ)B converge). So Q∈𝒞. Π is affine invariant and continuous in total variation, so Π(Q)=m: the minimum is attained. If the stability claim failed for some ε, there would
be such a sequence with ‖P_n−Q′‖>ε for all minimisers Q′; but T_n^{−1}Q is a minimiser and ‖P_n−T_n^{−1}Q‖=‖T_nP_n−Q‖→0. For s=1/d, 𝒞 consists of the uniform measures on convex bodies, with minimisers the cones (Grünbaum 1960, Groemer 2000). The last sentence is Theorem 3 of nsw-depth. ∎

## Literature: what was found and what is new

- *Grünbaum's inequality for convex bodies.* H. Groemer, *Stability theorems for two measures of symmetry*, Discrete Comput. Geom. 24 (2000), 301–311, exponent 1/(2d²), quoted from the survey; L. Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*, [arXiv:2410.12072](https://arxiv.org/abs/2410.12072), J. Geom. Anal. 2025, exponent 1/(2d). Both
  concern uniform measures on convex bodies and hyperplanes through the centroid, i.e. bound (ii) of the survey, not bound (i). Equality cases for s-concave measures at the barycentre: arXiv:2507.06759 (no stability).
- *Centre points.* The bound (i): R. Rado (1946), B. J. Birch (1959), Grünbaum (1960). The minimisers: Grünbaum's Remark (i). Lemma 3 is the textbook proof.
- *Searches.* OpenAlex, Crossref, zbMATH Open, arXiv and the web (including 2026 preprints, Zenodo, hexagonmath.org through a general search engine), for stability/near-extremal versions of the centre-point theorem, of Winternitz's/Grünbaum's inequality and of maximal halfspace depth of measures: no statement about near-minimal depth of general measures was found. New
  relative to this: Theorem 2 and Proposition 4 as statements. The ingredients are all standard. Not read: Groemer's paper, Donoho–Gasko (1992, Lemma 6.3, cited by the survey for the minimisers), Nagy's 2025 review. Some OpenAlex and Crossref queries were rate limited. A near-extremal statement may exist in the discrete-geometry literature under another name. Say "not found", not "new".

## Checks

`python3 verify.py` (exact rational arithmetic, d=2; expected output in `verify.out`; illustration only): the examples of (c) and Proposition 4, nine points in three vertex regions (Π=1/3), and 200 random near-minimisers, for which η ≤ (explicit upper bound for the distance) ≤ 4η.

*Points to check first:* the case j=d in the proof of (b); that L(H_i) equals exactly 1/(d+1) although the H_i overlap; the use of Lemma 1 for open halfspaces.

## Remarks added after the review

An independent AI referee rederived every step and found **no error; the repairs are wording only**
([report](../depthstab-review/REPORT.md)). This is not human peer review. The changes below have not been carried
out in the text above.

1. **The constant 2d in (a) is sharp for every d ≥ 2** (new, by the referee). The text only shows that the constant
   is at least d. An exact planar search reached dist/η = 4, and the referee turned it into an explicit
   (d+3)-atom example with a full proof that dist = 2dη for 0 < η ≤ 1/(3(d+1)(2d+1)). Exact computation confirms it
   for d = 2 and 3; for d ≥ 4 it rests on the referee's proof, which nobody else has checked. It should replace
   example (c). For d = 1 the constant is 1.
2. **(i) Distance bounds:** correct, including the case of exactly d regions; L(H_i) = 1/(d+1) holds because the
   overlaps carry no L-mass, and L is in M_d for all points.
3. **(ii) Structure:** correct, but the text asserts "simplex" without proof; the simplex is never degenerate, and
   the report supplies the proof (Farkas).
4. **(iii) Median not stable:** correct but elementary. A one-sided statement holds and should be added: medians
   of P are near-medians of L.
5. **(iv) s-concave case:** correct (Section 3 of [nsw-depth](../nsw-depth/PROOF.md) rechecked).
6. **Grünbaum misquotation:** confirmed against the 1960 paper and the survey's arXiv source (the published
   version of the survey was not compared); the three-discs example is right. Grünbaum's remark is only an
   "only if", which the text should say.
7. **Scope of "solved".** Problem 4 is answered for all Borel probability measures, the bound 1/(d+1) and total
   variation; for uniform measures on nested bodies total variation is exactly Groemer's quantity |KΔC|/|K|. Rates
   for log-concave or s-concave measures remain open; the verdict should state that scope.
8. **Novelty wording.** No earlier stability statement for general measures was found, but the argument is
   Grünbaum's own counting with an error term: say "not found; elementary; may be folklore".
9. **Computation by the referee:** exact arithmetic found no violation in 1,600 planar configurations (6 weightings
   each) or 30 random measures in ℝ³. The coordinating session reran the spatial script.
10. **Not checked:** Donoho–Gasko Lemma 6.3 (the publisher returned a bot-protection page); Groemer 2000, Rado,
    Birch and Nagy's 2025 review were not read.
