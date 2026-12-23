# STATUS — Klee K19, second problem (J. W. Green)

*AI-generated research draft, not peer reviewed.* **Verdict: SOLVED, answer YES in every dimension n ≥ 1.** The proof is in `PROOF.md`.

## The source, verbatim

[Retyped edition, printed pp. 52–53](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56). Formulas are transcribed into plain text.

> **K19 Angular Diameter and Width of Plane Convex Bodies**
>
> PROBLEM: Study the class of plane convex bodies C in terms of the θ-diameter D_θ(C) and the θ-width W_θ(C). In particular, determine the greatest lower bound of the quotient D_{π/2}/D_0.
>
> When C is a plane convex body and 0 ≤ θ < π, the θ-diameter D_θ(C) (resp. the θ-width W_θ(C)) is defined as the length of the longest (resp. the shortest) chord of C which joins two rays of support enclosing an angle of θ. Thus D_0 and W_0 are the ordinary diameter and width, and C is of constant width if and only if D_0(C) = W_0(C). It would be interesting to study the sets of constant θ-width – those for which D_θ = W_θ. In [1,3], J. W. Green has established some relationships among the functions D_{π/2}, W_{π/2}, D_0, and W_0, showing that
>
> D_{π/2}/D_0 > (√7−1)/3, D_{π/2}/W_0 ≥ 1/√2, W_{π/2}/D_0 ≤ 1/√2, and W_{π/2}/W_0 < 1,
>
> with equality in either case only for the circular disc. He shows further that each of the last three bounds is the best possible, but that the first is not. He conjectures in [3] that D_{π/2}/D_0 ≥ 1/2, but has informed us recently that a counterexample has been found by R. H. Sorgenfrey. It remains, then, to determine the greatest lower bound of the quotient D_{π/2}/D_0.
>
> Let us mention here another problem, related to those above only in that it too was proposed by Green [2]:
>
> PROBLEM: Suppose F is a family of subsets of Eⁿ which includes each intersection of a subfamily of its members, each translate of one of its members, and each point-reflection of one of its members. Then if F includes some nonempty bounded open set, must F include some nondegenerate convex sets?
>
> References
> [1] John W. Green, A note on the chords of a convex curve, Portugalias Math. 10 (1951), 121–123.
> [2] ———, On families of sets closed with respect to products, translations, and point reflections, Anais Acad. Brasil. Ci. 24 (1952), 241–244.
> [3] ———, On the chords of a convex curve II, Portugalias Math. 11 (1952), 51–55.
>
> **Comments by Grünbaum (K19)**
>
> The only paper I was able to find that appears to be (rather remotely) related to Problem K-19 is Santaló's [San55]. It is not completely clear what is established; in the review by H. Busemann (MR0082692) an equation is said to be an inequality.
>
> On the other hand, the problem from Green [Gre52] mentioned at the end has had an affirmative solution in the 2-dimensional case, see Eggleston [Egg71]. The higher-dimensional case seems still to be open; I conjecture that the answer is negative for all dimensions ≥ 3.
>
> References
> [Egg71] H. G. Eggleston, Intersections of open plane sets, Studies in Pure Mathematics, Presented to Richard Rado, Academic Press, London, 1971, pp. 53–57.
> [Gre52] J. W. Green, On families of sets closed with respect to products, translations, and point reflections, Anais Acad. Brasil. Ci. 24 (1952), 241–244.
> [San55] L. A. Santaló, On the chords of a convex curve, Rev. Uni. Mat. Argentina 17 (1955), 217–222.

## Meaning of the terms

* "nondegenerate" is not defined in the source, and Klee does not say what Green proved. The proof gives a convex member with nonempty interior, so every reading is covered.
* "each intersection of a subfamily": arbitrary subfamilies. With finite ones only, the answer is no in every dimension (PROOF.md, Section 5), which would contradict the planar theorem credited to Eggleston.
* Empty intersection / whole space: irrelevant; only nonempty subfamilies are used and the member found is bounded.
* "point-reflection": x ↦ 2c − x. Not needed in the proof.

## Literature search (23 December 2026)

Web search (general, and restricted to hexagonmath.org and zenodo.org), OpenAlex, Crossref. No solution for n ≥ 3 found; the only K19 item found concerns the first problem
(zenodo.org/records/25437962). Not reached: full texts of Green 1952 and Eggleston 1971 (no online copy found); zbMATH Open API (502 errors, two attempts); MathSciNet (not tried). An arXiv abstract query for "intersections of translates" with "convex" returned three papers on ball-bodies/spindle convexity, none on this problem (titles only read).
hexagonmath.org's own search page was not queried.

## Route

Looking for a counterexample, saddle-shaped boundaries and balls with chords (line segments) removed were analysed on paper. Both fail: intersecting over translates by a flat disc in the
directions in which the complement curves away leaves a locally convex region. Taking that disc of maximal dimension gave the general proof.

## Check script

`python check_saddle_example.py` (numpy; a few minutes; floating point, not part of the proof). Output:

```
global: samples 400000, in intersection 5, in predicted convex set 5, disagreements 0 (max depth 0.0e+00)
medium: samples 200000, in intersection 728, in predicted convex set 728, disagreements 0 (max depth 0.0e+00)
local: samples 40000, in intersection 19594, in predicted convex set 19594, disagreements 0 (max depth 0.0e+00)
translates used: 12920  from erosion: 3482
```
