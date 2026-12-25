# Smooth reduced bodies in hyperbolic space have constant width

AI-generated research draft. It has not been peer reviewed.

**Source question.** M. Lassak, *Width of convex bodies in hyperbolic space*, Results Math. 79 (2024), no. 3;
[arXiv:2306.04412v4](https://arxiv.org/abs/2306.04412v4), end of Section 5, p. 11 (text checked in the arXiv version, not in the journal):
"Is it true that every smooth reduced body in H^d is of constant width? Similarly as in E^d, which is proved by Groemer [5] (compare Corollary 1 from [9]) and also as in the
version for S^d shown in Theorem 5 from [10]."

**Verdict: SOLVED (yes, for every d ≥ 2).** The proof is short. More is true: one smooth point in the right place is enough.

**Theorem.** Let R ⊂ H^d, d ≥ 2, be a reduced body and let p, q ∈ R satisfy |pq| = diam(R). If R has only one supporting hyperplane at p, then R is of constant width.

**Corollary 1.** Every smooth reduced body in H^d is of constant width. (With Lassak's Proposition 4, that bodies of constant width are reduced: a smooth body is reduced if and only if it is of constant width.)

**Corollary 2.** If a reduced body in H^d is not of constant width, then both endpoints of every diametral segment are singular boundary points.

**Not claimed.** Nothing about other notions of hyperbolic width; nothing about reduced bodies whose diametral endpoints are all singular (reduced regular triangles and rhombi exist, so some
smoothness hypothesis is needed). The input in Step 1 is a special case of a theorem Lassak published in 2024 (see Credits); it is proved again here to keep the note self-contained.

## Definitions (Lassak's)

A convex body is a compact convex set with interior points. For a hyperplane H supporting C, width_H(C) is the largest distance from H to a point of C (Lassak's Proposition 1 identifies this
with his definition by ultraparallel hyperplanes). Δ(C) is the minimum of width_H(C) over all supporting H; the minimum is attained. R is *reduced* if Δ(Z) < Δ(R) for every convex body Z ⊊ R.
C is of *constant width* if width_H(C) is the same for all supporting H. C is *smooth* if it has exactly one supporting hyperplane at each boundary point.

## Three elementary facts

**(F1)** width_H(C) ≤ diam(C) for every supporting H: if f ∈ C ∩ H and x ∈ C, then dist(x,H) ≤ |xf| ≤ diam(C).

**(F2)** If |pq| = diam(C), p, q ∈ C, then the hyperplane J through p orthogonal to pq supports C, and C ∩ J = {p}. Indeed C lies in the ball B with centre q and radius |pq|, J is tangent to B at p, and
B ∩ J = {p}.

**(F3)** Let H be a hyperplane, p a point with dist(p,H) = w > 0, h the foot of the perpendicular from p to H, and J′ the hyperplane through p orthogonal to ph. Then every point x on p's side of H with
dist(x,H) ≤ w lies in the closed half-space of J′ that contains H. Indeed ph is the common perpendicular of J′ and H, so J′ ∩ H = ∅ and every point of J′ has distance at least w from H. If x were
strictly on the other side of J′, the perpendicular segment from x to its foot x′ ∈ H would cross J′ at some g ≠ x, and dist(x,H) = |xg| + |gx′| > w.

## Proof of the Theorem

Put Δ = Δ(R), D = diam(R) = |pq|, and let J be the hyperplane through p orthogonal to pq. By (F2), J supports R at p; by hypothesis it is the only hyperplane that does. **Suppose D > Δ.**

**Step 1. There is a supporting hyperplane H of R with width_H(R) = Δ such that p ∈ H or dist(p,H) = Δ.**

For large n let p_n be the point of the segment pq with |pp_n| = 1/n, let J_n be the hyperplane through p_n orthogonal to pq, and let Z_n be the part of R in the closed half-space of J_n
containing q. For large n this is a convex body, it is different from R because p ∉ Z_n, and, as R ∩ J = {p}, the diameter of the closure of R ∖ Z_n tends to 0, so R ∖ Z_n shrinks to p.
(Otherwise there would be x_n ∈ R ∖ Z_n staying away from p; a limit point would lie in R, not strictly on q's side of J, hence in R ∩ J = {p}.)

As R is reduced, Δ(Z_n) < Δ. So there is a hyperplane H_n supporting Z_n, with closed half-space H_n⁺ ⊃ Z_n, such that all points of Z_n have distance less than Δ from H_n. All H_n meet the compact set R, so,
after passing to a subsequence, H_n → H and H_n⁺ → H⁺. Every point of R other than p belongs to Z_n for all large n. Hence R ⊂ H⁺ and dist(x,H) ≤ Δ for all x ∈ R (for x = p by continuity, p being a limit of
points of R ∖ {p}). A limit of points of H_n ∩ Z_n lies in H ∩ R, so H supports R. Therefore width_H(R) ≤ Δ, and so width_H(R) = Δ.

Suppose p ∉ H and dist(p,H) < Δ. Then there are a neighbourhood U of p and n_0 such that for n ≥ n_0 every point of U lies in the interior of H_n⁺ at distance less than Δ from H_n. For large n also
R ∖ Z_n ⊂ U. For such n all of R lies in H_n⁺ and at distance less than Δ from H_n, by compactness at distance at most some Δ′ < Δ; and H_n meets Z_n ⊂ R. So H_n supports R and width_{H_n}(R) < Δ, contrary to the definition of Δ.

**Step 2. Neither alternative is possible.**

*If p ∈ H*, then H = J, because J is the only supporting hyperplane at p. But pq is orthogonal to J at p, so dist(q,H) = |pq| = D > Δ, against width_H(R) = Δ.

*If dist(p,H) = Δ*, let h be the foot of the perpendicular from p to H and J′ the hyperplane through p orthogonal to ph. All points of R are on p's side of H at distance at most Δ from H, so by (F3) J′ supports R
at p, with R on the same side of J′ as h. Hence J′ = J. The segments ph and pq both leave p orthogonally to J, on the side of J that contains R. So they lie on one ray from p. As |ph| = Δ < D = |pq|, the point h is an interior
point of the segment pq, and the line through p and q crosses H at h (it is orthogonal to H there). So p and q lie strictly on different sides of H. This is impossible, since H supports R.

**Conclusion.** D = Δ. By the definition of Δ and by (F1), Δ ≤ width_H(R) ≤ D = Δ for every supporting hyperplane H. So R is of constant width. ∎

Corollary 1 follows because every compact set has a diametral pair and a smooth body has a unique supporting hyperplane at p. Corollary 2 is the contrapositive, applied to p and to q. ∎

## Remarks

1. The proof uses no curvature: it works word for word in E^d. There it gives Groemer's theorem in a stronger form (uniqueness of the supporting hyperplane at one diametral endpoint is enough). No novelty is claimed for E^d.
2. The point where hyperbolic space differs from E^d is the second alternative of Step 1. In E^d, both boundary hyperplanes of a minimal strip have width Δ, so each extreme point lies on a supporting hyperplane of width Δ. In H^d
   this is false (Lassak's reduced rhombus), which is why the Euclidean proof does not carry over directly. Working at a diametral point avoids the difficulty.
3. Check on a known example: for the regular triangle in H² (reduced, not of constant width) the diametral points are vertices, all singular, as Corollary 2 requires.

## Credits and literature

The question, the notions and Proposition 4 are Lassak's. Step 1 is the case e = p of Theorem 1 of M. Lassak, *Applications of equidistant supporting surfaces of a convex body in the hyperbolic space*,
[arXiv:2403.07900](https://arxiv.org/abs/2403.07900): for each extreme point e of a reduced body there is a supporting H of width Δ such that H or its equidistant surface passes through e. That paper also proves that
complete bodies in H^d are of constant width, which settles the conjecture stated after Theorem 3 of arXiv:2306.04412; it does not return to the question on smooth bodies.

Searched on 25 December 2026: web searches (including Zenodo and hexagonmath.org by general search engine), arXiv listings for "constant width" with "hyperbolic" and for reduced bodies in hyperbolic space, and the
texts of arXiv:2303.16814, 2403.07900, 2403.11360, 2410.03666, 2502.04427, 2602.19300, 2203.16636, 2011.14739 for "smooth". No answer to the question was found. OpenAlex and Crossref did not answer that day, so the list of papers citing Lassak
2024 was not read, and the journal version of the source was not opened. Because the proof is so short, an unpublished or passing remark elsewhere is possible.

## Remarks added after the review

An independent AI referee rederived every step ([report](../smoothreduced-review/REPORT.md)): **the theorem and
both corollaries are correct as written, but Corollary 1 is not a new statement, and the literature claim above
must be changed.** This is not human peer review. The changes below have not been carried out in the text above.

1. **Earlier source (required change).** Á. Sagmeister's PhD thesis (ELTE, dated 2023, defended 8 February 2024,
   doi:10.15476/ELTE.2023.318) states Corollary 1 as Corollary 7.0.6, p. 60, for ℝⁿ, Sⁿ and Hⁿ; the chapter is
   unpublished joint work with K. J. Böröczky and A. Freyer. It uses the "extended Leichtweiss width" and says
   the Lassak width would also work. "No answer to the question was found" must be withdrawn.
2. **What this text adds.** According to the referee the thesis's one-line proof has a gap in Hⁿ: when the
   extreme point lies on the equidistant side of the strip, nothing gives the width at its supporting hyperplane,
   and the rhombus shows the inference fails for general bodies. The proof above handles that case by working at
   a diametral endpoint, and the report adapts it to the thesis's width, so the answer is "yes" under both
   definitions. What can be claimed: a complete proof and a local strengthening (one smooth diametral endpoint is
   enough), not the first statement of the answer.
3. **A short note.** Step 1 is the case e = p of Theorem 1 of Lassak's arXiv:2403.07900 (Rocky Mountain J. Math.
   56 (2026), no. 5, 1357–1361), which does not mention smooth bodies. Given that theorem and Lemma 3 of
   arXiv:2306.04412 (which is fact F3 for convex bodies; cite it), the result follows in about five lines.
4. **Credit.** The reduced rhombus is due to Böröczky, Freyer and Sagmeister, not Lassak.
5. **Checks.** The definitions match arXiv:2306.04412v4, including Proposition 1. For the regular triangle, a
   long rhombus and the quarter disc (floating point) the argument stops exactly at the smoothness step; the
   referee did not verify that this particular rhombus is reduced. The proof transfers word for word to E^d and
   gives nothing false; on S^d fact F3 needs a small change and then the proof works for diameter < π/2 (nothing
   is claimed for S^d here).
6. **Literature.** Eight of the nine works OpenAlex lists as citing the source were checked; only the thesis has
   the statement. Not reached: Semantic Scholar, the Springer version of the source, the Project Euclid page of
   2403.07900, and the full Böröczky–Freyer–Sagmeister manuscript, which may contain a fuller proof.
