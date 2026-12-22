# Referee report on `pettysum/PROOF.md`

AI-generated referee report; it is not a human peer review. 22 December 2026.

**Claim reviewed.** For all integers a, b ≥ 1, E^a ⊕_1 E^b (norm |x| + |y|) contains a + b + 1 points at pairwise distance 1.

## Verdict: CORRECT

No gap and no false step found. Each step was rederived by hand, the computer-assisted part was replaced by an independent certificate, and the
whole construction was rebuilt with independent code. Only the optional presentation remarks at the end remain.
No earlier solution was found, but the priority search has limits (section 8).

## 1. Statement
Checked in the texts of arXiv:1702.00066 (section 3) and arXiv:1811.04783. Both quotations are accurate. Lin: "It is not known whether ...
has maximum size at least ... a+b+1 for all pairs of a and b". Lin proves a = 1; b = a; b ≡ 0, 1, a (mod a+1); every pair satisfying the paper's
inequality (1); all a ≤ 27 (by computer); and b ≥ a²+a. The first open spaces are E^28 ⊕ E^40 and E^29 ⊕ E^39. The theorem proved is that question.
It does not prove Petty's conjecture in general, and it says nothing about upper bounds; the draft states both limits.

## 2. Join lemma: correct
- Within a block, distances are unchanged. Between blocks, the squared x-distance is (r_i²+ζ_i²)+(r_j²+ζ_j²) = w², and the squared y-distance is
  s²+s² = h_c². The sum is w+h_c = 1. This uses that both parts are spherical and that all blocks have the same s. With unequal s the needed
  x-distances would differ from pair to pair, which is exactly Lin's obstruction.
- Dimensions: Σ(A_i−1) from the x-parts plus k−1 for the affine hull of the k points ζ_i e_i gives ΣA_i−1. The y-dimensions add to ΣB_i.
  There are Σ(A_i+B_i) points, so the "+1" is right. The joined set is again spherical in both factors (the centre in x is the projection of 0 onto the affine hull).
- ζ_i is real exactly when r_i ≤ (1−h_c)/√2, which is the second half of "c-good".

## 3. Reduction: correct
b = a: a clusters of size 2 plus the point (height √(1/4−r²), y = 0); dimensions (a,a), 2a+1 points. For b ≥ a+1: c ≥ 2, 0 ≤ β ≤ a, α ≥ 1,
and (a+1,b) = α(1,c−1)+β(1,c). Splitting off l blocks leaves β' ≤ β_0−1, so at most 4 for c = 2 and at most 5 otherwise. a ↔ b is a symmetry.
The integer bookkeeping was also run on all 172,620 pairs with a ≤ 120, a < b < 1500 (`margins.py`).

## 4. Special blocks for c = 5 and c ≥ 7: correct
Rederived: the four families of eigenvalues, z = −2Rζ−3R²e^{−2iθ}, |ζ|² = 5−4cosψ, σ = 4cos(ψ/2), (4), (5) and (6). Points worth recording:
- H is strictly increasing in R on [0,1/(3q)] and exceeds 1/q at the right end, so R(θ) is unique and continuous. q is fixed for each c, so no uniformity in c is needed.
- The kernel of D on 1^⊥ has dimension exactly 2 for every θ (|z| > 0, and the ε-eigenvalue is below −0.64). So the y-dimension is 6q−3 along the whole path.
- End signs: 1/(2q) < 1/c at θ = 0, and 1−2s² ≥ 1/c at θ = π/6. The constant is 0.62200847. For even c the general estimate needs q ≥ 6; the
  separate treatment of c = 8 (q = 5) is right (0.196466 < 0.2). The method does not cover c = 6 (q = 4), which is why that case is certified.
- r ≤ (1−h_c)/√2: the equivalence with 2√2R−2R² ≤ 1/c is right. The bracket is at least 3.2876 against 2√2 = 2.8284, a better margin than the
  text's "> 2.829" suggests. Numerically r/bound is at most 0.914 over c = 2..40.
- Types: β_0 = 6q−3c, i.e. (α_0,β_0) = (0,3) for odd c and (−3,6) for even c.

## 5. Certified blocks c = 2, 3, 4, 6: correct
- `verify_blocks.py` read line by line. The Newton phase only chooses the midpoint; everything after it is ball arithmetic. The test is the Krawczyk
  operator with derivatives over the whole box. Strict containment gives a zero of F and also the invertibility of the preconditioner. NaN balls fail
  the comparisons, so they cannot produce a false pass. The inequalities are tested on the whole box.
- The equations are the right ones. For c = 3, 4, 6: kernel of dimension 2 from characters ±1, all others negative, row sum n(1−1/c). For c = 2: all entries of
  M_0 and M_1 were rederived from the Gram matrix of u_λ, f_λ; characters ±1, ±2 each have a one-dimensional kernel, giving rank 14−4 = 10. The lemma
  "De = 1 implies radius² = 1/(2E)" is right, and E = 2 gives s = 1/2.
- Rerun: ALL CERTIFIED, with the output printed in the draft.
- Independent certificate `recertify.py`: starts from raw coordinates, forms the distance matrix and its character blocks by summation, uses different
  equations (det = 0 with trace < 0 instead of A+|B| = 0; Cramer's rule for e) and different automatic differentiation (`arb_series`). It certifies
  all four blocks at the same parameters, and also checks 0 < θ < π/(2m).

## 6. Lemma 2: correct
w²+w'²−2g² = 4G−2(h+h') = (h'−h)²/(G+(h+h')/2) checked. The sufficient bound on β is 4.2875 (c = 2) and 12.31 (c = 3), and it increases afterwards.
The unsimplified condition ζ² > 0 was also checked in ball arithmetic for c = 2, β = 4 and for 3 ≤ c ≤ 400, β = 5. For c = 2, β = 5 it fails (−5.5·10⁻⁴) with
the worst-case radius, so β_0 = 5 is the largest block size this lemma allows for c = 2; the proof uses exactly that.

## 7. Independent assembly
`assemble.py`, written from the text and not from the author's code, builds the points in exactly a and b coordinates and checks all distances.
- 864 pairs (a ≤ 18, a ≤ b < 5a+8, and b = 9a+4, 13a+11): worst distance error about 1·10⁻¹⁵.
- (28,40), (29,39), (29,40), (30,44), (57,85), (28,28), (45,46), (31,113), (25,180), (12,400): errors below 2·10⁻¹⁵.
- For every c = 2..40, one special block together with the maximal number β_0−1 of leftover clusters: worst error 2.4·10⁻¹⁵.
- The author's `float_assembly.py` was also rerun and passes (error 7.5·10⁻⁹, a rounding artefact of how that script embeds the points).
These are floating-point sanity checks, not part of the proof.

## 8. Priority
No published or posted solution was found. Searched on 22 December 2026:
- Web searches (question, Karasev, Lin, Swanepoel, Petty, 2026); arXiv abstract search for "equilateral" with normed/Petty/Euclidean spaces, newest first.
- Zenodo phrase searches ("equilateral set(s)", "Petty's conjecture", "equidistant points", "Karasev", "equilateral simplices").
- hexagonmath.org's own search ("equilateral" 29 works, "Petty" 3, "equidistant" 7, "Karasev" 0), titles read.
- Citations of Lin's paper: Crossref count 0, Semantic Scholar empty.

This is an active area, so posting soon matters. Neighbouring work, none of which covers E^a ⊕_1 E^b for all a, b:
- Petty's conjecture in dimension 5: K. Yang, arXiv:2610.39967, and L. Chalmers (ResearchGate manuscript; Lean, Zenodo 23683864). Covers a+b = 5 only, already known here.
- Subspaces of L_p, 2 ≤ p ≤ 4: L. Chalmers, Lean, Zenodo 23565543 (apparently the preprints.org manuscript 202610.2426 that the draft could not open;
  I could not open it either). E^a ⊕_1 E^b contains ℓ_1^2, so it is not strictly convex and embeds in no L_p with 1 < p < ∞; that work does not cover it.
- Kusner's conjecture for ℓ_1^n: Chalmers–Ziegler (hexagon 2612.02163, Zenodo 25167977) and Swanepoel (hexagon 2612.02371). Both texts were searched for Karasev, Lin and Petty: no mention.
- Size of equilateral sets in ℓ_p^n: S. Lepsveridze, hexagon 2612.04059. Text searched, no mention of Karasev or Lin.
- Luojun, "Equidistant sets for additive kernels", Zenodo 22272460: the abstract gives upper bounds only.

## 9. Not checked
- The correctness of python-flint/Arb itself.
- MathSciNet, zbMATH, Google Scholar; the preprints.org page (blocked); the full text of the Chalmers ResearchGate manuscripts. Hexagon and Zenodo works were
  mostly screened by title or abstract. An OpenAlex citation query gave no usable result.

## Optional remarks for the author (no effect on correctness)
1. Section 4, c = 3, 4, 6: say that the certified θ satisfies 0 < θ < π/(2m) (true; the program does not test it).
2. Section 3: the last bracket is ≥ 3.28; "2.829 > 2√2" looks needlessly tight.
3. Section 4: state in one line that strict Krawczyk containment also gives an invertible preconditioner.
4. Section 6: replace "failed download" for the L_p work by the Zenodo record above, and mention Chalmers next to Yang for dimension 5.

## Files
`recertify.py` (independent certificate, seconds; prints `True` last), `margins.py` (constants and bookkeeping), `assemble.py` (floating test, about 1 minute).
Run each with the shared Python (python-flint, numpy, scipy).
