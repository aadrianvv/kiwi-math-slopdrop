# Mahler's conjecture on the volume product — status

*AI-generated research draft, 22 December 2026. Not peer reviewed.*

## Verdict: ALREADY SETTLED IN THE LITERATURE. Nothing new is proved here.

Both conjectures are proved, with equality cases, in every dimension, in two
manuscripts released by OpenAI and dated 22 September 2026. The brief's targets
(symmetric case for n = 4, general case for n = 3, further special classes) are
all covered. No PROOF.md is written, because a rederivation would not be new.

**Question** ([Fradelizi–Meyer–Zvavitch survey](https://perso.math.u-pem.fr/fradelizi.matthieu/pdf/volume-product.pdf)).
For convex bodies K in R^n, n >= 1:

- (Symmetric) If K = −K, then |K| |K°| >= 4^n/n!, with equality exactly for
  invertible linear images of Hanner polytopes.
- (General) min over z in int K of |K| |(K−z)°| is at least (n+1)^{n+1}/(n!)^2,
  with equality exactly for simplices.

## References

| Result | Source |
|---|---|
| Symmetric, all n, with equality | [The symmetric Mahler conjecture and its equality cases](https://github.com/openai/math/tree/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026), Theorem 1.1 |
| General, all n, with equality | [The Mahler Conjecture for General Convex Bodies](https://github.com/openai/math/tree/main/preprints/The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026), Theorem 1.1 |
| General, n = 3, with equality (independent, earlier) | Chen–Li–Xi–Xu, [arXiv:2605.09334](https://arxiv.org/abs/2605.09334), May 2026 |
| A strengthening of the symmetric case (weight (1−τ⟨x,y⟩)^{−n−1}; τ = 0 is Mahler), with equality | Fradelizi–Lin, [arXiv:2612.35348](https://arxiv.org/abs/2612.35348), 21 December 2026, Theorem 1.1. Builds on the symmetric manuscript; the authors say that they verified and revised the argument |
| Lean statements | [scope note](https://github.com/openai/math/blob/main/lean/docs/087.md), files `MahlerConjecture`, `SymmetricMahlerEquality`, `GeneralMahler` in `lean/ComparatorChallenges/` |
| Lean checks by a third party | [comparator run of 25–26 October 2026](https://github.com/mathcommunity/oai-math-revised/blob/main/docs/LEAN_CHECKS.md) |

None of the all-dimensional manuscripts was found in a refereed journal. A web
search found no reported gap. [arXiv:2610.09990](https://arxiv.org/abs/2610.09990)
(October) still words its use of the result conditionally.

## What was checked here

**1. The symmetric proof: read line by line (Sections 2–8). No gap found.**
Its skeleton, with the points tested:

1. *Lens* (Lemma 3.1). F(z) = (8/π²) Σ (−1)^j z^{2j+1}/(2j+1)² maps the disk
   conformally onto {|Re| < λ(Im), |Im| < 1} with λ concave, and sends uniform
   angle to (independent fair sign, uniform height in [−1,1]).
2. *Mass bound* (Lemma 4.1). If f : U → C^N has an isolated zero with
   non-degenerate homogeneous leading part of degree k, then
   Σ_I ∫_{|f|<1} |det ∂f_I|² >= (πk)^d/d!. This is Stokes plus homotopy to |z|^{2k};
   the constant agrees with f = (z_1^k,…,z_d^k).
3. *Feasible bases* (Lemma 5.1). Apply 2 to f = (F^{-1}(b_j z)^k)_j and let k → ∞.
   After ρ = |u|^k the factor k^d cancels, and reverse Fatou gives S = Σ_I P_I >= 1.
   Only the upper semicontinuous direction is needed, so boundary ties do no harm.
4. *Real identity* (Proposition 6.1). Uniform heights and signs have density 4^{−d}, so
   S = (d!/4^d) ∫_A |Σ_X| dX. The simplices in Σ_X lie in A° and have disjoint
   interiors for a.e. X, by unique maximisers. Hence 4^d/d! <= |A||A°| for
   symmetric polytopes, and by approximation for all symmetric bodies.
5. *Equality* (Sections 7–8). Pass to K ⊕₁ [−1,1]. The missing volume tends to 0,
   compactness gives a common witness, and λ(1−δc)/λ(1−δ) → c yields a metric median
   for every triple in the norm with unit ball K°. The Hansen–Lima theorem
   (3.2 intersection property implies Hanner) finishes. That theorem was taken as
   cited; it was not reread.

**2. Numerical test.** `check_lens_identity.py` estimates S by two routes and compares
with R = (d!/4^d)|A||A°|. The claim 1 <= S_phase = S_real <= R holds within Monte
Carlo error (about 0.01, larger for d = 4) on 14 bodies with d = 2, 3, 4. Floating
point, a sanity check only.

    python check_lens_identity.py     # needs numpy, scipy
    lambda(0)=0.74245375  F(1)=0.74245375
    hexagon                S_phase=1.0566 S_real=1.0532 R=1.1250
    3-cube                 S_phase=1.0000 S_real=1.0000 R=1.0000
    ...

**3. Lean statements compared with the conjectures.** The public site says that nobody
has done this comparison, so it is recorded here. The three statements are faithful:

- hypotheses are only: n >= 1, K compact, convex, nonempty interior (and −K ⊆ K in
  the symmetric files);
- the volume is Lebesgue measure on `Fin n → ℝ` or `EuclideanSpace`. `toReal` cannot
  hide an infinity, because every polar taken is about an interior point (0 is
  interior when K = −K), hence bounded;
- `volumeProduct` is an `sInf` over a nonempty set bounded below by 0, so it is the
  true infimum;
- `IsHanner` is generated by centred intervals, products and ℓ₁-joins, and equality is
  stated up to a linear equivalence;
- simplex means the hull of n+1 affinely independent points.

The three published logs end "Lean default kernel accepts the solution", with only
`propext`, `Quot.sound`, `Classical.choice` permitted and an empty
`definition_names`. The statement files were identical in the two repositories today.

## Not checked

- The proof of the **general** theorem (about 4100 lines of extracted text; Gaussian
  projections on a cone, computer-assisted scalar inequalities) was read only through its
  introduction and strategy. For it, the evidence is the Lean kernel check of a
  statement that was compared here.
- Lean was not rerun locally (not installed here); the logs are third-party.
- The proof of Fradelizi–Lin was not refereed; only the theorem and overview were read.

## The earlier notes in this repository

`research/major-open-problems-2026-12-16/mahler/` does not attack the global inequality.
Its four files construct **non-global strict local minima** of the volume product
(signed permutation matrix bodies, Hansen polytopes, a path-plus-threshold family,
and unconditional examples). Two of them already cite the symmetric manuscript. The global
theorem does not contradict them: their bodies have volume product above 4^n/n!.
They were not rechecked, and nothing here uses them.

## What remains open nearby

Not attempted; no novelty search was made for these.

- The general (simplex) case of the Faifman–Vernicos–Walsh conjecture on Funk balls.
  Fradelizi–Lin settle only the symmetric case.
- Sharp stability in all dimensions: distance to a Hanner body or simplex bounded by a
  power of the volume-product deficit. The compactness step in Section 7 of the
  symmetric proof gives no rate.
