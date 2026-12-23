# Brezis, Open Problem 5.5: already answered in the literature (preprint)

AI-generated research note. Not peer reviewed.

**Verdict: NOT SOLVED HERE. The full question is answered in H. Tao and W. Zou, *Sharp Regularity Thresholds for
Determining the Winding Number from Fourier Moduli*, [arXiv:2612.23661](https://arxiv.org/abs/2612.23661) (v1, 15 December
2026).** It is an unrefereed preprint. Work stopped when it was found, as the brief requires. There is no PROOF.md, and
nothing below is claimed as new.

## Exact source statements

H. Brezis, *Some of my favorite open problems*, Rend. Lincei Mat. Appl. 34 (2023) 307–335
([file](https://ems.press/content/serial-article-files/40170)), §5, pp. 322–324. Here a_n(f) are the Fourier coefficients.

> **Theorem 5.4 ([10]).** There exist two functions f, g ∈ C(S¹;S¹) such that |a_n(f)| = |a_n(g)| ∀n ∈ Z, and deg f ≠ deg g.
>
> The construction of Bourgain–Kozma in [10] is quite elaborate and it would be desirable to find a simpler one.
>
> **Theorem 5.5 ([17, Corollary 2], [26, Corollary 12.3], and [45]).** Assume that f, g ∈ W^{1/3,3}(S¹;S¹) satisfy
> |a_n(f)| = |a_n(g)| ∀n ∈ Z, then deg f = deg g. In particular, the conclusion holds if f, g ∈ C^{0,α}(S¹;S¹) with α > 1/3.
>
> [...] Note also that there is a wide "gap" between the positive result in Theorem 5.5 and the counterexample by
> Bourgain–Kozma in Theorem 5.4. It is not known whether W^{1/3,3} is the sharp borderline.
>
> **Open Problem 5.5.** What happens to Theorem 5.5 when f, g ∈ W^{1/p,p}(S¹;S¹) with p > 3 (resp., f, g ∈ C^{0,α}(S¹;S¹)
> with α ≤ 1/3)? The problem is open even under the stronger assumption that f ∈ W^{1/p,p} with 2 < p ≤ 3 and
> g ∈ W^{1/q,q} with q > 3 (resp., f ∈ C^{0,α} with α > 1/3 and g ∈ C^{0,β} with β ≤ 1/3).

J. Bourgain, G. Kozma, *One cannot hear the winding number*, JEMS 9 (2007) 637–658, pp. 638–639:

> It is conjectured that one can hear the winding number in the class W^{1/p,p} for any p.
>
> Another interesting question which we cannot address at this time is whether one can strengthen |f̂(n)| = |ĝ(n)| to
> f̂(n) = ±ĝ(n).

## What arXiv:2612.23661 states

- **Theorem 1.1.** For 1/3 ≤ α < 1/2 and β = 1 − 2α there are f ∈ C^{0,α}(T,S¹), g ∈ C^{0,β}(T,S¹) with deg f = 1, deg g = 0
  and |f̂(n)| = |ĝ(n)| for every n. The pair can also satisfy f̂(n) = ĝ(n) for n ∉ 6Z and g ∈ W^{1/q,q} for all finite q > 3.
- **Theorem 1.2.** (i) For 0 < β ≤ α ≤ 1, equal moduli force equal degree for every pair in C^{0,α} × C^{0,β} if and only if
  2α + β > 1. (ii) For 1 < p ≤ q < ∞, the same holds on W^{1/p,p} × W^{1/q,q} if and only if p ≤ 2 or q ≤ 3.
- **Corollary 1.3** treats the mixed pairs C^{0,a} × W^{1/q,q}.

| Goal set for this folder | Answer in the preprint |
|---|---|
| C^{0,α}, every α < 1/3, and W^{1/p,p}, every p > 3 | counterexamples exist |
| Endpoint C^{0,1/3} | counterexample (α = β = 1/3 in Theorem 1.1) |
| Mixed regularity, second sentence of the problem | complete criterion in both scales |
| f̂(n) = ±ĝ(n) (Bourgain–Kozma) | not addressed |

So the draft `research/brezis-hearing-degree/TRANSLATED-WAVES.md` (α ≤ 3 − 2√2) is superseded in range. It is consistent
with the criterion, since 3α ≤ 1 there. It was read here but not independently re-refereed.

## How far the preprint was checked

One careful reading of all sections, not a referee report. No error was found.

- **Positive half in the Hölder scale: checked in full.** Let ψ_t = kt + Δ_tψ be the small real increment of the lift, with
  mean kt, k = deg u. Then |k − Im A_u(t)/t| ≤ |t|⁻¹ mean|ψ_t|³/6 ≤ C |t|⁻¹ ‖Δ_t u‖_∞ ‖Δ_t u‖₂². Equal moduli give
  A_f = A_g and ‖Δ_t f‖₂ = ‖Δ_t g‖₂ ≤ C|t|^α, so |deg f − deg g| ≤ C(|t|^{3α−1} + |t|^{2α+β−1}) → 0 if 2α + β > 1.
- **Counterexample, structure followed:** an initial finite family of profiles whose total autocorrelation difference R
  vanishes to high order at 0; exact cancellation of R by one-sided convolution factors b ∗ w, using a random phase (decay) and
  a deterministic phase |ξ|^{1−d} (vanishing at the origin); removal of cross terms by v = K ∗ d with K skew-adjoint on Z_Q.
- **Constants and identities checked numerically** (`check_constants.py`, floating point): the integral in (3.27), the
  integral and the cubic mean behind (3.10), and the skew-adjoint identity (5.4).
- **Accepted on reading only; a referee should look here first:** Lemma 3.2 (two large equal frequencies, m = 4 and m ≥ 5),
  Lemma 4.1 (bound uniform in all linear and quadratic coefficients), and Lemma 5.2 (nonzero curvature and uniform bounds at
  the vacant positions). No Fourier pair (f, g) was computed from the construction.

Run: `python check_constants.py` (numpy, mpmath). Expected: 1.90954250488 twice; 0.693147180560 twice; two errors below 1e-10.

## Literature search

- Found through OpenAlex ("one cannot hear the winding number" and works citing Brezis 2023). Also opened:
  [arXiv:2607.23598](https://arxiv.org/abs/2607.23598) (Cieszyński) and [arXiv:2607.25862](https://arxiv.org/abs/2607.25862)
  (Frank–Ivanisvili). Both settle Problem 5.6, not 5.5; the latter still lists 5.5 as open (July 2026).
- Zenodo API and a web search restricted to hexagonmath.org and zenodo.org: nothing relevant. hexagonmath.org's `/search` page
  was not used.
- Not opened: Kahane's papers; Brezis–Mironescu, *Sobolev Maps to the Circle*, Chapter 12; zbMATH.

## What is left

The coefficientwise question f̂(n) = ±ĝ(n) is a different question from Open Problem 5.5 and was not attempted here. Its
status in the literature was not searched separately.

Credits: Brezis; Brezis–Nirenberg (VMO degree); Bourgain–Kozma; Kahane; Tao–Zou for the solution; the repository draft for the
earlier partial range.
