# Referee report on `floatsmooth/PROOF.md`

*AI-generated referee report. Not human peer review. Nothing in `floatsmooth` or `nsw7` was edited.*

## Verdict

No mathematical gap was found in the five theorems, after rederiving every step by hand and testing the main ones
numerically. One repair is **necessary**: the definition of "strictly s-concave" quoted from the thesis is, read literally,
satisfied by **no measure at all**. Theorem 2 as stated is therefore vacuous until the definition is repaired. With the natural
repair the proof works word for word and the class is large. One prior result is missing from the credits.

| Statement | Verdict |
|---|---|
| Lemma A (key lemma) | correct |
| Theorem 1 (criterion for C¹) | correct (one convention to state; the "two exceptional points" are not needed) |
| Theorem 2 (strict case, answers Q1) | correct **with a stated repair** of the definition (point 7) |
| Theorem 3 (C^{1,1}) | correct (one detail to add for d ≥ 3) |
| Theorem 4 (C^{k+1}) | correct |
| Theorem 5 (counterexample) | correct, and confirmed numerically for the positive density. The parenthetical variant is mislabelled "compactly supported" |

Scope. Q1 is answered, under the repaired definition. For Q2 the C¹ half is answered inside the symmetric (−∞)-concave class.
The C² half is **not**: Theorem 4 is only a sufficient condition. The headline "Q2 answered inside the class" should say so.

## The numbered points

### 1. Step 2 of Lemma A (matching ODE, c = 1): correct

For r < r* we have m(r) < m̃(t₁), and m̃ is strictly increasing, so t_n(r) → t(r) ∈ (0,t₁) and κ_n → κ. Fatou applies because
Φ_{β_n} ≥ 0. At β = 2, Φ₂ = (rκ/√t − √t)² + (t/(κ√r) − √r)² (expanded and checked), so κ = t/r almost everywhere, hence everywhere by continuity.
From r a^{−2}dr = t b^{−2}dt we get t′ = (r/t)(b/a)² = t/r, so t = cr on the interval (0,r*). Then b(cr) = c·a(r). As r → 0 both
sides converge, because z ∈ U and a, b are continuous at 0 with the common value G(z) > 0. So c = 1. The limit r → 0 is
legitimate exactly because z is an interior point of U, and that is proved in Step 1: every closed half-plane with z on its boundary has mass ≥ δ.

### 2. Step 3 (escape of mass): the argument does control it

The proof never passes to the limit in the centroid condition or in a full first moment. It uses only (a) convergence of m_n, m̃_n on compact
subintervals and (b) nonnegativity of the integrands, so no uniform integrability is needed.
If r* < r₁ then m̃(t₁) = m(r*) < ∞ and t₁ = r* < ∞. For r ∈ (t₁,r₁) the matched t_n(r) lies beyond t₁ + ε, possibly
tending to infinity. There b_n(t) ≥ k_n t with k_n → ∞ (b_n(0) is bounded, b_n → ∞ at t₁+ε/2, and b_n is convex), so t_n/κ_n → 0 **uniformly in how large t_n is**.
Bound (2) then gives liminf Φ ≥ r. I rederived (2):
Φ ≥ (β−1)(r+t) − βt/κ − (β−1)r^{1−θ}t^θ ≥ (β−1)(θr+(1−θ)t) − βt/κ ≥ r − βt/κ. The mirrored case r₁ < t₁ works since
m(r₁) = m̃(r₁) < m̃(t) for t > r₁. The case r₁ = t₁ = ∞ causes no trouble.

### 3. Step 5 (boundary layer): correct

* The layers R_n, T_n exist because a_n → a ≤ A uniformly on [0,r₁−ε], a_n(r₁+ε) → ∞ and a_n is convex. The slope there is ≥ 1/(4ε) for every ε.
* In Case A only the one-sided bound t_n(r) − r ≤ o(1) is available, and only that is used. In Case B only r − t ≤ o(1) is
  available, and the sign of ∇H·ω^⊥ = −b′ is right.
* Limits of the unit gradients are outer normals of U at x₁. e·ω^⊥ > 0 follows from z ∈ U, and e·z ≥ 0 from x₁−2z ∈ cl U.
* The lower bound (r₁²/2)η∫_{A+1}^{A+2} y^{−β−1}dy does not tend to 0, so e·z = 0 for some normal e, which is the claim.
* It suffices to treat one of the two segments, since they are reflections of each other in 0.

My script `check_limit.py` shows that the layer really matters. For the uniform measure on the disc the whole limit of (1) comes
from the layer (interior part → 0). For a square and a line through two opposite sides, layer and interior both vanish.

### 4. The identity (1): correct

Rederived from nsw7, Steps 3–5: (q+q″)ρ = β∫s²a^{−β−1}∂_ωH; X_s+X_{s′} = 2qω+(2q′+s+s′)ω^⊥;
2q∂_ωH = a(s) − a(s′) − (2q′+s+s′)a′(s) + D; the 2q′ term integrates to 0 by the centroid condition; and
βJ = ∫Φ dm with boundary term E = O(r^{3−2β}) → 0 for quadratic growth. All steps check.

Own numerics (`check_identity.py`). The left side is computed only from half-plane masses and differences of q, so it does not use any formula of the proof
(the author's part A compares two formulas from inside the proof). Eight cases agree to all 7 decimals printed: a smooth non-elliptic norm with asymmetric chords (β = 2.3
and 2.05) and polygonal norms (β = 2.05, 2.2, 2.4). In all of them Φ, D⁺, D⁻ ≥ 0.

### 5. Passage to the limit: correct

* F_n → F in L¹; H_n → G locally uniformly **in U** and H_n → ∞ locally uniformly off cl U; q_n → q uniformly on the circle;
  q_n′(φ_n) → q′(φ) at points where q is differentiable; q_n+q_n″ → q+q″ only weakly as measures.
* Weak convergence suffices to select φ_n → φ with (q_n+q_n″)(φ_n) → 0 at every φ inside an arc where q+q″ = 0: the masses of
  shrinking arcs tend to 0, and the functions are nonnegative.
* Identity (1) itself does **not** pass to the limit (see the disc in point 3), and the proof does not claim that it does. The equality case
  survives because each of the three nonnegative integrals tends to 0 separately and Fatou is applied to each.
* Step 2 of Theorem 3 (planes varying with k) is sound: marginal densities depend continuously in L¹ on the frame. The constant c is obtained by
  compactness, so it is not explicit.

### 6. Theorem 5: confirmed

By hand: η is convex and even with |η′| ≤ ½, so μ is convex and nondecreasing in each variable, and G is convex and even. G = √(1+y²) for |x| < 3/2, so |x| causes no
singularity at 0. On the lines used, G(p−2λz) = √(1+y²).

There is also a direct proof that does not use Theorem 1. Where the lines run, the tail in x is T(y,X) = e^{−√(1+y²)}(C(y) − X) with C even, so
{x > a − y tan φ} has mass ∝ ∫e^{−√(1+y²)}(C(y) − a + y tan φ)dy, and the φ-dependent term is odd in y.

Numerically (`check_thm5.py`, positive density with an explicit η, two-dimensional quadrature of e^{−G} itself):

| a | mass at φ = 0, 0.2, 0.5, π/4 | mass at φ = 1.2 |
|---|---|---|
| 0.05 | 0.493225625914 (all four) | 0.495523924718 |
| 0.25 | 0.466128129569 (all four) | 0.477639557398 |
| 0.45 | 0.439030633225 (all four) | 0.459834493001 |

The chord centroid stays at (a,0) up to 10⁻¹⁶ for |φ| ≤ π/4 and moves away beyond that. So there is a genuine corner for every δ in
(δ(½), ½), which here contains (0.4391, 0.5). A random midpoint test of convexity (2·10⁶ pairs) gave no violation above 1.1·10⁻¹².

*Slip.* The variant k(x)h(y) in the last parenthesis is **not** compactly supported: k is positive on all of ℝ, so the support is the
strip |y| ≤ 1. The rest of that remark is right (w·e^{−1/w} is convex, and (a,0) is a corner for 0 < a < 1).

### 7. "Strictly s-concave": the literal definition is empty; repair

The thesis (p. 10) states s-concavity "for all non-empty Borel sets A, B ⊆ ℝ^d and all λ ∈ [0,1]" and then: "We say that P is strictly
s-concave if the inequality above is always strict whenever A ≠ B." Literally no probability measure satisfies this:

* λ = 0 always gives equality;
* for every λ ∈ (0,1), take A = ℝ^d and B = ℝ^d∖{x} with P({x}) = 0. Then A ≠ B, λA+(1−λ)B = ℝ^d, and all three masses are 1.

So Theorem 2, which refers to "strictly s-concave" in the quoted sense, is vacuous as it stands, and PROOF.md does not notice this.

**Repair.** Replace the definition by

> (S) the inequality is strict for all λ ∈ (0,1) and all open convex A ≠ B of positive measure.

This is weaker than any sensible reading over Borel sets modulo null sets, so the theorem becomes stronger. **The proof of Theorem 2 is unchanged**: its sets
A = T_E^{−1}(D), B = T_E^{−1}(D−2z) are open, convex, different, and of equal positive mass, and it uses one λ in (0,1). If one restricts (S) to *compact* convex sets, the proof still
works for d = 2. For d ≥ 3 the cylinders are unbounded, and I did not prove that version.

**The class (S) is non-empty and natural.** Let f = g^{−d} with g strictly convex on U. Let A, B be open convex with 0 < P(A) ≤ P(B) and k = P(B)/P(A) ≥ 1.
Let T be the Knothe map carrying P|_A/P(A) to P|_B/P(B), and J = det DT, so that J^{1/d} = k^{1/d}g(Tx)/g(x). With S = (1−λ)id+λT,

  f(Sx)·det DS ≥ [(1−λ)g(x)+λk^{1/d}g(Tx)]^d / ( g(x)^d·[(1−λ)g(x)+λg(Tx)]^d ) ≥ f(x),

with strict inequality wherever Tx ≠ x. Integrating over A gives P((1−λ)A+λB) > P(A) = min(P(A),P(B)) unless T = id a.e. and k = 1, that is A = B.
In the same way, if −log f is strictly convex, then f(Sx)det DS ≥ f(x)^{1−λ}(f(Tx)J)^λ = k^λf(x) with the same equality case, so P is strictly
log-concave. Gaussian measures and multivariate t-measures are examples.

*Limits of the class.* A uniform measure on a convex body is never strict for any s, because two small translates give equality. Those measures are covered by Theorem 3,
not by Theorem 2. The degenerate configuration of Theorem 1 is really excluded by (S): it produces two translated cylinders with
all intermediate translates of the same mass.

### 8. Source questions

* **Q1** is quoted correctly (thesis p. 11). "Smooth" means a unique supporting halfspace at each boundary point (thesis p. 6), i.e. C¹ here. The bracket
  "(strictly)" covers two questions, and both are answered: yes with strictness (in the sense (S)), no without it. The next question on that page, about non-symmetric P, is untouched, as the author says.
* **Q2** is Problem 9 in the arXiv PDF (p. 39), quoted correctly. The answer is restricted to symmetric (−∞)-concave measures. Within them C¹ is characterised,
  C^{1,1} has a sufficient condition, and C² has only a sufficient condition (C¹ density, unique mode, decay). The uniform case is outside Theorem 4.

## Smaller points in the text

1. *Theorem 1.* Say that F_E is the version G^{−2} on the open set U_E and 0 off it. With this convention F_E = 0 along the whole segment
   starting at an endpoint, so no exceptional points are needed.
2. *Theorem 3, 𝓜 = {0}, d ≥ 3.* "∫|A_t|dt = F_E(z)" uses that the fibre integral equals the continuous version G^{−2} at the single point z.
   This holds because the fibre integral to the power −½ is itself convex (Borell–Brascamp–Lieb), hence continuous on U_E. Add one line.
3. *nsw7* cites Meyer–Reisner as Geom. Dedicata 39. Crossref (DOI 10.1007/BF00181409) has volume 37, as floatsmooth does.
4. *The survey's Proposition 13(ii)*, "for all convex bodies K with C¹ boundary … K_δ has a C² boundary", fails without strict convexity:
   for the square with rounded corners (a C¹ body), lines through (a,0) meeting the two flat horizontal sides cut off equal areas, so the floating body has a
   corner. `check_thm3.py` finds q+q″ = 0 to 10⁻¹² at δ = 0.45 and 0.25. The thesis does include strict convexity. A remark would help readers.

## Literature

**Prior result to be credited.** N. Chevallier, A. Fruchard, C. Vîlcu, *Envelopes of α-sections*, [arXiv:1509.02084](https://arxiv.org/abs/1509.02084) (2015; read).
For the uniform measure on a *planar symmetric* convex body K they prove that the envelope (which is the boundary of the floating body) is C¹ for all α ∈ (0,½) **if and
only if K is strictly convex**. Their Section 7 ties failure of C¹ to two parallel boundary segments. This is the planar uniform case of Theorem 1 and
of the C¹ part of Theorem 3. It should be cited. It says nothing about non-uniform densities, C^{1,1}, or Q1.

**Meyer–Reisner (Geom. Dedicata 37 (1991), 327–337).** Not read (only the zbMATH review 0731.52002, which does not mention smoothness). Two later papers report it:
arXiv:1509.02084 says they prove the flotation surface smooth if K is strictly convex; arXiv:2612.31613 says Theorem 3(a), (b), (d) give strict convexity and the
centroid property, and Corollary 2 with Theorem 3(c) give class C²₊ when K is strictly convex with C¹ boundary. This agrees with Remark (b) of PROOF.md. The
C^{1,1} statement for strictly convex K with corners was not found in these reports. It might be in the paper itself.

**Gijbels–Nagy (2016).** Only the summary on zbMATH (1359.62165) was read: symmetric, smooth, (strictly) quasi-concave densities may have non-smooth contours.
Quasi-concave is weaker than s-concave, and the later survey and thesis still pose the question. Whether one of their examples happens to be s-concave was
not checked. If one were, it would anticipate Theorem 5.

**Nagy's 2025 review** (WIREs, DOI 10.1002/wics.70038): publisher page refused access (HTTP 403). Not reached; only the Crossref abstract was read, and it does not mention this question.

**Searches.** arXiv (floating body/bodies, halfspace/Tukey depth, flotation surface, Nagy's papers, up to 18 Dec 2026), zbMATH Open, Crossref, OpenAlex
(works citing the survey since 2023, Meyer–Reisner, and Gijbels–Nagy, by title), general web including Zenodo and hexagonmath.org through the search engine only.
No earlier answer to Q1 and no smoothness theorem for non-uniform s-concave measures was found. Several OpenAlex text searches, and the list of works citing Bobkov, were
refused by rate limits. "Not found" is the right wording.

**Bobkov, PTRF 147 (2010), Section 6 (read; settles the caveat in nsw7).** Theorem 6.1: "For any symmetric, full-dimensional, κ-concave probability measure μ
on ℝⁿ, the identity (6.1) is valid whenever κ ≥ −1", where (6.1) is S_δ = ∂F_δ for δ ∈ (0,½). It follows from Lemma 6.2: for κ ≥ −1, a ↦ 1/μ{|⟨x,a⟩| ≤ 1} is convex.
Then: "We do not know whether any restriction on κ may be removed." He adds that only convexity of the sets {a : μ{|⟨x,a⟩| ≤ 1} ≥ 1−2δ} is needed.

* So the range −∞ ≤ s < −1, claimed as new in nsw7, is exactly what this paper leaves open, and nsw7 describes the paper correctly.
* The restriction comes from the one-dimensional Lemma 2.4 with exponent p = 1, which needs 1 ≤ −1/κ. nsw7's inferred explanation (p = 2) is not the one in the paper.
* The section contains no smoothness statement, as floatsmooth says.
* This settles what the 2010 paper contains. It does not exclude a later paper covering s < −1: I did not search for that systematically.

## Numerics

Run `python3 check_<name>.py` (numpy, scipy). Output is in `checks.out`. Floating point, support only.

* `check_identity.py`: identity (1) against half-plane masses, 8 cases, agreement to 7 decimals.
* `check_limit.py`: the three integrals for smooth approximants of uniform measures. Square, opposite sides: 0.011 → 0.0000.
  Disc: 0.6326 → 0.58662 (exact 0.58657). Square, adjacent sides: 1.1197 → 0.69979 (exact 0.69941).
* `check_thm5.py`: the table in point 6.
* `check_thm3.py`: lens (strictly convex, with corners): min(q+q″) = 0.049, 0.245, 0.410 at δ = 0.45, 0.25, 0.05. Rounded square: 0 at δ = 0.45 and 0.25.

The author's `verify.py` was rerun and reproduces `verify.out` exactly.

## Not checked

* The proofs of Borell's theorem, Brunn–Minkowski and Borell–Brascamp–Lieb, and the regularity of the Knothe map (standard, used in point 7).
* Theorem 4 numerically (only by hand), and Theorem 3 numerically for d ≥ 3.
* Meyer–Reisner (1991), Gijbels–Nagy (2016) and Nagy (2025) in full text.
* Theorem 2 for a definition of strictness restricted to compact convex sets when d ≥ 3.
* nsw7 was rechecked only where floatsmooth uses it (Steps 1–5, all found correct). Its remarks were not.
