# Patel's problem (Pondicherry 2006): the sharp order of p-valent starlikeness of K_p(α), 0 < α < (p−1)/2

**Verdict: sharp β found and proved for every integer p ≥ 2 and every 0 < α < (p−1)/2:**

  β(p,α) = α(2p − 2α − 1) / (2(p − 1 − α)).

**The answer is not claimed as new mathematics.** It follows at once from two published theorems (Section 1): the Miller–Mocanu / Ponnusamy subordination result, and Küstner's 2007 computation of the order of starlikeness of zF(a,b;c;z). No source stating this corollary for Patel's problem was found. Sections 2–6 give a short proof that does not depend on either theorem.

*AI-generated research draft; not peer reviewed.*

**Source question.** J. Patel, in the [open-problem list of ICGFT06, Pondicherry 2006, printed p. 276](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf): "If 0 < α < (p−1)/2, then find a sharp value of β > 0 such that K_p(α) ⊂ S*_p(β). Note that the last relation is known for α satisfying (p−1)/2 ≤ α < p."

**Definitions.** D is the open unit disc. All functions are f(z) = z^p + a_{p+1}z^{p+1} + …, analytic in D.
f ∈ S*_p(β) means Re(zf′/f) > β in D. f ∈ K_p(α) means Re(1 + zf″/f′) > α in D (value p at z = 0).

> **Theorem.** Let p ≥ 2 be an integer, 0 < α < (p−1)/2, and β = α(2p−2α−1)/(2(p−1−α)). Then K_p(α) ⊂ S*_p(β). For f₀ ∈ K_p(α) given by f₀′(z) = p z^{p−1}(1−z)^{−2(p−α)}, f₀(0) = 0, one has inf_D Re(zf₀′/f₀) = β. So β is the largest number with this inclusion. Moreover zf′/f ≺ q := zf₀′/f₀ for every f ∈ K_p(α), and q is univalent.

Facts about β: α < β < p/2, and β → 0 as α → 0. As α → (p−1)/2, β → p/2, which is the value of the known formula at the end of the known range (Section 1).

**Real p.** Sections 2–6 use only p > 1 and the equation (1) with P(0) = p. They therefore hold for real p > 1 with f(z) = z^p(1 + a₁z + …), where zf′/f and 1 + zf″/f′ are single-valued.

---

## 1. What was known, and the quick derivation from the literature

* **Subordination.** Lemma 1 of S. Ponnusamy, *Integrals of certain n-valent functions*, Ann. Univ. Mariae Curie-Skłodowska Sect. A 42 (1988), 105–113 (taken there from Miller–Mocanu, J. Differential Equations 56 (1985), 297–309), with n = p, constants β = 1, γ = 0, B = −1, A = 1 − 2α/p, gives zf′/f ≺ q with q the best dominant. Its hypothesis is A < 1 + γ(1−B)/(nβ) = 1, that is, α > 0. In other terms it is Re h > 0 for h(z) = (p + (p−2α)z)/(1−z). **So the subordination hypothesis does not fail for α < (p−1)/2.**
* **Known range.** Part (b) of the main theorem there needs the extra condition A < −(γ+1)B/(nβ) = 1/p, that is α > (p−1)/2. It comes from requiring a positive measure in the Wilken–Feng argument. Then inf Re q = q(−1), so

  K_p(α) ⊂ S*_p(p / ₂F₁(1, 2(p−α); p+1; 1/2)), sharp.

  For p = 1 this is (1−2α)/(2^{2−2α}(1−2^{2α−1})), or 1/(2 log 2) at α = 1/2 (MacGregor 1975; Wilken–Feng 1980). At α = (p−1)/2, q(z) = p/(1−z) and the value is p/2.
* **The missing minimum.** By (3) below, f₀ = z^p ₂F₁(2(p−α), p; p+1; z). Hence inf Re q = p − 1 + σ, where σ is the order of starlikeness of zF(p, 2(p−α); p+1; z). R. Küstner, *On the order of starlikeness of the shifted Gauss hypergeometric function*, J. Math. Anal. Appl. 334 (2007), 1363–1385, as summarised in its zbMATH review, proves for 1 ≤ a ≤ c ≤ b ≤ c+a−1

  σ(zF(a,b;c;z)) = 1 + (c−b)(c−a)/(a+b−c−1) + (c−a−b)/2.

  With a = p, b = 2(p−α), c = p+1 the conditions read 0 ≤ α ≤ (p−1)/2, and p − 1 + σ = β(p,α). The paper's full text could not be opened; the formula is quoted from the review.
* **Earlier non-sharp value for this range.** M. Nunokawa, RIMS Kôkyûroku 1164 (2000), 69–72: the root β of α = β − β/(2(p−β)). It closes with "The author expect someone will obtain an exact result for this problem."

The rest of the file is self-contained.

## 2. Notation and two local facts

Put b = p − 1 − 2α, A = p + b = 2p − 1 − 2α, w = w(z) = 1/(1−z). Then 0 < b < p−1 and A − 1 = 2(p−1−α) > 0. Let

 h(z) = (p + (p−2α)z)/(1−z) = α + (p−α)(1+z)/(1−z) = (A+1)w − (b+1),
 c = −bA/(A−1), D₀ = bA(p−1)/(A−1)² > 0.

So Re h > α in D and Re h = α on |z| = 1, z ≠ 1. Direct computation gives

 A/2 + c = β, c² + (b+1)c = −D₀, β − α = α/(2(p−1−α)) > 0.  (2.1)

Let f ∈ K_p(α), H = 1 + zf″/f′ and P = zf′/f. P is meromorphic in D, P(0) = p, and logarithmic differentiation of zf′ = Pf gives

 P + zP′/P = H, H analytic in D, Re H > α.  (1)

**(2a) P has no zeros in D.** At a zero of P (not at 0, since P(0) = p), zP′/P has a pole and P does not, which contradicts (1).

**(2b) If P has a pole at z\* ≠ 0, then Re P(tz\*) → −∞ as t ↑ 1.** If the order is m, zP′/P has a simple pole with residue −mz\*. By (1) the polar parts cancel, so m = 1 and P(z) = z\*/(z−z\*) + O(1). Hence P(tz\*) = 1/(t−1) + O(1).

Both facts are local. They hold for any meromorphic solution of (1) near any point where H is analytic, in particular at points of the unit circle.

## 3. The extremal function

Logarithmic differentiation of f₀′ = p z^{p−1}(1−z)^{−2(p−α)} gives 1 + zf₀″/f₀′ = p + 2(p−α)z/(1−z) = h, so f₀ ∈ K_p(α). Termwise integration and Euler's transformation F(a,b′;c′;z) = (1−z)^{c′−a−b′}F(c′−a,c′−b′;c′;z) give

 f₀ = z^p F(2(p−α), p; p+1; z) = z^p (1−z)^{1−2(p−α)} φ(z), φ(z) = F(1, −b; p+1; z).

Hence, with q = zf₀′/f₀,

 1/q(z) = (1−z)φ(z)/p, q + zq′/q = h.  (3)

φ is analytic in ℂ∖[1,∞), so q is meromorphic there and (3) persists there. The Taylor coefficients of φ are (−b)_n/(p+1)_n = O(n^{−p−b−1}). Since p + b > 1, φ and φ′ extend continuously to the closed disc. By Gauss's formula

 φ(1) = p/(p+b) = p/A, φ′(1) = −(b/(p+1))·F(2,1−b;p+2;1) = −bp/(A(A−1)).

So as z → 1 in the closed disc, φ(z) = (p/A)(1 + (b/(A−1))(1−z) + o(|1−z|)), and by (3)

 q(z) = A w(z) + c + o(1), z → 1, |z| ≤ 1, z ≠ 1.  (4)

## 4. Re q > β on the closed disc minus {1}

Let r = q − Aw − c. Insert q = Aw + c + r and zw′ = w² − w into q² + zq′ = hq. The terms in w² cancel, and so do the terms in w without r, because (A−1)c + bA = 0. With (2.1) the result is

 zr′ = D₀ − r² − B r, B = (A−1)w + 2c + b + 1.  (5)

Here Re w > 1/2 in D and Re w = 1/2 on |z| = 1, z ≠ 1. A direct computation gives (A−1)/2 + 2c + b + 1 = α(A+1)/(A−1), so

 Re B ≥ α(A+1)/(A−1) > 0 for |z| ≤ 1, z ≠ 1.  (6)

Also r(0) = p − A − c = b/(A−1) > 0.

> **Proposition 1.** q is analytic and Re r > 0 on {|z| ≤ 1, z ≠ 1}. Consequently Re q > A/2 + c = β there.

*Proof.* Let ρ ∈ (0,1] be the supremum of the R ≤ 1 such that q is analytic and Re r > 0 in |z| < R. In |z| < ρ we have Re q = A Re w + c + Re r > β > 0.

No pole of q lies on |z| = ρ, z ≠ 1, because by (2b) Re q would tend to −∞ along the radius to it. So r is analytic at these points, and Re r ≥ 0 there by continuity.

Suppose Re r(z₀) = 0 with |z₀| = ρ, z₀ ≠ 1, and write r(z₀) = iy. Near z₀, Re r ≥ 0 on |z| ≤ ρ with equality at z₀. So the derivative of Re r along the circle vanishes at z₀ and the outward radial derivative is ≤ 0. That is, Im(z₀r′(z₀)) = 0 and Re(z₀r′(z₀)) ≤ 0. By (5), z₀r′(z₀) = D₀ + y² − iyB(z₀). The imaginary part gives y Re B(z₀) = 0, so y = 0 by (6). Then z₀r′(z₀) = D₀ > 0, a contradiction.

So Re r > 0 on |z| = ρ, z ≠ 1. If ρ < 1, compactness of |z| = ρ gives a larger admissible R, a contradiction. So ρ = 1. ∎

## 5. q is univalent and dominates the class

Let G = 1/q = (1−z)φ/p. By Section 3 and Proposition 1, G is analytic in D, continuous on the closed disc, analytic at every boundary point except 1, G(1) = 0, and G ≠ 0 elsewhere.

At |ζ| = 1, ζ ≠ 1, (3), Re h(ζ) = α and Proposition 1 give

 Re(ζq′(ζ)/q(ζ)) = α − Re q(ζ) < α − β < 0.  (7)

The left side is (d/dθ) arg q(e^{iθ}). Since Re q > 0, take arg q ∈ (−π/2, π/2); it is strictly decreasing on 0 < θ < 2π. So G is injective on the circle minus {1}, and G(1) = 0 is a different value. Thus G maps the circle injectively onto a Jordan curve. By the Darboux–Carathéodory theorem G is a homeomorphism of the closed disc onto the closure of a Jordan domain Ω = G(D), with G(∂D) = ∂Ω. In particular 0 ∈ ∂Ω and q is univalent. Also G′(ζ) ≠ 0 for |ζ| = 1, ζ ≠ 1, by (7).

> **Proposition 2.** If P is meromorphic in D, P(0) = p, and (1) holds, then P is analytic and P = q∘ω with ω analytic, ω(D) ⊂ D, ω(0) = 0.

*Proof.* By (2a), U = 1/P is analytic in D, and U(0) = 1/p = G(0). Let ρ be the supremum of the R ≤ 1 with U(|z|<R) ⊂ Ω. Suppose ρ < 1. Then U(z₀) ∈ ∂Ω for some |z₀| = ρ, because otherwise ρ could be increased. In |z| < ρ put ω = G^{−1}∘U. Then P = q∘ω there, so Re P > β there.

*Case U(z₀) = 0.* Then P has a pole at z₀, and (2b) contradicts Re P > β in |z| < ρ.

*Case U(z₀) ≠ 0.* Then U(z₀) = G(ζ₀) with |ζ₀| = 1, ζ₀ ≠ 1. The function ω = G^{−1}∘U is continuous on |z| ≤ ρ, with ω(z₀) = ζ₀. Since G is analytic at ζ₀ with G′(ζ₀) ≠ 0, ω coincides near z₀ in |z| ≤ ρ with (local inverse of G at ζ₀)∘U. So ω extends analytically to a neighbourhood of z₀.

Put m = z₀ω′(z₀)/ω(z₀). Since |ω| ≤ 1 on |z| ≤ ρ with equality at z₀, the tangential derivative of log|ω| vanishes there, so m is real. Schwarz's lemma gives |ω(tz₀)| ≤ t for 0 < t < 1, so m = (d/dt) log|ω(tz₀)| at t = 1 is ≥ 1. Since P = q∘ω near z₀, (1), (3) and (7) give

 Re H(z₀) = Re[q(ζ₀) + mζ₀q′(ζ₀)/q(ζ₀)] = Re h(ζ₀) + (m−1)Re(ζ₀q′(ζ₀)/q(ζ₀)) ≤ α.

This contradicts Re H > α.

So ρ = 1 and U(D) ⊂ Ω. As 0 ∉ Ω, P has no poles, and ω = G^{−1}∘U is the required function. ∎

## 6. End of the proof

Let f ∈ K_p(α). By Proposition 2, P = zf′/f is analytic, so f ≠ 0 in D∖{0}, and P = q∘ω. By Proposition 1, Re P > β in D. So f ∈ S*_p(β).

For f₀ we have P = q. By (4), and since Re w(e^{iθ}) = 1/2, Re q(e^{iθ}) → A/2 + c = β as θ → 0. Since q is continuous on the closed disc minus {1}, inf_D Re q ≤ β, and equality holds by Proposition 1. So f₀ ∉ S*_p(β′) for every β′ > β. ∎

**Remark (α = 0).** Proposition 1 also holds in the open disc for α = 0, because Re B > 0 in D. Limit (4) then gives inf_D Re(zf₀′/f₀) = 0. This recovers Nunokawa's statement, quoted by Patel, that K_p(0) ⊄ S*_p(β) for every β > 0 (p ≥ 2).

---

## Not claimed

* Novelty of the value β(p,α). Given the subordination known since the 1980s, it is a direct corollary of Küstner's 2007 theorem. What may be new is the explicit link to Patel's problem and the short argument of Section 4.
* Any new result for (p−1)/2 ≤ α < p.
* That the literature search was complete; see STATUS.md for what could not be opened.
* `check.py` is a floating-point sanity check together with symbolic verification of the identities (2.1), (5), (6). It is not part of the proof.

## Credits

Problem: J. Patel. Case p = 1: T. H. MacGregor (1975), D. R. Wilken and J. Feng (1980). Briot–Bouquet subordination: P. Eenigenburg, S. S. Miller, P. T. Mocanu, M. O. Reade; order of starlikeness of the integral operators: P. T. Mocanu, D. Ripeanu, I. Şerb; n-valent form: S. Ponnusamy. Order of starlikeness of zF(a,b;c;z): R. Küstner. The touching-point argument of Section 5 is the standard Jack / Miller–Mocanu method.
