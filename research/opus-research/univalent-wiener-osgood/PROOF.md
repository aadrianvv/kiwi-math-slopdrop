# A univalent function with absolutely convergent power series whose boundary curve has positive area

*AI-generated research draft, not peer reviewed.*

## The source question

W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory* (fiftieth anniversary edition),
https://arxiv.org/abs/1809.07200, Problem 6.19:

> If f(z) = Σ_{n=1}^∞ a_n zⁿ is analytic in D and Σ_{n=1}^∞ |a_n| < +∞, can f(z) map the unit circle T onto a
> curve of positive two-dimensional measure if (a) f(z) in S, (b) more generally, f′(z) ≠ 0 in D?
> *Update 6.19* No progress on this problem has been reported to us.

**Verdict.** Yes in case (a), hence also in case (b).

**Theorem.** There is a function f, analytic in D and continuous and injective on the closed disc D̄, with
Σ|a_n| < ∞, such that f(T) (a Jordan curve) has area at least 4√2.

The function (f − f(0))/f′(0) is then in S, has the same two properties (with another positive area), and its
derivative has no zero in D.

**Not claimed.** No statement on priority (see the last section), on the best constants, or on how fast Σ_{n>N}|a_n|
can decrease.

**Idea.** f is an explicit sum of logarithms which draws an H-tree with thin channels. If one only uses the area of
the image of dyadic annuli and Cauchy–Schwarz, each level of the tree costs O(1) in Σ|a_n|, which just fails. But
the coefficients of level n carry the factor Π_{j≤n} 2 sin(k l_j), whose mean modulus is about (4/π)ⁿ and not the
quadratic mean 2^{n/2}. So level n costs O((2√2/π)ⁿ), a convergent geometric series.

## 1. The function

D̄ is the closed unit disc, Log the principal branch, and A = O\*(B) means |A| ≤ B.

**Lengths.** For n ≥ 0 let s_n = 2^{−n/2}(1 + 2^{−n}), so s_0 = 2 and 2^{−n/2} ≤ s_n ≤ 2, and s_n decreases. Put

  X_n = Σ_{k≥1} s_{n+2k} = 2^{−n/2} Σ_{k≥1} 2^{−k}(1 + 2^{−n}4^{−k}) = 2^{−n/2}(1 + 2^{−n}/7),

  M_n = s_n − X_n = (6/7)·2^{−3n/2} > 0.

**Small parameters.** q_n = 2^{−10(n+1)}, μ_n = q_n, η_n = q_n³. Put l_0 = 1. We choose integers Q_1, Q_2, … one after
the other, Q_n | Q_{n+1}, and set

  l_n = π/Q_n (n ≥ 1), δ_n = η_n l_n, ε_n = 1/log(δ_n/l_{n+1}) (n ≥ 0).

Thus l_{n+1} = δ_n e^{−1/ε_n}. Given Q_1,…,Q_n, the number ε_n is as small as we like if Q_{n+1} is large. We choose
Q_{n+1} so large that

  ε_0 ≤ q_0^{10}, ε_n ≤ q_n^{10} ε_{n−1} (n ≥ 1), and Q_1 ≥ 3, Q_{n+1}/Q_n ≥ 3. (1.1)

Write r_n = e^{−1/ε_n} = l_{n+1}/δ_n. Since x²e^{−x} < 1 for x > 0, r_n ≤ ε_n². So l_{n+1} = η_n r_n l_n ≤ η_n ε_n² l_n.
In particular Σ_{i>n} l_i ≤ 2l_{n+1}, and Σ_{j≥m} 2^j ε_j ≤ 2·2^m ε_m.

**Nodes.** A word σ of length |σ| = n is a sequence (σ_1,…,σ_n) in {+1,−1}ⁿ; σ|j is its beginning of length j,
σ^− = σ|(n−1), and σx is σ followed by x = ±1. A word σ is an ancestor of its proper extensions, which are its
descendants. Put

  ζ_σ = exp(i Σ_{j≤n} σ_j l_j), u_σ = iⁿ Π_{j≤n} σ_j, so ζ_∅ = u_∅ = 1 and u_{σx} = i x u_σ.

For z in D̄ let τ_σ(z) = 1 − z ζ̄_σ. Then Re τ_σ ≥ 0 and |τ_σ(z)| = |z − ζ_σ|. For |σ| = n let

  λ_n(τ) = Log((δ_n + τ)/(l_{n+1} + τ)) (Re τ ≥ 0), g_σ(z) = ε_n s_n u_σ λ_n(τ_σ(z)),

  **f(z) = z + Σ_{n≥0} Σ_{|σ|=n} g_σ(z)**, f_m = z + Σ_{n≤m} Σ_{|σ|=n} g_σ.

**Elementary facts on λ_n**, for Re τ ≥ 0. Both δ_n + τ and l_{n+1} + τ lie in the right half plane, with
arguments of the same sign, the first one smaller in modulus. Also
(δ_n+τ)/(l_{n+1}+τ) = 1 + (δ_n − l_{n+1})/(l_{n+1}+τ), and |x + τ| ≥ max(x, |τ|) for x ≥ 0. Hence

- (1.2) 0 ≤ Re λ_n ≤ λ_n(0) = 1/ε_n, |Im λ_n| < π/2;
- (1.3) |λ_n(τ)| ≤ δ_n/|τ|, and Re λ_n(τ) ≤ log 2 if |τ| ≥ δ_n;
- (1.4) (d/dz) λ_n(τ_σ(z)) = ζ̄_σ [1/(l_{n+1}+τ) − 1/(δ_n+τ)], of modulus ≤ min(1/l_{n+1}, δ_n/|τ|²), τ = τ_σ(z).

(For the first part of (1.3), λ_n(τ) = ∫ dx/(x+τ) over l_{n+1} ≤ x ≤ δ_n.)

## 2. The coefficients

**Lemma 1.** For n ≥ 1, the sum of the moduli of the Taylor coefficients of Σ_{|σ|=n} g_σ is at most 4(2√2/3)ⁿ.

*Proof.* Let p = 1/(1+l_{n+1}) > q = 1/(1+δ_n). Then

  λ_n(τ_σ(z)) = Log((1+δ_n − zζ̄_σ)/(1+l_{n+1} − zζ̄_σ)) = const + Σ_{k≥1} w_k ζ̄_σ^k z^k, w_k = (p^k − q^k)/k = ∫_q^p x^{k−1}dx.

The constant is the same for all σ of length n and Σ_{|σ|=n} u_σ = 0, so the constant term of the level vanishes. For
k ≥ 1,

  Σ_{|σ|=n} u_σ ζ_σ^{−k} = iⁿ Π_{j≤n} (e^{−ikl_j} − e^{ikl_j}) = Π_{j≤n} 2 sin(k l_j) = Π_{j≤n} 2 sin(πk/Q_j).

So the sum in question is ε_n s_n 2ⁿ Σ_{k≥1} w_k h_n(k), with h_n(k) = Π_{j≤n}|sin(πk/Q_j)|, a function of period Q_n.

*Mean of h_n.* We show that the mean of h_n over a period is at most (2/3)ⁿ. Put Q_0 = 1, h_0 = 1, and R = Q_n/Q_{n−1} ≥ 3.
Write k = a + Q_{n−1}b, 0 ≤ a < Q_{n−1}, 0 ≤ b < R. Then h_{n−1}(k) = h_{n−1}(a), and with y = a/Q_{n−1} in [0,1)

  (1/R) Σ_{b<R} |sin(π(y+b)/R)| = (1/R) Σ_{b<R} sin(π(y+b)/R) = cos(π(y−½)/R)/(R sin(π/2R)) ≤ 1/(R sin(π/2R)) ≤ 2/3,

because R sin(π/2R) increases with R and equals 3/2 at R = 3. Average over a and use induction.

*Weights.* w_k is positive and decreasing in k, and w_k ≤ p − q ≤ δ_n. On the block 1 ≤ k ≤ Q_n the sum of w_k h_n(k)
is ≤ δ_n Q_n (2/3)ⁿ. On the block mQ_n < k ≤ (m+1)Q_n with m ≥ 1, w_k ≤ w_{mQ_n}, which is at most the mean of w over
the block before; so the sum over the block is ≤ (2/3)ⁿ times the sum of w over the block before. Therefore

  Σ_k w_k h_n(k) ≤ (2/3)ⁿ (δ_n Q_n + Σ_k w_k), Σ_k w_k = log((1−q)/(1−p)) = log(δ_n(1+l_{n+1})/(l_{n+1}(1+δ_n))) ≤ 1/ε_n.

Since δ_nQ_n = πη_n < 1 and ε_n < 1, the total is ≤ s_n 2ⁿ (2/3)ⁿ (1 + ε_n) ≤ 4·2^{n/2}(2/3)ⁿ. ∎

As 2√2/3 < 1 and level 0 has absolutely summable coefficients (its poles and zeros are off D̄), **Σ|a_k| < ∞**, the
series for f converges uniformly on D̄, and f is analytic in D and continuous on D̄.

## 3. Patches and error terms

**Distances.** If |σ| = |σ′| = n and they first differ at place i, the arguments of ζ_σ, ζ_σ′ differ by at least
2l_i − 4l_{i+1} and by less than 1, so |ζ_σ − ζ_σ′| ≥ (3/2) l_i ≥ (3/2) l_n. If σ′ is a descendant of σ, |σ| = n, then
|ζ_σ′ − ζ_σ| ≤ 2l_{n+1}. Moreover |ζ_{σx} − ζ_σ| = 2 sin(l_{n+1}/2) ≤ l_{n+1}.

**Patches.** V_∅ = V\*_∅ = D̄, and for |σ| = n ≥ 1

  V_σ = {z ∈ D̄: |z − ζ_σ| ≤ μ_n l_n}, V\*_σ = {z ∈ D̄: |z − ζ_σ| ≤ l_n/2}.

Then V_{σ+}, V_{σ−} are disjoint subsets of V_σ (as 2l_{n+1} ≤ μ_n l_n), V_σ ⊂ V\*_σ, and these sets are convex. Let
W_σ = V_σ \ (V_{σ+} ∪ V_{σ−}) and W\*_σ = V\*_σ \ (V_{σ+} ∪ V_{σ−}).

- (3.1) If |σ| = n ≥ 1, z ∈ V\*_σ and σ′ is of length j ≤ n, σ′ ≠ σ|j, then |z − ζ_σ′| ≥ l_j.

(For j = n: 3/2 − 1/2 = 1. For j < n: |z − ζ_{σ|j}| ≤ l_n/2 + 2l_{j+1} ≤ l_j/2.)

By (3.1), (1.3): for such z the sum of |g_σ′(z)| over all σ′ ≠ σ|j of length j is at most

- (3.2) 2^j ε_j s_j η_j ≤ q_j ε_j.

**Tail.** For |σ| = m put E_m(z) = f(z) − f_m(z), the sum over all words of length > m.

**Lemma 2.** Let |σ| = m and z ∈ W\*_σ. Then |E_m(z)| ≤ q_{m+1}ε_{m+1}. Put l = l_{m+1} and T = τ_σ(z)/l. The series of
derivatives of the terms of E_m converges uniformly on W\*_σ and

- (3.3) Σ_{|σ′|>m} |g′_σ′(z)| ≤ ε_{m+1}/(l|1+T|²).

*Proof.* Write μ = μ_{m+1}. Let |σ′| = j ≥ m+1. If σ′ is σx or a descendant of it, put d = |z − ζ_{σx}| > μl; then
|z − ζ_σ′| ≥ d − 2l_{m+2} ≥ d/2 (and ≥ d if σ′ = σx). If not, m ≥ 1, and σ′|m ≠ σ, so |z − ζ_σ′| ≥ l_m − 2l_{m+1} ≥ l_m/2. In all
cases |z − ζ_σ′| ≥ μl/2, so by (1.3) and δ_j ≤ δ_{m+1}

  |E_m(z)| ≤ Σ_{j>m} 2^j ε_j s_j · 2δ_{m+1}/(μl) ≤ 8·2^{m+1} ε_{m+1} q_{m+1}² ≤ q_{m+1}ε_{m+1}.

For the derivatives: in the first case |T| ≤ 1 + d/l, so |1+T| ≤ 2 + d/l ≤ 3d/(μl), and 1/|z−ζ_σ′|² ≤ 4/d² ≤
36/(μ²l²|1+T|²). In the second case |1+T| ≤ 1 + l_m/(2l) ≤ l_m/l, so 1/|z−ζ_σ′|² ≤ 4/l_m² ≤ 4/(l²|1+T|²). By (1.4) the
sum is at most

  Σ_{j>m} 2^j ε_j s_j δ_{m+1}·36/(μ²l²|1+T|²) ≤ 144·2^{m+1} ε_{m+1} (η_{m+1}/μ²)/(l|1+T|²) ≤ ε_{m+1}/(l|1+T|²),

as η_{m+1}/μ² = q_{m+1} and 144·2^{m+1}·2^{−10(m+2)} < 1. ∎

**Lemma 3.** Let |σ| = m, z ∈ V\*_σ, τ = τ_σ(z). Then

- (3.4) Re(ū_σ ζ_σ f_m′(z)) > ε_m s_m Re(1/(l_{m+1}+τ)) > 0;
- (3.5) if m ≥ 1, then |(f_m − g_σ)′(z)| ≤ 4ε_{m−1}/l_m; if m = 0, then f_0 − g_∅ = z.

*Proof.* The own term g_σ contributes to the left side of (3.4) at least ε_m s_m Re(1/(l_{m+1}+τ)) − ε_m s_m/δ_m. If m = 0,
the only other term is z, which contributes 1, and ε_0 s_0/δ_0 = 2ε_0/η_0 < 1. Let m ≥ 1, x = σ_m, ω = ζ_σ ζ̄_{σ^−} = e^{ixl_m}.

*Mother term g_{σ^−}.* Since ū_σ u_{σ^−} = −ix, it contributes ε_{m−1}s_{m−1} Re[−ixω/(l_m+τ_−) + ixω/(δ_{m−1}+τ_−)],
τ_− = 1 − ω(1−τ) = (1−ω) + ωτ. The second fraction is at most 1/δ_{m−1} = r_{m−1}/l_m in modulus. Put τ_−/l_m = −ix + t. As
|1−ω+ixl_m| ≤ l_m², we have |t| ≤ ½ + l_m. Since

  Re(−ix/(1−ix+t)) = Re(−ix(1+ix+t̄))/|1−ix+t|² = (1 − x Im t)/|1−ix+t|²,

which is ≥ 0.499/3.67 > 1/8, and replacing ω by 1 in the numerator changes the fraction by at most l_m < 1/40 (its denominator
has modulus ≥ 1), the first fraction gives at least 1/(10 l_m).

*Other terms.* z contributes at most 1. The ancestors σ|j, j ≤ m−2, contribute at most ε_js_j/l_{j+1} ≤ 2ε_j/l_{m−1} each. By
(3.1) and (1.4), the words σ′ ≠ σ|j of length j ≤ m−1 contribute at most 2^jε_js_jη_j/l_j ≤ ε_j/l_{m−1} for each j. As l_{m−1} ≤ 1
the total up to here is ≤ 2/l_{m−1} = 2η_{m−1}r_{m−1}/l_m. The words σ′ ≠ σ of length m contribute at most
2^mε_ms_mη_m/l_m ≤ ε_m/l_m.

So the sum of all negative contributions, multiplied by l_m, is at most

  2ε_m/η_m + 2r_{m−1} + 2r_{m−1} + ε_m ≤ 2q_m⁷ε_{m−1} + 4ε_{m−1}² + ε_m < ε_{m−1}s_{m−1}/20,

by (1.1), r ≤ ε² and s_{m−1} ≥ 2^{−(m−1)/2}. This is less than the mother term ε_{m−1}s_{m−1}/10, which proves (3.4). For (3.5): the
mother term is ≤ ε_{m−1}s_{m−1}/l_m ≤ 2ε_{m−1}/l_m in modulus by (1.4), and the rest is ≤ (2η_{m−1}r_{m−1} + ε_m)/l_m ≤ 2ε_{m−1}/l_m. ∎

**Lemma 4.** f is injective on W\*_σ for every word σ.

*Proof.* Let |σ| = m, l = l_{m+1}, and let z ≠ z′ be in W\*_σ. The segment I = [z,z′] lies in the convex set V\*_σ. By (3.4)

  |f_m(z) − f_m(z′)| ≥ ε_m s_m ∫_I Re(1/(l+τ_σ)) |dz|, and Re(1/(l+τ_σ)) = (1/l)·Re(1+T)/|1+T|² ≥ 1/(l|1+T|²), T = τ_σ/l.

Join z and z′ in W\*_σ as follows: where I crosses one of the two (disjoint) discs B_x = {|w − ζ_{σx}| ≤ μ_{m+1}l}, replace the
segment I ∩ B_x by an arc of ∂B_x (in the limit from outside). The set ∂B_x ∩ D̄ is a connected arc shorter than a semicircle,
so the new arc lies in D̄ and has length at most (π/2)|I ∩ B_x|. Points of B_x have T = −ix + O\*(l + μ_{m+1}), so there
1.9 < |1+T|² < 2.1. By (3.3), and as the arc costs at most (π/2)(2.1/1.9) < 2 times the bound for the segment it replaces,

  |E_m(z) − E_m(z′)| ≤ 2ε_{m+1} ∫_I |dz|/(l|1+T|²).

As 2ε_{m+1} < ε_m s_m/2 by (1.1), |E_m(z) − E_m(z′)| < |f_m(z) − f_m(z′)|. ∎

## 4. Positions

For z ∈ D̄ let σ̂(z) be the longest word with z ∈ V_σ̂; it is infinite if z lies in V_{σ|n} for all n, for an infinite σ. Since
the sets V of the same length are disjoint and nested, this is well defined, and z ∈ W_{σ̂(z)} if σ̂(z) is finite. The radii of V_σ
tend to 0, so two different points have only finitely many V_σ in common.

Fix σ, |σ| = m, and write l = l_{m+1}, c = f_m(ζ_σ), Δ(z) = f_m(z) − c, Π(z) = (f_m−g_σ)(z) − (f_m−g_σ)(ζ_σ), τ = τ_σ(z), T = τ/l.
For z in V_σ, by λ_m(0) = 1/ε_m,

- (4.1) Δ(z) = ε_m s_m u_σ (λ_m(τ) − 1/ε_m) + Π(z), λ_m(τ) − 1/ε_m = Log(1+r_mT) − Log(1+T);
- (4.2) |Π(z)| ≤ Λ_m|τ|, with Λ_m = 4ε_{m−1}/l_m (m ≥ 1), Λ_0 = 1; and Π(z) = z − 1, so Re Π(z) ≤ 0, if m = 0.

**Lemma 5.** Let x = ±1, z ∈ V_{σx}, e = u_{σx} = ixu_σ, and let q ∈ {m+1, …, ∞} be the length of σ̂ = σ̂(z). Then f(z) − c = Δ(z) + S(z) with

- (4.3) Δ(z) = ε_m s_m (−½ log 2 · u_σ + (π/4) e + O\*(1/100));
- (4.4) S(z) = Σ_{j=m+1}^{q−1} s_j u_{σ̂|j} + θ s_q u_σ̂ + O\*(6ε_{m+1}), with θ in [0,1], and θ = 1 if z = ζ_σ̂ (no θ-term if q = ∞);
- (4.5) if q = m+1: S(z) = y e + O\*(5ε_{m+1}) with y ≥ 0;
- (4.6) Re(ē(f(z) − c)) > 0. If q ≥ m+2, or z = ζ_σ̂, then even Re(ē(f(z)−c)) ≥ s_{m+1} − Σ s_j − 6ε_{m+1}, the sum over j ≡ m+1 (mod 2),
 m+3 ≤ j ≤ q. In particular it is ≥ M_{m+1} − 6ε_{m+1} ≥ ½M_{m+1}.

*Proof.* (4.3): 1 − ζ_{σx}ζ̄_σ = 1 − e^{ixl} = −ixl + O\*(l²), so T = −ix + O\*(μ_{m+1}+l), and since |1+w| ≥ 1 for Re w ≥ 0,
Log(1+T) = Log(1−ix) + O\*(2μ_{m+1}) = ½log 2 − ixπ/4 + O\*(2μ_{m+1}). Next |Log(1+r_mT)| ≤ r_m|T| ≤ 2r_m ≤ 2ε_m². Finally |τ| ≤ 2l gives
|Π| ≤ 2Λ_ml, which is 8ε_{m−1}η_mr_m or 2η_0r_0, hence ≤ ε_m² ≤ ε_ms_m/1000. As μ_{m+1} ≤ 2^{−20}, (4.3) follows.

(4.4): Let i be with m+1 ≤ i < q. Then z ∈ V_{σ̂|(i+1)}, so |τ_{σ̂|i}(z)| ≤ (1+μ_{i+1})l_{i+1}. With T_i = τ_{σ̂|i}(z)/l_{i+1}: Re(1+T_i) ≥ 1, |1+T_i| ≤ 2.01, so
|Log(1+T_i)| ≤ (log²2.01 + π²/4)^{1/2} < 1.8 and by (4.1) λ_i = 1/ε_i + O\*(2). So g_{σ̂|i}(z) = s_iu_{σ̂|i} + O\*(2ε_is_i). For q < ∞, (1.2) gives
g_σ̂(z) = θs_qu_σ̂ + O\*(2ε_qs_q), θ = ε_q Re λ_q ∈ [0,1], and λ_q(0) = 1/ε_q gives θ = 1 for z = ζ_σ̂. All other words of length j, m < j ≤ q,
contribute at most q_jε_j by (3.2), and the words longer than q at most q_{q+1}ε_{q+1} by Lemma 2. As s_j ≤ 2, the errors add up to at most
Σ_{j>m} (4+q_j)ε_j ≤ 6ε_{m+1}.

(4.5): S(z) = ε_{m+1}s_{m+1}e λ_{m+1}(τ_{σx}(z)) + O\*(q_{m+1}ε_{m+1} + q_{m+2}ε_{m+2}); use (1.2), with y = ε_{m+1}s_{m+1}Re λ_{m+1}, and s_{m+1}π/2 < 4.

(4.6): By (4.3) the term Δ(z) contributes at least ε_ms_m/2 > 5ε_{m+1}. If q = m+1 use (4.5). The directions u_{σ̂|j} are ±e for j ≡ m+1 (mod 2) and
orthogonal to e for the other j, and u_{σ̂|(m+1)} = e. So if q ≥ m+2, or z = ζ_σ̂, (4.4) gives the second claim, and
Σ_{j ≥ m+3, j ≡ m+1} s_j = X_{m+1}, 6ε_{m+1} ≤ ½M_{m+1}. ∎

## 5. f is injective on D̄

Let z ≠ z′ in D̄, and suppose f(z) = f(z′). Let σ be the longest word with z, z′ ∈ V_σ, |σ| = m; notation as in Section 4.

**Case A: z ∈ V_{σ+}, z′ ∈ V_{σ−}** (or the other way round). By (4.6), Re(\overline{iu_σ}(f(z)−c)) > 0 and Re(\overline{iu_σ}(f(z′)−c)) < 0.
Contradiction.

**Case B: z, z′ ∈ W_σ.** Contradiction to Lemma 4.

**Case C: z ∈ V_{σx}, z′ ∈ W_σ** (or the other way round). Let e = ixu_σ, q = |σ̂(z)|, τ′ = τ_σ(z′), T = τ′/l. Note that
f(z′) − c = Δ(z′) + E_m(z′), |E_m(z′)| ≤ q_{m+1}ε_{m+1}.

*C1: q ≥ m+2.* By (4.6), Re(ē(f(z)−c)) ≥ ½M_{m+1}. By (4.3), (4.4) (directions ±u_σ occur for j = m+2, m+4, … only),

  Re(ū_σ(f(z)−c)) ≥ −X_m − ε_ms_m − 6ε_{m+1} ≥ −X_m − 3ε_m.

If |τ′| ≤ δ_m, then by (4.1), (1.2), (4.2) Re(ē(f(z′)−c)) ≤ (π/2)ε_ms_m + Λ_mδ_m + ε_{m+1}, where Λ_mδ_m = 4ε_{m−1}η_m or η_0. This is
smaller than ½M_{m+1} = (3/7)2^{−3(m+1)/2}. Contradiction.
If |τ′| > δ_m, then Re λ_m(τ′) ≤ log 2 by (1.3), and Re(ū_σΠ(z′)) ≤ Λ_mμ_ml_m = 4ε_{m−1}μ_m if m ≥ 1, ≤ 0 if m = 0. So

  Re(ū_σ(f(z′)−c)) ≤ −s_m + 2ε_m + 4ε_{m−1}μ_m + ε_{m+1} (without the third term if m = 0),

which is smaller than −X_m − 3ε_m, since s_m − X_m = M_m = (6/7)2^{−3m/2}. Contradiction.

*C2: q = m+1.* Then z ∈ W_{σx} ⊂ W\*_{σx}. If z′ ∈ V\*_{σx}, then z′ ∈ W\*_{σx}, as z′ ∉ V_{σx}, and Lemma 4 for σx gives a contradiction. So

- (5.1) |z′ − ζ_{σx}| > l/2.

Put v = ū_σ(f(z′)−c)/(ε_ms_m). As f(z′) = f(z), by (4.3), (4.5) and 5ε_{m+1} ≤ ε_ms_m/100,

- (5.2) v = −½ log 2 + ix(π/4 + y′) + O\*(1/50) with y′ ≥ 0; in particular Re v > −0.37.

On the other hand

- (5.3) v = Log(1+r_mT) − Log(1+T) + ū_σΠ(z′)/(ε_ms_m) + O\*(1/100).

(i) *|T| ≤ 4.* Here |Log(1+r_mT)| ≤ 4r_m, and |Π(z′)| ≤ 4Λ_ml, which is 16ε_{m−1}η_mr_m or 4η_0r_0; with r_m ≤ ε_m² both terms contribute at most
1/200 each to (5.3). So with ρ = |1+T|, φ = −x·arg(1+T), (5.2) and (5.3) give

  |log ρ − ½ log 2| ≤ 0.04, φ ≥ π/4 − 0.04.

Since ρ cos φ = Re(1+T) ≥ 1, cos φ ≥ 1/(√2e^{0.04}) > 0.679, so φ < 0.825 < π/4 + 0.04. Hence 1+T = ρe^{−ixφ} satisfies
|1+T − (1−ix)| = √2|exp(a+ib) − 1| with |a|, |b| ≤ 0.04, which is ≤ √2(e^{0.057}−1) < 0.09. So |T + ix| < 0.09. As ζ_{σx} = ζ_σ(1 − lT_x) with
T_x = −ix + O\*(l), we get |z′ − ζ_{σx}| = l|T − T_x| < 0.1·l, against (5.1).

(ii) *|T| > 4 and |τ′| ≤ δ_m.* Put X = |T| ∈ [4, 1/r_m]. As Re T ≥ 0, |1+T| ≥ X. Since |τ′| = δ_mr_mX, (4.2) and (5.3) give

  Re v ≤ log(1+r_mX) + K r_mX − log X + 0.01, K = Λ_mδ_m/(ε_ms_m).

Here K = 4ε_{m−1}η_m/(s_mε_m) or η_0/(2ε_0), so K ≤ 1/(2ε_m). The right side is a convex function of X (the second derivative of
log(1+r_mX) − log X is 1/X² − r_m²/(1+r_mX)² > 0), so it is at most its larger end value. At X = 4 it is ≤ 4r_m + 2r_m/ε_m − log 4 + 0.01 < −1; at
X = 1/r_m it is log 2 + K − 1/ε_m + 0.01 ≤ log 2 + 0.01 − 1/(2ε_m) < −1. This contradicts (5.2).

(iii) *|τ′| > δ_m.* As in C1, Re v ≤ log 2 − 1/ε_m + 4ε_{m−1}μ_m/(ε_ms_m) + 0.01, without the third term if m = 0. As 8ε_{m−1}μ_m ≤ s_m, this
is ≤ log 2 + 0.01 − 1/(2ε_m) < −1, against (5.2).

All cases are impossible. So **f is injective on D̄**. It is univalent in D and f(T) is a Jordan curve. ∎

## 6. The area of f(T)

Fix n ≥ 1. For |σ| = n let P_σ be the open rectangle with centre f(ζ_σ), half-length X_n in the direction u_σ and half-length X_{n−1} in the
direction iu_σ.

**These 2ⁿ rectangles are disjoint.** Let σ ≠ σ′ be of length n, κ their longest common beginning, |κ| = m < n, and say κ+ is a beginning
of σ and κ− of σ′. Put c = f_m(ζ_κ), e = iu_κ. The point ζ_σ is in V_{κ+}, and σ̂(ζ_σ) = σ, because |ζ_σ − ζ_{σx}| = 2 sin(l_{n+1}/2) > μ_{n+1}l_{n+1}. So
(4.6) applies to z = ζ_σ with q = n:

  Re(ē(f(ζ_σ)−c)) ≥ s_{m+1} − Σ{s_j : j ≡ m+1 (mod 2), m+3 ≤ j ≤ n} − 6ε_{m+1}.

If n ≡ m+1 (mod 2), then u_σ = ±e and P_σ extends from its centre by X_n = s_{n+2} + s_{n+4} + … in the direction e. Otherwise iu_σ = ±e and it extends by
X_{n−1} = s_{n+1} + s_{n+3} + …. In both cases these are exactly the missing terms of the sum, so for all w ∈ P_σ

  Re(ē(w − c)) ≥ s_{m+1} − X_{m+1} − 6ε_{m+1} ≥ ½M_{m+1} > 0.

In the same way Re(ē(w−c)) < 0 on P_σ′.

**Area.** Each rectangle has area 4X_nX_{n−1} ≥ 4·2^{−n/2}·2^{−(n−1)/2} = 4√2·2^{−n}. So their union has area at least 4√2. Every point of the union has distance at
most X_n + X_{n−1} ≤ 5·2^{−n/2} from f(T), since f(ζ_σ) ∈ f(T). So for each n the closed 5·2^{−n/2}-neighbourhood of f(T) has area at least 4√2. These
neighbourhoods decrease to the compact set f(T), which therefore has area at least 4√2. ∎

## 7. What was checked, and the literature

- `check.py` (exploration only, not used in the proof): (1) the bound for Σw_kh_n(k) in Lemma 1 holds for seven choices of small Q_j;
 (2) for levels 0, 1, 2 with much milder parameters than (1.1), the boundary curve, sampled at 2931 points with 2300 digits, has no self-crossing, and
 its nodes are where Lemma 5 puts them. With parameters that violate the inequality behind (3.4) (ε_ms_m/η_m small against ε_{m−1}s_{m−1}) there are
 crossings at the mouths, so that condition is really needed. The parameters (1.1) themselves cannot be reached numerically.
- Literature: searched on 2026-12-25 in OpenAlex, zbMATH Open, Crossref, and by a general web search (also restricted to arxiv.org, zenodo.org and hexagonmath.org),
 with "univalent", "absolutely convergent power/Taylor series", "Peano curve", "positive area/measure", "conformal", and in OpenAlex the works listed as citing the
 papers of 1952 *Conformal mapping of a Jordan region whose boundary has positive two-dimensional measure* (Michigan Math. J., doi 10.1307/mmj/1028989724),
 *Conformal mappings and Peano curves* (same journal, doi 10.1307/mmj/1028989728) and *On the Peano curves associated with some conformal maps* (Proc. AMS 1955,
 doi 10.1090/s0002-9939-1955-0072227-5). Only titles were inspected. No answer to 6.19 was found. MathSciNet and the full texts of these papers were not consulted.

## Remarks added after the review

An independent AI referee assumed an error, rederived every displayed inequality, and found **the proof correct,
with no repair needed** ([report](../univalent-review/REPORT.md)). Not human peer review and no formal
verification; the proof's real parameters (l₁ < e^{−2^100}) cannot be simulated.

1. **Problem.** 6.19 reads as quoted in arXiv:1809.07200v2. The theorem gives (a) after normalisation, which keeps
   Σ|a_n| finite and the area positive, and (b) follows. The book names no proposer.
2. **Lemma 1.** The product is exact, since Σ_σ u_σ ζ_σ^{−k} = Π 2 sin(k l_j). Independence is built in, not
   assumed: l_j = π/Q_j with Q_j | Q_{j+1} makes the mean of Π|sin| over a period at most (2/3)ⁿ; decreasing
   weights handle the rest, including small k. The product, not the weights, gives the decay (weights alone cost
   about 1 per level); the computed cost falls from 1.21 to 0.45 over levels 1–8. The scale s_n ≈ 2^{−n/2} is
   exactly what the area needs.
3. **Lemma 3, (3.4):** the mother term is at least 1/10 in the stated units and the losses are far below 1/20.
   **Lemmas 2 and 4:** the detour factor is 1.74 < 2; only the tail E_m uses the detour, the main term is
   integrated over a convex set.
4. **Section 5:** the cases are exhaustive; the delicate one, C2(i), works because Re(1+T) ≥ 1. The argument
   treats arbitrary points of the closed disc and the limit function itself, so no prime-end or limit argument is
   needed.
5. **Area:** the rectangles need not lie in f(T) or be nested: shrinking closed neighbourhoods of the compact set
   f(T) each have area ≥ 4√2, so f(T) does too. The positive area comes from a Cantor set of length and capacity
   zero on the circle; no known theorem contradicts this.
6. **Checks by the referee.** Ball arithmetic on the constants and parameter inequalities of Lemmas 2–5 and
   Section 5, levels 0–12: no failure. An independent univalence test on levels 0–2 with mild parameters: winding
   number 1 at all 900 sample points; with the mouth condition broken on purpose, 111 of 900 are 2.
7. **Priority is not established.** No answer to 6.19 was found (web, zbMATH, OpenAlex, the arXiv API; several
   queries failed). **To read before any novelty claim:** Lohwater–Piranian, "Conformal mapping of a Jordan region
   whose boundary has positive two-dimensional measure" (Michigan Math. J. 1 (1952), 1–4), and
   Piranian–Titus–Young (ibid., 69–72); neither could be opened. The "1985–86 papers" are one paper by A. S. Belov
   and its translation, on lacunary series, not univalence. Also not reached: MathSciNet, Pommerenke's book, the
   full texts of Belov, Salem–Zygmund and Schaeffer.
