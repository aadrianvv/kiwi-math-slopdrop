# A discrete singular inner function that is a uniform limit of continuous ones

*AI-generated research draft. Not peer reviewed.*

## The question

K. Stephenson, Problem 8.19 in W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*
([arXiv:1809.07200](https://arxiv.org/abs/1809.07200)). For a positive singular measure μ on the unit circle T let
S_μ(z) = exp{ ∫ (z+e^{iθ})/(z−e^{iθ}) dμ(θ) }. "The function S_μ is said to be discrete if μ is discrete, and continuous
if it has no discrete part. If S_μ is discrete, does there exist some δ > 0 such that ‖S_μ − S_ν‖_∞ > δ for all continuous
functions S_ν? The answer is 'no' if 'discrete' and 'continuous' are interchanged." The book adds: "No progress on this
problem has been reported to us." (The book prints "μ ≥ 1 be a singular measure"; we read μ ≥ 0.)

## Verdict: answered in the negative (δ need not exist)

**Theorem.** There are a discrete singular measure μ on T and continuous singular measures ν_1, ν_2, … on T such that
‖S_μ − S_{ν_k}‖_∞ → 0. Moreover, given any discrete μ_0, any r < 1 and any ε > 0, such a μ can be chosen
with |S_μ − S_{μ_0}| < ε on |z| ≤ r.

**Remark (δ does exist for some μ).** If μ is discrete and has an atom ζ that is an isolated point of supp μ (for instance
if supp μ is finite), then ‖S_μ − S_ν‖ ≥ 1 for every continuous ν. Let I be an open arc with I ∩ supp μ = {ζ}. If ν(I) = 0,
then S_ν is analytic across I and |S_ν(ζ)| = 1, while S_μ → 0 radially at ζ. If ν(I) > 0, then S_ν has radial limit 0 at
ν-almost every point, hence at some x ∈ I∖{ζ}, where |S_μ(x)| = 1. So the answer depends on μ, and the question, asked for all
discrete μ, has answer "no".

Not claimed: a characterisation of the discrete μ for which δ exists.

**Idea.** On a half-plane {Re w > 0} the function e^{−w} is a single atom (at ∞). We multiply it by a Blaschke product of tiny
mass and obtain, up to a uniform error ε, the product of two atoms of half the size and a Blaschke product (Step Lemma, §3). Repeating
this for the two atoms, e^{−w}A ≈ S_νB with ν continuous (§4). All zeros lie in a set so thin that the atom at ∞ hardly feels it.
We then lift to the universal covering surface of the disc minus the zeros of A and B and some extra points (§5). Zeros become singular
mass: isolated punctures give atoms, non-isolated ones do not. So the left side becomes discrete and the right side continuous.
Finally the construction is repeated for ε → 0 and we pass to the limit of the compositions (§6).

## 1. Conventions

D is the unit disc and H = {Re w > 0}; we write w = x+iy, z = a+ib for points of H. P_ζ(z) = (1−|z|²)/|ζ−z|² is the Poisson kernel and P[m] the
Poisson integral of a positive measure m on T, normalised so that P[m](0) = m(T). E_{ζ,c}(z) = exp(−c(ζ+z)/(ζ−z)), so
−log|E_{ζ,c}| = cP_ζ. With this normalisation −log|S_μ| = P[μ] and S_μ(0) = e^{−μ(T)}. "Inner" functions have
modulus 1 a.e. on T. A zero-free inner function f with f(0) > 0 is S_μ, where P[μ] = −log|f|. We use freely that for |f_j|,|g_j| ≤ 1

(1.1) |∏f_j − ∏g_j| ≤ Σ|f_j − g_j|,

and that a bounded analytic function in D (or H) whose boundary values are ≤ ε a.e. in modulus is ≤ ε.

If ζ ∈ T, c > 0, then w = c(ζ+z)/(ζ−z) maps D onto H, 0 to c, ζ to ∞, the radius [0,ζ) onto [c,∞), and E_{ζ,c} to e^{−w}.
A function exp(−c'/(w−ip)), p real, becomes, up to a unimodular constant, E_{ζ',c''} with ζ' the point corresponding to ip and
c'' = c'c/(c²+p²), the value of c'Re 1/(w−ip) at w = c. A *horoball* at ζ is a set {x > M}. For z ∈ H, b_z(w) = (w−z)/(w+\bar z)
and G(w,z) = −log|b_z(w)|.

**Zero-moving.** If |z'−z| ≤ s·Re z, s ≤ 1/2, then |b_{z'}/b_z − 1| ≤ 4s on iR. Indeed b_z(iy) = −e^{2i arg(z−iy)}
with arg ∈ (−π/2,π/2), and |arg((z'−iy)/(z−iy))| ≤ 2|z'−z|/|z−iy| ≤ 2s. Hence, if F is a Blaschke product with zeros z_n (transplanted to H),
and |z_n'−z_n| ≤ s_nRe z_n with Σs_n small, then F' = F∏(b_{z_n'}/b_{z_n}) is a Blaschke product (times a constant) with zeros z_n', and ‖F−F'‖ ≤ 4Σs_n.
(The partial products converge uniformly on iR, and their −log moduli converge in H to Σ G(·,z_n').) So the zeros of a Blaschke product may be moved
slightly, off any given countable set, at an arbitrarily small uniform cost.

## 2. Two lemmas on atoms

**Lemma 2.1.** Let u = P[m].
(a) limsup_{z→ξ} u(z)(1−|z|)/(1+|z|) ≤ m({ξ}) for ξ ∈ T.
(b) If g: D→D is analytic, g(0) = 0, and u∘g ≥ aP_ξ with a > 0, then m({η}) ≥ a for every limit point η of g(rξ) as r→1.
(c) Let Π = {Re w > M}, g: Π→D analytic, γ > 0, and u(g(w)) ≥ γ(w−M) for all large real w. Then |g(w)| → 1 as w → +∞, and every limit point
η of g(w), w→+∞, satisfies m({η}) > 0.

*Proof.* (a) P_η(z) ≤ (1+|z|)/(1−|z|) for all η, and for an open arc J ∋ ξ, P[m|_{T∖J}](z) → 0 as z→ξ. So the limsup is ≤ m(J).
(b) By Schwarz, u(g(rξ)) ≥ a(1+r)/(1−r) ≥ a(1+|g(rξ)|)/(1−|g(rξ)|). The left side is unbounded, and u is bounded on compact sets; since the
inequality and (a) apply along any sequence with g(r_nξ)→η, and |g(r_nξ)| → 1 because u(g(r_nξ))→∞, we get m({η}) ≥ a.
(c) By Schwarz–Pick (1+|g(w)|)/(1−|g(w)|) ≤ C(w−M) for large real w. So u(g(w))(1−|g|)/(1+|g|) ≥ γ/C, while u(g(w)) → ∞ forces |g| → 1. Use (a). ∎

**Lemma 2.2.** Let Z ⊂ D∖{0} be countable and relatively closed in D, and let Φ: D→D∖Z be the universal covering with Φ(0) = 0, Φ'(0) > 0.
(a) Φ is inner. For p ∈ Z, b_p∘Φ is a zero-free inner function (b_p now denotes the Blaschke factor of p in D).
(b) If a horoball at ζ ∈ T is disjoint from Z, then P_ζ∘Φ = P[m] with m discrete.
(c) If p is an isolated point of Z, then −log|b_p∘Φ| = P[m] with m discrete.
(d) If ν is a continuous singular measure, then S_ν∘Φ is a continuous singular inner function.
(e) If q ∈ Z is the limit of a sequence e_n ∈ Z∖{q}, then −log|b_q∘Φ| = P[m] with m continuous.
(f) If Z ⊂ {|z| > 1−κ}, then Φ'(0) ≥ 1−κ.

*Proof.* (a) Φ has radial limits a.e. A radial limit in D∖Z is impossible for a covering: the radius would be the lift of a path that
converges in D∖Z, and such a lift converges in D. The radial limit is a given point of Z only on a null set, by uniqueness, and Z is countable.
So |Φ| = 1 a.e. For an inner f, f∘Φ is inner; b_p∘Φ has no zeros.

(b), (c) In case (b) use the coordinate w ↔ z sending ζ to ∞ with x = P_ζ; choose M so that {x ≥ M} is disjoint from Z,
O = {x > M}, u = x∘Φ. In case (c) let u = −log|b_p|∘Φ and O = {0 < |b_p| < e^{−M}}, with M so large that {|b_p| ≤ e^{−M}} meets Z only in p.
In both cases u > M exactly on Φ^{−1}(O), and there is a holomorphic universal covering h: Π→O, Π = {Re w > M}, with x∘h = Re w or
−log|b_p∘h| = Re w respectively (h the coordinate map, or h = b_p^{−1}(e^{−w})), which is continuous up to the line Re w = M with values in D∖Z. Let Õ be a component of
Φ^{−1}(O). As Φ: Õ→O is a covering, h lifts to a map g of the closed half-plane \bar Π into D with Φ∘g = h, g(Π) = Õ, and u(g(w)) = Re w.
Write u = P[m] and let m_c be the continuous part of m, q = P[m_c] ≤ u. The positive harmonic function q∘g on Π equals γ(Re w−M) plus the Poisson integral of its
boundary values, which are ≤ M. If γ > 0, Lemma 2.1(c) gives an atom of m_c, a contradiction. So q ≤ M on Õ. Outside Φ^{−1}(O),
q ≤ u ≤ M. So q is bounded, hence the Poisson integral of its radial limits. But 0 ≤ q ≤ u, and u = −log|inner function| has radial limit 0 a.e.
So q = 0 and m is discrete.

(d) S_ν∘Φ is inner and zero-free. If its measure had an atom of mass a at ξ then P[ν]∘Φ ≥ aP_ξ, and Lemma 2.1(b) would give an atom of ν.

(e) Suppose m({η}) = a > 0. Let t = log((1+r)/(1−r)) be the hyperbolic length of [0,rη] (metric 2|dz|/(1−|z|²)), γ(t) = Φ(rη), and
ℓ(t) = −log|b_q(γ(t))|. Then ℓ(t) = u(rη) ≥ ae^t. The path γ has unit speed for the hyperbolic metric λ of D∖Z. By monotonicity λ is at least the hyperbolic metric of
D∖{q}, which in terms of ℓ is ≥ |dℓ|/ℓ (e^{−w} covers, with metric |dw|/Re w). So |d log ℓ| ≤ dt always.
Passing to a subsequence, let L_n = −log|b_q(e_n)| ≥ 10 with L_{n+1} > L_n+2. On the ring R_n: |−log|b_q| − L_n| ≤ 1, λ is at least the hyperbolic metric of
C∖{0,b_q(e_n)} in the coordinate β = b_q, i.e. ≥ |β(e_n)|^{−1}λ_{0,1}(β/β(e_n)) |dβ|, and λ_{0,1} ≥ κ_1 > 0 on {e^{−1} ≤ |·| ≤ e}. So crossing R_n takes time at least
κ_0 = κ_1(e−e^{−1}), an absolute constant. Since ℓ(t)→∞, for every large n the path has a crossing of R_n, from ℓ = L_n−1 to ℓ = L_n+1,
and during it log ℓ increases by log((L_n+1)/(L_n−1)) ≤ 3/L_n → 0. These time intervals are disjoint, so log ℓ(t) ≤ C + t − Σ(κ_0−3/L_n), the sum over the crossings completed
before t; the sum tends to ∞. This contradicts log ℓ(t) ≥ t + log a.

(f) The branch ψ of Φ^{−1} on {|z| < 1−κ} with ψ(0) = 0 maps into D, so |ψ'(0)| ≤ 1/(1−κ). ∎

## 3. The Step Lemma

**Lemma 3.1.** Let ζ ∈ T, c > 0, ε > 0, and let N ⊂ T be countable. There are points ζ_+, ζ_− ∈ T∖(N∪{ζ}), numbers c_± ∈ (0, 0.6c], Blaschke products A, B with
A(0), B(0) > 0, a unimodular constant ω, and a relatively closed set C ⊂ D such that
1. |E_{ζ,c}A − ωE_{ζ_+,c_+}E_{ζ_−,c_−}B| ≤ ε on D;
2. −log A(0) ≤ ε and c_+ + c_− − log B(0) ≤ c + ε;
3. the zeros of A and B lie in the interior of C, and accumulate only at ζ, ζ_+, ζ_−;
4. C ⊂ {|z−ζ| < ε}; C contains D∩{|z−ζ_±| < ϱ} for some ϱ > 0; every point of C can be joined to T by a segment or circular arc in C; C is disjoint from [0,ζ) and from some horoball at ζ;
5. there is a positive superharmonic function r on D with r ≥ cP_ζ on C and r(0) ≤ ε.

The second part of 2 follows from 1 at z = 0 (with a smaller ε), since |E_{ζ,c}A(0)| ≥ e^{−c−ε}. Work in H, with
E_{ζ,c} = e^{−w} and the base point X = c.

### 3.1 The function K
Fix parameters in this order: θ ∈ (0,1/16] (small, depending on X, ε), then k ∈ ℕ, then η ∈ (0,1/32], then R (large); put Y = R^{2/3}, so Y³ = R². Let

K(w) = w³/(w²+R²) · ( w²/(w²+4Y²) )^k, t(y) = θ(y−R)²/y² (y > 0).

K is rational, \overline{K(−\bar w)} = −K(w), so Re K = 0 on iR off the poles ±iR, ±2iY. The poles ±iR are simple, with residue −c_0 at both, c_0 = ½R²(1−4Y²/R²)^{−k} > 0;
and K(w) = w + O(1/w) at ∞.

Below, C_a are absolute constants, and "bounded" constants B may depend on (θ,k), but never on η or R, once R ≥ R_0(θ,k).

**(F1)** For y ≥ 0.9Y: |t'| = 2θR|y−R|/y³ ≤ 3θ, and t|t''| ≤ 1, where t'' = 2θR(3R−2y)/y⁴. (For y ≤ R, t|t''| ≤ 10θ²R⁴/y⁶ ≤ 20θ²; for y > R it is ≤ 10θ²R/y³.)
Also t(y) ≤ 2θY, by R²/(0.9Y)² ≤ 1.3 Y.

**(F2)** On {y ≥ Y, y ≠ R, ½t(y) ≤ x ≤ 2t(y)}: |Re K| ≤ B_0 and t(y)|K'(w)| ≤ B_0, B_0 = B_0(θ,k).
*Proof.* Let Y ≤ y ≤ 4Y. Then t(y) ≥ θR²/(64Y²) = θY/64, and on the disc of centre w and radius x/2 we have |w| ≤ 6Y,
|w²+4Y²| ≥ c x Y, so |w²/(w²+4Y²)| ≤ C_a/θ, and |w³/(w²+R²)| ≤ C_aY³/R² = C_a. So |K| ≤ C_a(C_a/θ)^k there, and Cauchy's estimate bounds x|K'|.
Let y ≥ 4Y. As Re K = 0 on iR and the segment from iy to w contains no pole, |Re K(w)| ≤ x sup|K'|, the sup over that segment. So it is enough to bound t(y)|K'(w)| for
0 ≤ x ≤ 2t(y). Here t(y) ≤ y/8, so y ≤ |w| ≤ 1.1y. Write K = K_1m, m = (1+4Y²/w²)^{−k}: |4Y²/w²| ≤ 1/4 gives |m| ≤ (4/3)^k, |m'| ≤ C_k/|w|.
And K_1' = w²(w²+3R²)/(w²+R²)², |w²+R²| ≥ |y−R|(y+R). Hence |K'| ≤ C_k y²/(y−R)², and t(y)|K'| ≤ C_kθ. ∎

**(F3)** For |w| ≤ 1.2Y: |K(w)| ≤ ε_1 := 2(0.5625)^k. (|w²/(w²+4Y²)| ≤ 1.44/2.56, and |w³/(w²+R²)| ≤ 1.728R²/(R²−1.44Y²) ≤ 2.)

**(F4)** J(s) := ∫_Y^∞ t(r)dr/(t(r)²+(r−s)²) ≤ C_a for all real s ≠ R.
*Proof.* For s < Y, J(s) ≤ J(Y), as |r−s| ≥ |r−Y|. Let s ≥ Y, λ = ½min(s,|s−R|). If |r−s| ≤ λ, then t(s)/9 ≤ t(r) ≤ 9t(s), and this part contributes at most
∫9t(s)dv/(t(s)²/81+v²) = 81π. For |r−s| > λ use (r−R)² ≤ 2(r−s)²+2(s−R)²: the integrand is ≤ t(r)/(r−s)² ≤ 2θr^{−2} + 2θ(s−R)²r^{−2}(r−s)^{−2}.
The first term integrates to ≤ 2θ/Y. For the second: over r ≥ s/2 it is ≤ 2θ(s−R)²·(4/s²)·(2/λ), which is 32θ|s−R|/s² ≤ 32θ if λ = |s−R|/2 (then |s−R| ≤ s), and
≤ 32θR²/s³ ≤ 32θ if λ = s/2 (then s ≤ R/2 and (s−R)² ≤ R²). Over Y ≤ r < s/2 we have (r−s)² ≥ s²/4 and it is ≤ 8θ(s−R)²/(s²Y) ≤ 8θ max(1,R²/(s²Y)) ≤ 8θ. ∎

### 3.2 Cutting off
Let β, φ: ℝ→[0,1] be smooth and nondecreasing, β = 0 on (−∞,−1], β = 1 on [1,∞), φ = 0 on (−∞,1], φ = 1 on [1.1,∞). On H put, for y > 0,
β̂ = β((x−t(y))/(ηt(y))) (β̂ = 1 if y = R), φ̂ = φ(y/Y), χ = 1−φ̂(1−β̂); and χ(x,−y) = χ(x,y). (For y ≤ Y, χ = 1.) Let

u = χ·Re K, σ = (1/2π)Δu dx dy (a signed measure on H, symmetric under y → −y).

u is smooth in H, and u = Re K near the "gate" i(−Y,Y), and where x ≥ (1+η)t(|y|); u = 0 where |y| ≥ 1.1Y, x ≤ (1−η)t(|y|).
For y > 0 write Δu = φ̂·[Re K Δβ̂ + 2∇β̂·∇Re K] + [terms containing a derivative of φ̂], and correspondingly σ = σ_R + σ_J.

*σ_J is small:* |σ_J|(H) ≤ C_aε_1. It lives in Y ≤ |y| ≤ 1.1Y, x ≤ (1+η)t ≤ 2.2θY, where |w| ≤ 1.15Y, |Re K| ≤ ε_1, |K'| ≤ 20ε_1/Y. The terms are 2Re K φ̂_yβ̂_y, −Re K φ̂_{yy}(1−β̂) and
−2(1−β̂)φ̂_y∂_yRe K. The last two are O(ε_1Y^{−2}) on an area O(Y²). In the first, |φ̂_y| ≤ C_a/Y and |β̂_y| ≤ C_a|t'|/(ηt) on a set of width 2ηt, so its integral is O(ε_1).

*σ_R* is carried by {|x−t(|y|)| ≤ ηt(|y|), |y| ≥ Y}, and has density at most C_aB_0(ηt)^{−2} by (F1), (F2).

**Identity.** Let Ê(w) = exp(−c_0/(w−iR) − c_0/(w+iR)) and h_1 = x − c_0Re(1/(w−iR)+1/(w+iR)) = −log|e^{−w}| + log|Ê|. Then

(3.1) h_1 = u + ∫G(·,z)dσ(z) on H.

*Proof.* Cut the support of σ_R into pieces of height ≈ ηt; each has |σ_R|-mass ≤ C_aB_0 (area ≤ C(ηt)²). So ∫a/(1+|z|²)d|σ|(z) is finite: it is at most a constant times (B_0/η)∫_{|y|≥Y}dy/(1+y²) plus the part from σ_J. Hence G|σ| := ∫G(·,z)d|σ|(z) is
a Green potential. As ΔG(·,z) = −2πδ_z, D := u + Gσ − h_1 is harmonic. Now u−h_1 is bounded: it is χ(Re K−h_1) − (1−χ)h_1; the rational function K − w + c_0/(w−iR)+c_0/(w+iR) has only the poles ±2iY and tends to 0 at ∞, and supp χ
stays away from ±2iY; on supp(1−χ) we have x ≤ 2t(|y|), so c_0Re 1/(w−iR) ≤ 2c_0t(y)/(y−R)² = 2c_0θ/y² for y > 0, similarly for the other terms, so h_1 is bounded there.
Thus ±D ≤ C+G|σ|. The function ±D−C is harmonic and at most a potential, hence ≤ 0. So D is bounded. At every point of iR∖{±iR}, u → 0 and h_1 → 0, and Gσ → 0 because near such a point only σ_J can be present, with bounded density. So D = 0. ∎

Let P_z(s) = 2a/(a²+(s−b)²) (z = a+ib). Taking the normal derivative of (3.1) at is, s ∉ {±R},

(3.2) 1 − c_0/(s−R)² − c_0/(s+R)² = ∂_xu(is) + ∫P_z(s)dσ(z).

Here ∂_xu(is) = (1−φ(|s|/Y))κ'(s), where K(is) = iκ(s) (κ real; K'(is) = κ'(s)); it vanishes for |s| ≥ 1.1Y. As |κ| ≤ ε_1 on |s| ≤ 1.1Y, integration by parts gives

(3.3) |∫_{s'}^{s''}∂_xu(is)ds| ≤ 4ε_1 for all s', s''.

### 3.3 Replacing σ by integer point masses
*Cells.* Consider the parts of supp σ_R in y > 0. Middle arm: levels y_0 = Y, y_{i+1} = y_i+ηt(y_i), i ≥ 0; these increase to R. Upper arm: y_0 = 2R,
y_{i+1} = y_i+ηt(y_i) for i ≥ 0 and y_{i−1} = y_i−ηt(y_i) for i ≤ 0; y_i → ∞ and y_i → R respectively. Let P_i be the part of
{|x−t(y)| ≤ ηt(y)} between consecutive levels, c_i = t(y)+iy at one of its two levels, t_i = Re c_i, ρ_i = 4ηt_i ≤ t_i/8. By (F1) P_i and the points p_i = t(y_i)+iy_i (common to two consecutive cells) lie
in the disc |z−c_i| ≤ ρ_i, and

(3.4) |σ_R|(P_i) ≤ B_1, B_1 = B_1(θ,k) (independent of η and R).

*Making the masses integers.* For the middle arm put ψ_0 = 0, for the upper arm let ψ_0 = ψ ∈ [−½,½) be free. For the other levels let ψ_i ∈ [−½,½) be determined by
ψ_{i+1} ≡ ψ_i + σ_R(P_i) mod 1 (P_i between levels i and i+1). Let σ_i' = σ_R|_{P_i} + ψ_iδ_{p_i} − ψ_{i+1}δ_{p_{i+1}}. Then n_i = σ_i'(H) is an integer, |σ_i'| ≤ B_1+1. Let M_i = ∫(z−c_i)dσ_i', so |M_i| ≤ (B_1+1)ρ_i, and with the
fixed integer L = 2⌈B_1+1⌉ put

τ_i = Lδ_{c_i+M_i/L} − (L−n_i)δ_{c_i}.

σ_i' and τ_i have the same mass and the same first moment, both lie in |z−c_i| ≤ ρ_i, and |τ_i| ≤ 3L. Let τ be the sum of all τ_i and of their mirror images under z → \bar z. Thus τ = τ^+−τ^−,
with τ^± sums of unit point masses, symmetric under conjugation; cancel common points if there are any.

*Error of one cell.* Let Λ_s(z) = 2arg(z−is) ∈ (−π,π), so b_z(is) = −e^{iΛ_s(z)}, and d/ds of the argument of b_z(is) is −P_z(s) = dΛ_s(z)/ds. Since |c_i−is| ≥ t_i ≥ 2ρ_i, expanding
2 Im log(z−is) to first order about c_i gives

(3.5) |∫Λ_s d(σ_i'−τ_i)| ≤ C_a(B_1+L)ρ_i²/|c_i−is|², and Σ_i ρ_i²/|c_i−is|² ≤ C_aη J(s) ≤ C_aη,

the sum over the cells of both arms: 16η²t_i²/(t_i²+(b_i−s)²), b_i = Im c_i, is at most C_aη times the integral of t(r)/(t(r)²+(r−s)²) over the levels of the cell. The mirror cells contribute at s what the cells
contribute at −s.

*Definition of the products.* Σ Re z/(1+|z|²) over the points of τ^± is finite, so the Blaschke products B_± = ∏ b_z over τ^± (multiplied in conjugate pairs) converge. Put

T = e^{w}·Ê·B_+/B_−, U = e^{−w}B_−, V = ÊB_+, so T = V/U.

|T| = 1 on iR∖{±iR}, T is analytic there, and by (3.2)

d/ds arg T(is) = 1 − c_0/(s−R)² − c_0/(s+R)² − ∫P_z(s)dτ(z) = ∂_xu(is) + ∫P_z(s)d(σ−τ)(z).

Here σ−τ = σ_J + Σ_i(σ_i'−τ_i) + mirror images: the point masses ±ψ_iδ_{p_i} telescope, ψ_0 = 0 at the start of the middle arm, and the remaining terms ψ_iP_{p_i}(s) tend to 0 locally uniformly in s ≠ ±R as p_i → iR or ∞.
So, by (3.3), (3.5) and ∫P_z(s)ds = 2π, for any two points of the same interval (−∞,−R), (−R,R) or (R,∞) the values of (the continuous branch of) arg T differ by at most

(3.6) C_a(ε_1 + (B_1+L)η).

*The constants.* On (−R,R): T(0) = 1, since Ê(0) = 1 and b_z(0)b_{\bar z}(0) = 1. On (R,∞) we use ψ. Let s_* = 3R and Θ(z) = Λ_{s_*}(z)+Λ_{s_*}(\bar z), so b_zb_{\bar z}(is_*) = e^{iΘ(z)}. For z = a+ib one has
Θ(z) = O(a) as b → ∞, more precisely O(aR/b²), and Θ(z)+2π = O(a/R) as z → iR. Changing τ_i to σ_i' in each cell of the upper arm changes ∫Θ by a total of at most C_a(B_1+L)η, by (3.5) at s = s_* and s = −s_*. Therefore
T(is_*) = exp i[α + O((B_1+L)η) + lim_{N,N'→∞}Σ_{−N' ≤ i < N}∫Θdσ_i'], with α independent of ψ. Let Q_{−N'} be the total σ_R-mass of the cells with −N' ≤ i < 0. The sum equals

∫_{−N' ≤ i<N}Θdσ_R + ψ_{−N'}Θ(p_{−N'}) − ψ_NΘ(p_N), ψ_{−N'} ≡ ψ − Q_{−N'} mod 1.

The last term tends to 0. The middle one is −2πψ_{−N'}+o(1) ≡ −2πψ+2πQ_{−N'}+o(1) mod 2π. And ∫_{i<0}Θdσ_R = ∫_{i<0}(Θ+2π)dσ_R − 2πQ_{−N'}, where the last integral converges absolutely since Σ_{i<0}B_1t_i < ∞. So the whole bracket is, mod 2π, α' − 2πψ + O((B_1+L)η)
with α' independent of ψ (the O-term may depend on ψ). Choose ψ with 2πψ ≡ α'. Then |T(is_*)−1| ≤ C_a(B_1+L)η. By symmetry (T(\bar w) = \overline{T(w)}) the same holds at −is_*.

Together with (3.6): |T−1| ≤ C_a(ε_1+(B_1+L)η) on iR∖{±iR}, hence |U−V| is at most this in H. Take k so large that C_aε_1 ≤ ε/2, then η so small that the second term is ≤ ε/2. This is 1, with A = B_−, B = B_+ up to constants, and ζ_± the points ±iR,
c_± = c_0X/(X²+R²) → X/2 as R → ∞, so c_± ≤ 0.6X for large R. R can be varied, so ±iR can avoid N.

**2.** All points of τ^− are points c_i (or mirror images), with multiplicity ≤ 2L, and G(X,z) ≤ 2Xa/|X−z|² ≤ 16Xt_i/b_i² for large R. Hence −log|B_−(X)| ≤ C_aXLΣt_i/b_i² ≤ C_aXLη^{−1}∫_{Y/2}^∞dy/y² ≤ C_aXL/(ηY) → 0 as R → ∞ with θ,k,η fixed.

**3, 4.** Let C = {|y| ≥ 0.9Y, 0 < x ≤ 2t(|y|)} ∪ {|w−iR| ≤ ϱ} ∪ {|w+iR| ≤ ϱ} (in H) with a small ϱ. The zeros lie in the discs |z−c_i| ≤ ρ_i ≤ t_i/8 and their mirror images, hence in the interior of C, and accumulate only at ∞, ±iR. C lies in |w| ≥ 0.8Y and in {x ≤ M} for some M,
and misses the real axis; every point is joined to iR by a horizontal segment.

**5.** Let r = 72P_H[t(|y|)1_{|y|≥0.9Y}] + ϱ, P_H the Poisson integral on H. Let w ∈ C, 0 < x ≤ 2t(y), y ≥ 0.9Y, y ≠ R, λ = ½min(y,|y−R|). Then t ≥ t(y)/9 on [y,y+λ], and x ≤ 2t(y) ≤ λ: this says 4θ(y−R)² ≤ y²·min(y,|y−R|), which holds
since 4θ|y−R| ≤ y² when |y−R| ≤ y, and 4θR² ≤ y³ when y < |y−R| (then y < R/2). So the Poisson integral is at least (t(y)/9)·(1/π)arctan(λ/x) ≥ t(y)/36, and r ≥ 2t(y) ≥ x. On the small discs r ≥ ϱ ≥ x. At the base point, using (s−R)² ≤ s²+R² for s > 0,
r(X) ≤ ϱ + (144θX/π)∫_{0.9Y}^∞(s²+R²)s^{−4}ds ≤ ϱ + 46θX(2/Y+1/2). So r(X) ≤ ε if θ was chosen small depending on X, ε, then R large and ϱ small. ∎

## 4. One atom against a continuous measure

**Lemma 4.1.** Let ζ, c, ε, N be as in Lemma 3.1. There are Blaschke products A, B with A(0),B(0) > 0, a continuous singular measure ν, a unimodular ω and a relatively closed C ⊂ D such that
1. |E_{ζ,c}A − ωS_νB| ≤ ε on D; 2. −log A(0) ≤ ε, ν(T) − log B(0) ≤ c+ε;
3. the zeros of A, B lie in the interior of C, and the set F of their accumulation points satisfies F ⊂ T, F∩N ⊂ {ζ};
4., 5. C has properties 4 (without the clause on ζ_±) and 5 of Lemma 3.1.

*Proof.* Apply Lemma 3.1 to (ζ,c) (word ∅), then to (ζ_+,c_+) and (ζ_−,c_−), and so on: for every finite word s in {+,−} we have an atom (ζ_s,c_s) with c_s ≤ 0.6^{|s|}c, and the lemma, applied with parameter ε_s, gives A_s,B_s,ζ_{s±},c_{s±}. The set C is the one of the first step.
Choose closed discs D_s about ζ_s, s ≠ ∅, of radius ≤ 4^{−|s|}, disjoint for words of equal length, D_{s±} ⊂ D_s, D_±∩D ⊂ int C, and avoiding the first |s| points of N (possible as ζ_s ∉ N); and choose ε_s so small that
the zeros of A_s, B_s and ζ_{s±} lie in the interior of D_s (property 4), and Σε_s ≤ ε. Property 2 gives c_{s+}+c_{s−}−log B_s(0) ≤ c_s+ε_s.

Let A = ∏A_s, B = ∏B_s, ν_n = Σ_{|s|=n}c_sδ_{ζ_s}. Summing property 2: −log A(0) ≤ Σε_s ≤ ε and ν_n(T) − Σ_{|s|<n}log B_s(0) ≤ c+ε. So both products converge to Blaschke products. By (1.1) and induction on n, for a unimodular ω_n,
|E_{ζ,c}∏_{|s|<n}A_s − ω_nS_{ν_n}∏_{|s|<n}B_s| ≤ Σ_{|s|<n}ε_s. Along a subsequence ν_n → ν weak*, ω_n → ω, and 1 and 2 follow.
If m ≥ n = |s|, then ν_m(D_s) ≤ c_s + e_n with e_n = Σ_{|s'|≥n}ε_{s'} → 0, and ν_m is carried by the 2^n discs D_s, |s| = n. So ν is carried by ∩_n∪_{|s|=n}D_s∩T, a set of length zero, and ν({x}) ≤ 0.6^nc+e_n for all x and n. So ν is singular and continuous.
A limit point of zeros in D is impossible, and a limit point in T is ζ, or some ζ_s, or lies in ∪_{|s|=n}D_s for every n; the latter two are not in N. All zeros of generation ≥ 1 lie in D_± ∩ D ⊂ int C. ∎

## 5. One stage for all atoms

**Lemma 5.1.** Let μ be a discrete measure, δ, κ ∈ (0,1). There are an inner function 𝒜 with 𝒜(0) ≥ e^{−δ}, an inner function 𝒜' with |𝒜'(0)| ≥ e^{−2δ}, and a covering map Φ as in Lemma 2.2 with Φ'(0) ≥ 1−κ, such that
1. (S_μ𝒜)∘Φ is a discrete singular inner function;
2. there is a continuous singular inner function V (times a unimodular constant) with ‖(S_μ𝒜)∘Φ − V‖ ≤ δ;
3. ‖𝒜−𝒜'‖ ≤ δ, and for every continuous singular inner W, (W𝒜')∘Φ is a continuous singular inner function (times a unimodular constant);
4. for each atom ζ of μ there are λ_ζ ∈ [0,1] and η_ζ ∈ T with P_ζ∘Φ ≥ (1−λ_ζ)P_{η_ζ} and Σ_ζμ({ζ})λ_ζ ≤ δ.

*Proof.* Let ζ_1,ζ_2,… be the atoms, c_j their masses, N the set of all ζ_j, u_j = c_jP_{ζ_j}. We choose inductively for j = 1,2,… radii σ_j > 2ρ_j > 0, apply Lemma 4.1 to (ζ_j,c_j) with a parameter ε_j ≤ ρ_j, getting A_j,B_j,ν_j,ω_j,C_j ⊂ B(ζ_j,ρ_j), F_j, r_j, and then choose a horoball O_j at ζ_j.

* *Neighbourhoods of the zeros.* Let N_j ⊂ int C_j be the union of closed discs Δ_a about the zeros a of A_j and of B_j, so small (hyperbolic radii tending to 0) that N_j is relatively closed in D and accumulates on T exactly at F_j.
* *Radii.* σ_j, ρ_j are so small that μ(B(ζ_j,σ_j)∖{ζ_j}) + 8μ(T)ρ_j/σ_j² + ε_j ≤ δ2^{−j−2}, ρ_j ≤ κ2^{−j}, and B(ζ_j,ρ_j) is disjoint from the closed sets \bar O_i and [0,ζ_i] for i < j (ζ_j is in none of them).
* *Horoballs.* O_j is disjoint from C_j (property 4), from N_i for i < j (possible, as ζ_j ∉ F_i), and from C_i for those i < j with |ζ_j−ζ_i| ≥ 2ρ_i.
* The numbers ε_j are also so small that |ω_j−1| is summable (possible by 1 and 2 at z = 0: E_{ζ_j,c_j}A_j(0) and S_{ν_j}B_j(0) are positive, the first ≥ e^{−c_j−1}).

*Products.* 𝒜 = ∏A_j; −log𝒜(0) ≤ Σε_j ≤ δ/4. Let 𝓑 = ∏B_j, ν = Σν_j, ω = ∏ω_j. Since Σ(ν_j(T)−log B_j(0)) ≤ Σ(c_j+ε_j) < ∞, these converge, and by (1.1) |S_μ𝒜 − ωS_ν𝓑| ≤ δ/4. ν is singular and continuous.
Move the zeros of 𝒜 slightly, inside the discs Δ_a, to interior points of these discs, to get 𝒜', and likewise those of 𝓑 to get 𝓑' (§1), so that ‖𝒜−𝒜'‖ ≤ δ/4, ‖𝓑−𝓑'‖ ≤ δ/4, |𝒜'(0)| ≥ e^{−2δ}, and no zero of 𝒜' or 𝓑' is a zero of 𝒜.

*Punctures.* Let P be the set of zeros of 𝒜 and Q that of 𝒜'𝓑'. P∪Q is discrete and closed in D, P∩Q = ∅. For each q ∈ Q choose a sequence converging to q, inside a tiny disc about q that is contained in the disc Δ_a in which q lies and contains no other point of P∪Q, these tiny discs being disjoint. Let Z be the union of P, Q and these sequences.
Z is countable and closed in D, each p ∈ P is isolated in Z, each q ∈ Q is a limit of points of Z, Z ⊂ ∪N_j, Z ⊂ {|z| > 1−κ}. Recall N_j ⊂ int C_j, so Z ⊂ ∪C_j. Let Φ be the covering map of D∖Z. By Lemma 2.2(f), Φ'(0) ≥ 1−κ.

*Horoballs avoid Z.* O_j is disjoint from N_i: for i < j and i = j by the choice of O_j, for i > j because N_i ⊂ B(ζ_i,ρ_i) is disjoint from \bar O_j.

1: −log|(S_μ𝒜)∘Φ| = Σ_jc_jP_{ζ_j}∘Φ + Σ_{p∈P}(−log|b_p∘Φ|). Each term is the Poisson integral of a discrete measure by Lemma 2.2(b),(c); the sum of these measures is discrete. The function is inner, zero-free, positive at 0.

2, 3: V = ω(S_ν𝓑')∘Φ, and (W𝒜')∘Φ: apply Lemma 2.2(d),(e) termwise.

4: Call j *bad* if |ζ_j−ζ_i| < 2ρ_i for some i ≠ j, and put λ = 1 for bad j. The bad atoms have total mass ≤ Σ_iμ(B(ζ_i,σ_i)∖{ζ_i}). Let j be good. Then [0,ζ_j) and (a possibly smaller horoball) O_j are disjoint from every C_i:
for i > j by the choice of ρ_i; for i = j by property 4; for i < j, O_j by its choice, and the radius because the distance from ζ_i to [0,ζ_j] exceeds ρ_i (it is 1 if the angle φ between them is ≥ π/2, and otherwise sin φ ≥ √2 sin(φ/2) = |ζ_i−ζ_j|/√2 ≥ √2ρ_i).
𝒞 = ∪C_i is relatively closed in D, since ρ_i → 0. Let G be the component of D∖𝒞 that contains 0. It contains [0,ζ_j) and O_j. Every point of 𝒞 is connected to T inside 𝒞∪T, so the complement of D∖𝒞 in the sphere is connected and G is simply connected. As Z ⊂ 𝒞, G ⊂ D∖Z.

Define r^{(j)} = r_j + Σ_{i≠j}s_{ij}, where s_{ij} = u_j if |ζ_i−ζ_j| < σ_i, and s_{ij} = 8c_jρ_i/σ_i² otherwise. On C_i ⊂ B(ζ_i,ρ_i), ρ_i < σ_i/2, we have s_{ij} ≥ u_j, because 1−|z|² ≤ 2ρ_i and |ζ_j−z| ≥ σ_i/2 in the second case. So r^{(j)} ≥ u_j on 𝒞. And
Σ_jr^{(j)}(0) ≤ Σ_iε_i + Σ_i[μ(B(ζ_i,σ_i)∖{ζ_i}) + 8μ(T)ρ_i/σ_i²] ≤ δ/4. In particular r^{(j)} is a positive superharmonic function.

*Claim:* there is η_j ∈ T with u_j∘Φ ≥ (c_j−r^{(j)}(0))P_{η_j}. Let f: D→G be conformal, f(0) = 0, and let g: D→D be its lift, Φ∘g = f, g(0) = 0. Write u_j∘f = P[m], m(T) = c_j. Use the coordinate in which u_j = x and O_j = Π = {x > M} (increase M a little so that the line x = M lies in G).
Apply Lemma 2.1(c) to P[m] and f^{−1}: Π→D: f^{−1}(w), w → +∞, has a limit point ξ_0 ∈ T, and m({ξ_0}) > 0. Let m' = m − m({ξ_0})δ_{ξ_0} and q = P[m']∘f^{−1}, a positive harmonic function on G, q ≤ u_j. On Π, q = γ(x−M)+Poisson integral of boundary values ≤ M. If γ > 0,
Lemma 2.1(c) applied to P[m'] shows that every limit point of f^{−1}(w), w→+∞, is an atom of m'; but ξ_0 is not. So γ = 0, q ≤ M on O_j, and q ≤ u_j ≤ M on G∖O_j. Consider q−r^{(j)}, subharmonic and bounded above on G. At points of ∂G∩D ⊂ 𝒞 its limsup is ≤ u_j−r^{(j)} ≤ 0 (r^{(j)} is lower semicontinuous),
at points of (∂G∩T)∖{ζ_j} it is ≤ 0 since u_j → 0 there. The single point ζ_j does not matter for bounded functions. So q ≤ r^{(j)} on G; at 0: c_j−m({ξ_0}) ≤ r^{(j)}(0). Finally (u_j∘Φ)∘g = P[m] ≥ m({ξ_0})P_{ξ_0}, and Lemma 2.1(b) gives the claim (if c_j ≤ r^{(j)}(0) there is nothing to prove).

So λ_{ζ_j} = min(1,r^{(j)}(0)/c_j) for good j, and the total Σc_jλ_{ζ_j} is ≤ δ. ∎

## 6. The limit

Let μ_0 be any discrete measure, U_0 = S_{μ_0}. Fix δ_k, κ_k > 0 with small sums; put e_k = Σ_{l>k}δ_l. Given U_k = S_{μ_k} with μ_k discrete and continuous singular inner functions (up to unimodular constants) V_k^{(1)},…,V_k^{(k)},
apply Lemma 5.1 to μ_k with δ_{k+1}, κ_{k+1}; it gives 𝒜_{k+1}, 𝒜'_{k+1}, Φ_{k+1}, V, and we put

U_{k+1} = (U_k𝒜_{k+1})∘Φ_{k+1} = S_{μ_{k+1}}, V_{k+1}^{(j)} = (V_k^{(j)}𝒜'_{k+1})∘Φ_{k+1} (j ≤ k), V_{k+1}^{(k+1)} = V.

By (1.1), ‖U_n−V_n^{(j)}‖ ≤ δ_j+Σ_{j<l≤n}δ_l ≤ e_{j−1} for n ≥ j.

*Convergence.* For a self-map h of D with h(0) = 0 and h'(0) ≥ 1−κ, Harnack's inequality for 1−h(z)/z gives |h(z)−z| ≤ κ(1+|z|)/(1−|z|). As |Φ_k(z)| ≤ |z| and Σκ_k < ∞, the maps Ψ_{k,n} = Φ_{k+1}∘…∘Φ_n converge locally uniformly as n → ∞ to Ψ_k: D→D,
Ψ_k(0) = 0, Ψ_k'(0) = ∏_{l>k}Φ_l'(0) > 0, and Ψ_{k,n}(z)−z is small on |z| ≤ r if Σκ is. Similarly 𝒜_k and (after multiplication by constants tending to 1) 𝒜'_k tend to 1 locally uniformly with summable errors, by 𝒜_k(0) ≥ e^{−δ_k}, |𝒜_k'(0)| ≥ e^{−2δ_k}, ‖𝒜_k−𝒜_k'‖ ≤ δ_k. So U_n → U and V_n^{(j)} → V^{(j)} locally uniformly, with

(6.1) U = (U_k∘Ψ_k)·X_k, V^{(j)} = (V_k^{(j)}∘Ψ_k)·X_k^{(j)} (k ≥ j), |X_k|,|X_k^{(j)}| ≤ 1, −log|X_k(0)| ≤ e_k, −log|X_k^{(j)}(0)| ≤ 2e_k,

and ‖U−V^{(j)}‖ ≤ e_{j−1}. U and V^{(j)} are zero-free, |·| ≤ 1, so −log|U| = P[μ], −log|V^{(j)}| = P[ν_j] with positive measures μ, ν_j on T. Also μ_k(T) = −log U_k(0) is nondecreasing and tends to μ(T) < ∞.

*μ is discrete.* Fix k and let ζ run over the atoms of μ_k, with masses c_ζ. By induction on n ≥ k there are a_n(ζ) ≥ 0, nonincreasing in n, a_k(ζ) = c_ζ, and points η_n(ζ), with

c_ζP_ζ∘Ψ_{k,n} ≥ a_n(ζ)P_{η_n(ζ)}, Σ_ζa_n(ζ) ≥ μ_k(T) − Σ_{k<l≤n}δ_l.

In fact Σ_ζa_n(ζ)δ_{η_n(ζ)} ≤ μ_n because U_n = (U_k∘Ψ_{k,n})·(function bounded by 1) and the sum over ζ of the left sides is −log|U_k∘Ψ_{k,n}|. So we may put a_{n+1}(ζ) = a_n(ζ)(1−λ_{η_n(ζ)}) and η_{n+1}(ζ) = the point belonging to η_n(ζ) in Lemma 5.1.4, and the loss in the sum is at most Σ_ημ_n({η})λ_η ≤ δ_{n+1}.
Let n → ∞, with η_n(ζ) → η(ζ) along a subsequence and a_n(ζ) ↓ a(ζ). Then c_ζP_ζ∘Ψ_k ≥ a(ζ)P_{η(ζ)}, and Σa(ζ) ≥ μ_k(T)−e_k by dominated convergence (a_n(ζ) ≤ c_ζ). By (6.1), P[μ] ≥ Σ_ζc_ζP_ζ∘Ψ_k ≥ P[Σ_ζa(ζ)δ_{η(ζ)}]. So the discrete part of μ has mass at least
μ_k(T)−e_k, for every k. This tends to μ(T). So μ is discrete, U = S_μ, and U is inner.

*ν_j is singular and continuous.* By (6.1) |U| ≤ |U_k∘Ψ_k| ≤ 1, so |U_k∘Ψ_k| = 1 a.e. on T. Hence Ψ_k has radial limits of modulus 1 a.e., since a radial limit z_0 ∈ D gives |U_k(z_0)| < 1. So Ψ_k is inner. For k ≥ j, V_k^{(j)}∘Ψ_k is therefore a zero-free inner function, and its measure has no atom, by Lemma 2.1(b) as in the proof of Lemma 2.2(d).
By (6.1) the absolutely continuous part and the discrete part of ν_j each have mass at most 2e_k. Let k → ∞. So V^{(j)} = ω^{(j)}S_{ν_j}, |ω^{(j)}| = 1, with ν_j continuous and singular.

*End of the proof.* ‖S_μ−ω^{(j)}S_{ν_j}‖ ≤ e_{j−1} → 0. At z = 0, S_{ν_j}(0) > 0 and S_μ(0) > 0 is fixed, so ω^{(j)} → 1, and ‖S_μ−S_{ν_j}‖ → 0. If Σδ_k and Σκ_k are small enough, |S_μ−S_{μ_0}| < ε on |z| ≤ r. ∎

## Numerical sanity check
`python check_step.py` (numpy; a few seconds; floating point, not part of the proof). Table (1) compares the two sides of (3.2) for R = 300, k = 2, θ = 0.15, η = 0.1 at ten points s in the gate, the middle arm and the upper arm, by quadrature
of the density of σ: they agree to the five printed decimals. Table (2) replaces one cell by its integer point masses: the mass n_i is an integer, and the phase error divided by ρ_i²/|c_i−is|² stays bounded (below 0.03) as η decreases, as (3.5) requires.

## Literature
The converse statement (continuous functions that are limits of discrete ones) and the use of omitted values and covering maps are due to K. Stephenson, *Omitted values of singular inner functions*, Michigan Math. J. 25 (1978) 91–100; the paper itself could not be opened here, and is cited from the book. The mechanism there, as we understand it, is the Frostman shift:
if S_μ omits a then (S_μ−a)/(1−\bar aS_μ) is again singular inner. That mechanism alone cannot give the theorem above, because a singular inner function with an atom takes all sufficiently small nonzero values. The approximants here are not Frostman shifts of S_μ.

Search (25 December 2026): general web search, also restricted to arxiv.org, zenodo.org and hexagonmath.org; arXiv listing of "singular inner functions"; Zenodo; OpenAlex, including all recorded citing works of Stephenson's 1978 paper and of "Inner functions under uniform topology" (1974).
Titles and abstracts only. No answer to Problem 8.19 was found. zbMATH and MathSciNet reviews were not consulted, so priority is provisional.

## Remarks added after the first review

An independent AI referee rederived every step by hand and found **no gap**
([report](../stephenson-review/REPORT.md)): the Step Lemma, Lemma 4.1, the covering step (Lemmas 2.2 and 5.1), the
limit (§6) and the Remark are correct. This is not human peer review, there is no formal verification, and the
covering step and the limit have no numerical test. A second referee was started on 25 December 2026. The edits
below have not been carried out in the text above.

1. **Tacit assumption.** §6 assumes μ₀ ≠ 0; for μ₀ = 0 start from a small atom. State it.
2. **§3.3.** B₀, B₁ and L depend only on (θ, k), because Y³ = R² makes every cell estimate scale-free, so the order
   θ, k, η, R is legitimate. In the choice of ψ the divergent masses Q cancel exactly mod 2π.
3. **Lemma 5.1(4).** The inductive order uses only earlier data; the double sums for bad and good atoms are each
   ≤ δ/4, also when the atoms are dense.
4. **Lemma 2.2(b),(c),(e).** Correct. Mortini–Nicolau (2004, §6.1) quote the basic case of (e) from Stephenson's
   1978 paper, which supports it independently; cite them.
5. **Direction.** Checked against the TeX source of arXiv:1809.07200: the 1978 result says some continuous S_μ is
   a uniform limit of discrete ones; the open direction is a discrete S_μ approximated by continuous ones, which
   is what the theorem gives; one such μ answers the question "no".
6. **Consistency with the Remark.** The constructed μ has no atom isolated in its support: each supp μ_k (k ≥ 1)
   is a perfect limit set, and this passes to the limit (proved in the report).
7. **Supporting evidence.** A weaker statement (δ cannot be chosen uniformly in μ) has a short proof, written out
   in the report: compose e^{−w} and its Frostman shift with the covering map omitting the shift's zeros and
   sequences tending to them; the distance is ≤ 2a/(1−a). It could be added as a warm-up.
8. **Numerics by the referee** (floating point): identity (3.2) holds to about 5 decimals at 34 points on the
   boundary itself. The total phase error of the integer replacement, over up to 561,263 cells, halves each time
   η does (10.38, 5.12, 2.54 at the worst point for η = 0.1, 0.05, 0.025); it becomes small only when η ≪ 1/B₁, as
   the proof allows, and no run reached a small error at that point.
9. **Priority is provisional.** No earlier answer found, but Stephenson's 1978 paper could not be opened (known
   only through the book and Mortini–Nicolau); "Two counterexamples involving inner functions" (1979) returned a
   403; "Singularities of inner functions" (1986) and "Composition of inner functions" (1994) were not opened;
   MathSciNet was not consulted. Someone with library access should read the 1978 paper before any claim.

## Remarks added after the second review

A second independent AI referee, working without the first report, found **the theorem correct and no gap**
([report](../stephenson-review2/REPORT.md)): the Step Lemma, Lemma 4.1, the covering step (Lemmas 2.2, 5.1), the
limit (§6, which needs μ₀ ≠ 0: a trivial repair) and the isolated-atom remark (δ = 1 works). It opened the first
report only after writing its verdict; the two agree on every part. Two AI referees agreeing is weaker evidence
than one human specialist. Not human peer review; no formal verification.

1. **A priori analysis.** supp μ = supp ν is forced, so atoms must accumulate at every atom. A five-line argument
   (Frostman shift of an atomless S, lifted by the covering map off its zeros) shows that no δ works uniformly in
   μ; it does not settle a fixed μ, which is the real difficulty.
2. **Step Lemma, rederived completely by another route.** Both sides are inner, so the maximum principle reduces
   everything to the boundary phase of their quotient; no estimate near the zeros or the new atoms is needed.
   Rounding defects are carried from cell to cell and telescope. Matching mass and first moment leaves a total
   phase error O((B₁+L)η), linear in η, uniform in R and in the boundary point, plus C·(9/16)^k from the gate. The
   order θ → k → η → R is consistent. The free phase ψ fixes the constant on (R, ∞); symmetry fixes the other two
   intervals.
3. **Covering and limit.** The covering facts are proved in the text, not imported; the non-isolated-puncture case
   agrees with Stephenson's result as quoted in Mortini–Nicolau §6.1. Weak* convergence alone would not keep μ
   atomic; the proof tracks individual atoms with summable loss, which suffices.
4. **Numerics** (the referee's own code, zeros built explicitly, R = 216, θ = 1, outside the text's range
   θ ≤ 1/16; floating point, sampled, truncated). For k = 2 the residual against the η → 0 prediction is 0.820,
   0.416, 0.209 at η = 0.02, 0.01, 0.005; for k = 3 it is 2.456, 1.225 at η = 0.005, 0.0025; the η-independent
   part falls from 0.477 (k = 2) to 0.058 (k = 3). No parameter choice where the proof's own bound is nontrivial
   is computationally reachable (roughly η ~ 1e-11).
5. **Cosmetic.** The multiplicity bound "≤ 2L" should be 3L; the letter B is used twice.
6. **Literature.** No answer to 8.19 found (web, arXiv, OpenAlex, Semantic Scholar, zbMATH Open, Crossref,
   Zenodo; citing works by title only). Not reached: Stephenson's 1978 paper and MathSciNet; his other papers
   were not opened. Novelty is provisional.
