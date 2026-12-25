# Slices of the Brownian sheet with uncountably many zeros and double times

**Status: AI-generated research draft, not peer reviewed.**

## 1. Source, question, verdict

Source: D. Khoshnevisan, *Slices of a Brownian sheet: new results and open problems* (Progr. Probab. 59, 2008, 135–174),
<https://arxiv.org/abs/math/0510518>, Section 8. B is the two-parameter Brownian sheet in R^d.

> **Open Problem 1.** Suppose d ∈ {2, 3}. Is it true that outside a single null set, B^{-1}{0} ∩ ({s} × (0, ∞)) is a finite set
> for all s > 0? *I conjecture that the answer is "no." In fact, it is even possible that there exists a non-trivial measure
> function φ such that: (i) lim_{r→0} φ(r) = ∞; and (ii) H_φ-measure of B^{-1}{0} ∩ ({s} × (0, ∞)) is positive for some s > 0.*

> **Open Problem 3.** Let d ∈ {4, 5}. Then is it true that outside a single null set, Y_d(s) [= {(t1,t2): B(s,t1) = B(s,t2)}]
> is a finite set for all s > 0? *The answer to this question is likely to be "no." In fact, as was conjectured for Open Problem 1,
> here too there might exist slices that have positive H_φ-measure in some gauge φ. If so, then there are in fact values of s for
> which Y_d(s) is uncountable.*

Condition (i) must be a misprint for lim φ(r) = 0: if φ(r) → ∞, every nonempty set has infinite H_φ-measure and nothing is
asserted. The last quoted sentence (positive measure ⇒ uncountable) also needs φ(0+) = 0. We read (i) as φ(0+) = 0.
Y_d(s) is read off the diagonal, since the diagonal is always contained in Y_d(s).

**Prior work.** K. Chen's thesis (EPFL no. 11211, 2026, doi:10.5075/epfl-thesis-11211, Theorems 1.3.1–1.3.4) states the yes/no answers:
finite for d = 3 and d = 5; some slices *infinite* for d = 2 and d = 4. So the literal Open Problems 1 and 3 are **not** claimed as new
here. The thesis does not state uncountability or anything about a gauge; its sheet proofs for d = 2, 4 are sketches by comparison with
additive Brownian motion ("not a very deep argument", Remark 4.3.9), and Y. Shmalo (zenodo 24233317, Remark 1.2) points out a wrong
covariance in the d = 4 case.

**Verdict.** The stronger conjecture (positive H_φ-measure, uncountable slices) is **proved** for d = 2 and, for double times, for d = 4.
It is false for d = 3 and d = 5, where the sets are finite. The proof also gives a complete proof of the "infinite" statements.

## 2. Theorems

Z(s) = {t > 0 : B(s,t) = 0};  Y*(s) = {(u,v) : 0 < u < v, B(s,u) = B(s,v)}.

**Theorem 1.** (a) Let d = 2. Almost surely every nonempty open interval I ⊂ (0,∞) contains an s such that Z(s) contains a Cantor set
(a nonempty compact perfect totally disconnected set). (b) Let d = 4. The same holds with Y*(s) in place of Z(s).

**Theorem 2.** In both cases there is a deterministic nondecreasing φ : (0,1) → (0,1] with φ(0+) = 0 such that, almost surely, every
nonempty open interval I contains an s with H_φ(Z(s)) > 0 (respectively H_φ(Y*(s)) > 0).

**Theorem 3 (elementary; the finiteness is in Chen's thesis).** Almost surely, for all s > 0 at once: if d = 3 then #Z(s) ≤ 2; if d = 5
then #Y*(s) ≤ 2.

**Not claimed.** No explicit φ; nothing on the size of the set of exceptional s; no optimality of the bound 2 in Theorem 3; no claim to
priority for the "finite/infinite" answers.

## 3. Notation

Two cases: **(Z)** ℓ = 1, d = 2; **(Y)** ℓ = 2, d = 4. So d = 2ℓ. A *base point* is τ = u ∈ (0,∞) in case (Z) and
τ = (u,v) ∈ (0,∞)² in case (Y). Put

  X(s,τ) = B(s,u) in (Z),  X(s,τ) = B(s,v) − B(s,u) in (Y).

With W the white noise in R^d, B(s,t) = W((0,s]×(0,t]), we have X(s,τ) = ∫∫ 1_{x≤s} g_τ(y) W(dx dy), g_τ = 1_{(0,u]} or 1_{(0,v]} − 1_{(0,u]}.

T_p ⊂ (0,∞)^{1+ℓp} is the open set of z = (s,τ_1,…,τ_p) whose ℓp times are pairwise distinct. X^p(z) = (X(s,τ_i))_{i≤p} ∈ R^{dp}.
An *admissible box* is a compact box I × J_1 × … × J_p ⊂ (0,∞)^{1+ℓp} whose ℓp time sides are pairwise disjoint; it lies in T_p.
|τ−τ'| is the ℓ¹ distance. C, c > 0 are constants that may change. Var(X^p(z)) = s G(τ) ⊗ I_d with G the Gram matrix of
g_{τ_1},…,g_{τ_p} in L²(dy). Since the functions 1_{(0,t]} for distinct t are linearly independent, G is positive definite, and X^p(z) has a
density f_z that is continuous in (z,x) and positive.

ψ_n is the N(0, n^{-1} Id) density on R^{dp}.

## 4. The measures L_p

**Lemma 1.** Let Q be an admissible box in T_p. For z,z' ∈ Q let K(z,z') be the density at 0 of (X^p(z),X^p(z')). Then
K(z,z') ≤ C_Q ∏_{i≤p} (|s−s'| + |τ_i−τ_i'|)^{−ℓ}, and K is integrable on Q×Q.

*Proof.* It is enough to show, for one spatial coordinate and all a,b ∈ R^p,

  V := Var(Σ a_i X(s',τ_i') − Σ b_i X(s,τ_i)) ≥ c Σ_i a_i² (|s−s'| + |τ_i−τ_i'|),   (1)

because minimising over b gives a lower bound for the conditional covariance of X^p(z') given X^p(z), and d/2 = ℓ. Let A = Σ a_i g_{τ_i'},
D = Σ b_i g_{τ_i}. If s' ≥ s then V = (s'−s)‖A‖² + s‖A−D‖². If s' < s then V = s'‖A−D‖² + (s−s')‖D‖², and since ‖A‖² ≤ 2‖A−D‖²+2‖D‖² and
s' ≥ c(s−s') on Q, V ≥ c(s−s')‖A‖² + c‖A−D‖². As ‖A‖² ≥ c|a|² on Q by compactness, it remains to bound ‖A−D‖² below by
c Σ a_i²|τ_i−τ_i'|. Fix one time side containing the coordinates t of τ_i and t' of τ_i'. Choose ρ > 0 so that the ρ-neighbourhoods of all time
sides are disjoint and avoid 0. In this neighbourhood A−D is a step function with only two jumps: ∓a at t' and ±b at t (a = a_i, b = b_i).
Let e be its value to the right of both; up to a sign, its value to the left of both is e+a−b. If t < t' the value between is e+a, and
‖A−D‖² on this neighbourhood is at least ρe² + |t−t'|(e+a)² ≥ c|t−t'|a². If t' < t the value between is e−b and we get
ρ(e+a−b)² + |t−t'|(e−b)² ≥ c|t−t'|a². Sum over the sides. This proves (1).
For integrability, ∫_{J_i} (r+|τ−τ'|)^{−ℓ}dτ' ≤ C(1+log⁺(1/r)) since J_i has dimension ℓ, and ∫_0^1 (1+log(1/r))^p dr < ∞. ∎

**Lemma 2.** There are a subsequence (n_k) and random Radon measures L_p on T_p (p ≥ 1) such that, almost surely, for all p,
ψ_{n_k}(X^p(z))dz → L_p vaguely on T_p. Moreover:
1. for f ∈ C_c(T_p) supported in an admissible box, and for f the indicator of an admissible box, ∫fψ_n(X^p)dz → ∫f dL_p in L²;
2. almost surely X^p = 0 on supp L_p;
3. (Palm formula) for every Borel H ≥ 0 on T_p × C([0,∞)²,R^d),
 E∫H(z,B) L_p(dz) = ∫_{T_p} f_z(0) E_z[H(z,B)] dz, where P_z is the law of B given X^p(z) = 0.

*Proof.* E[ψ_n(X^p(z))ψ_m(X^p(z'))] is the density at 0 of a Gaussian vector whose covariance is that of (X^p(z),X^p(z')) plus a
nonnegative matrix; so it is at most K(z,z') and converges to K(z,z') for z ≠ z' generic. By Lemma 1 and dominated convergence ∫fψ_n(X^p)dz is
Cauchy in L². For every admissible rational box Q take a countable dense subset of C_c(int Q), and a diagonal subsequence along
which all these integrals converge a.s.; with partitions of unity this gives vague convergence. The set {|X^p| > η} is open and ψ_n(X^p) → 0
uniformly on it, so L_p does not charge it; this is 2.

For 3, let f ∈ C_c(int Q) and G bounded continuous on path space. Put Γ_z = Cov(B,X^p(z))Var(X^p(z))^{-1}, continuous in z.
B − Γ_zX^p(z) is independent of X^p(z), so
E∫fψ_n(X^p(z))G(B)dz = ∫∫ f(z)ψ_n(x)f_z(x) E[G(B−Γ_zX^p(z)+Γ_z x)] dx dz → ∫ f(z) f_z(0)E_z[G]dz,
and the left side tends to E[G∫f dL_p] by L² convergence. Both sides of 3 are σ-finite measures in H that agree on
products f·G, so they agree. In particular L_p a.s. gives no mass to a fixed Lebesgue-null set, e.g. a box boundary, which gives 1 for
indicators. ∎

Let 𝒟_p be a countable family containing, for each pair of admissible rational boxes Q ⊂ int Q', a continuous f with 1_Q ≤ f ≤ 1_{int Q'}. Enlarge
the family used in the diagonal argument by 𝒟_p.

## 5. The splitting lemma

For z = (s,τ_1,…,τ_p) ∈ T_p, j ≤ p and ε > 0 let S_{j,ε}(z) be the open set of z' = (s',τ'_1,…,τ'_{p+1}) ∈ T_{p+1} with s < s' < s+ε and every
time of τ'_i within ε (strictly) of the corresponding time of τ_{π(i)}, where π(i) = i for i ≤ p and π(p+1) = j. So the j-th base point has two children.

**Lemma 3.** Almost surely, for every p ≥ 1, for L_p-almost every z, for all j ≤ p and ε > 0: L_{p+1}(S_{j,ε}(z)) > 0.

*Proof.* Fix p, j. Call (z,B) *good* if for every rational ε > 0 there is f ∈ 𝒟_{p+1} with supp f ⊂ S_{j,ε}(z) and
limsup_k ∫fψ_{n_k}(X^{p+1})dz' > 0. This is a Borel property of (z,B). If it holds then, off the null set of Lemma 2, that limsup is
∫f dL_{p+1} ≤ L_{p+1}(S_{j,ε}(z)). By the Palm formula it is enough to prove

  P_z(good) = 1 for every z ∈ T_p.   (2)

*Step 1: reduction to local increments.* Fix z. For z' ∈ S_{j,ε}(z) put D(z') = (X(s',τ'_i) − X(s,τ_{π(i)}))_{i≤p+1}. Under P_z,
X^{p+1}(z') = D(z') a.s. Let t_1,…,t_{ℓp} be the times in z, T = 1+max t_m, and
R_ε = (s,s+ε]×(0,T] ∪ ⋃_m (0,s]×(t_m−ε,t_m+ε), F_ε = σ(W restricted to R_ε). For ε < 1 small, D(z') for z' ∈ S_{j,ε}(z) is a function of the noise on R_ε. Let
A_ε = {there is f ∈ 𝒟_{p+1} with supp f ⊂ S_{j,ε}(z) and limsup_k ∫fψ_{n_k}(D(z'))dz' > 0} ∈ F_ε.
The events A_ε decrease as ε ↓ 0, and (2) says P_z(A_ε) = 1 for all small ε.

*Step 2: P_z and P are equivalent on F_ε for small ε.* Write X^p(z) = X_in + X_out, the parts from the noise in and off R_ε. They are independent, and
X_out has covariance s G_ε ⊗ I_d with G_ε the Gram matrix of the g_{τ_i} restricted to (0,∞) minus the ε-neighbourhoods of the t_m. For ε less than a third of
the smallest gap between 0 and the times these restrictions are still linearly independent, so X_out has a positive bounded density f_out. Hence
dP_z/dP = f_out(−X_in)/f_z(0) > 0 on F_ε.

*Step 3: zero–one law.* The sets R_{1/n} decrease to a Lebesgue-null set, so up to null sets F_{1/n} is generated by the noise on the disjoint sets R_{1/m}∖R_{1/(m+1)}, m ≥ n, which are independent. By Kolmogorov's law P(⋂_ε A_ε) ∈ {0,1}. So if P(A_ε) ≥ c₀ > 0 for all small ε
(c₀ may depend on z, not on ε), then P(A_ε) = 1 for all small ε, and (2) follows from Step 2.

*Step 4: lower bound for P(A_{6r}).* Let r > 0 be small and let Q_r be the box of all z' with s' = s+rh, h ∈ [1,2], and times t' = t+rk, where t is the corresponding parent time,
k ∈ [1,2] for the children i ≤ p and k ∈ [4,5] for the child i = p+1. It is an admissible box inside S_{j,6r}(z), so some f ∈ 𝒟_{p+1} has 1_{Q_r} ≤ f and supp f ⊂ S_{j,6r}(z). Let
N_n = ∫_{Q_r}ψ_n(D(z'))dz'. We show that for r ≤ r₀ and n ≥ 1/r

  E N_n ≥ c₁ r,  E N_n² ≤ C₁ r²,   (3)

with c₁, C₁ independent of n and r. Then P(N_n ≥ c₁r/2) ≥ c₁²/(4C₁) by Paley–Zygmund, by the reverse Fatou lemma limsup_k N_{n_k} ≥ c₁r/2 with at least this probability, and
P(A_{6r}) ≥ c₁²/(4C₁).

*First moment.* In one spatial coordinate Var(Σa_iD_i(z')) = (s'−s)‖Σa_i g_{τ'_i}‖² + s‖Σa_i(g_{τ'_i} − g_{τ_{π(i)}})‖² ≤ C r|a|², because each g_{τ'_i}−g_{τ_{π(i)}} is a sum of at most two
signed indicators of intervals of length ≤ 5r. So the density at 0 of D(z') plus an independent N(0,n^{-1}Id) vector is at least c(r+1/n)^{−d(p+1)/2} ≥ c r^{−ℓ(p+1)}. Since |Q_r| = c r^{1+ℓ(p+1)}, E N_n ≥ c₁r.

*Lower variance bounds.* For z',z'' ∈ Q_r write δ = |s'−s''|, δ_i = |τ'_i−τ''_i|. We claim, in one spatial coordinate, for all a,b ∈ R^{p+1} and r ≤ r₀,

  Var(Σa_iD_i(z')) ≥ c r|a|²,   (4)

  V := Var(Σa_iD_i(z'') − Σb_iD_i(z')) ≥ c[ δ( Σ_{i≤p, i≠j}a_i² + (a_j+a_{p+1})² ) + Σ_{i≤p+1} a_i²δ_i ].   (5)

(The two children of j see almost the same increment in s, so δ controls only the sum a_j+a_{p+1}; this is the point where the bound (1) is lost.)

Put A = Σa_i g_{τ''_i}, D = Σb_i g_{τ'_i}, and let A⁰, D⁰ be the same sums with g_{τ_{π(i)}} subtracted from each term. The strip x ≤ s contributes s‖A⁰−D⁰‖² to V. The strip s < x contributes
δ‖A‖² + (s'−s)‖A−D‖² if s'' ≥ s', and (s''−s)‖A−D‖² + δ‖D‖² if s'' < s'; as s''−s ≥ r ≥ δ, in both cases it is at least (δ/4)‖A‖².
Off the 6r-neighbourhoods of the t_m we have A = Σ_{i≤p,i≠j}a_ig_{τ_i} + (a_j+a_{p+1})g_{τ_j}; the Gram matrix of the g_{τ_i} restricted to this set is bounded below for r ≤ r₀. This gives the first part of (5).

Now ‖A⁰−D⁰‖². It is supported in the disjoint intervals (t_m,t_m+5r). Consider the interval at a time t of a base point τ_i, i ≠ j, and let t+rk', t+rk'' be the times in z', z'' (k',k'' ∈ [1,2]). Up to sign A⁰−D⁰
is a_i1_{(t,t+rk'']} − b_i1_{(t,t+rk']}. If k'' > k' its square integral is ≥ r|k''−k'|a_i². If k'' < k' it is ≥ r(a_i−b_i)² + r|k'−k''|b_i² ≥ c r|k'−k''|a_i². At a time t of τ_j there are two children, with coefficients a,b and
positions k',k'' ∈ [1,2], and α,β and positions κ',κ'' ∈ [4,5]. On (t+2r,t+4r) the function is e := α−β. Beyond t+4r the previous argument, using the value e on an interval of length 2r, gives ≥ c r|κ'−κ''|α². Below t+2r: if k'' > k' the function is a+e on an interval of length r|k''−k'|, and
r|k''−k'|(a+e)² + 2re² ≥ c r|k''−k'|a²; if k'' < k' it is a−b+e on (t,t+rk'') and e−b between the two, and r(a−b+e)² + r|k'−k''|(e−b)² ≥ c r|k'−k''|a². Summing over all times gives the second part of (5). For (4) take only s‖A⁰‖²: at a time of τ_i, i≠j, it is ≥ r a_i²; at a time of τ_j it is ≥ 2rα² + r(a+α)² ≥ c r(a²+α²).

*Second moment.* By (4) the determinant of the covariance of D(z') is ≥ c r^{d(p+1)}. Put x = δ_j, y = δ_{p+1}. The quadratic form in brackets in (5) has determinant ∏_{i≤p,i≠j}(δ+δ_i)·(xy+δ(x+y)). Therefore the density at 0 of (D(z'),D(z'')), also after adding independent noise, is at most
C r^{−ℓ(p+1)} ∏_{i≤p,i≠j}(δ+δ_i)^{−ℓ} (xy+δ(x+y))^{−ℓ}.
Substitute δ = rh, δ_i = r·(…). The integral over Q_r×Q_r is r^{2(1+ℓ(p+1))} r^{−ℓ(p+1)} r^{−ℓ(p−1)−2ℓ} = r² times at most

  C∫_0^1 (1+log(1/h))^{p−1} 𝓘(h) dh,  𝓘(h) = ∫∫ (|ξ||η| + h(|ξ|+|η|))^{−ℓ} dξ dη,

ξ, η over bounded sets in R^ℓ. For ℓ = 1, integrating over y first,
𝓘(h) ≤ C∫_0^1 (x+h)^{−1} log(1+(x+h)/(hx)) dx ≤ C∫_0^1 (x+h)^{−1}[log(1+1/h)+log(1+1/x)]dx ≤ C(1+log(1/h))²
(split at x = h). For ℓ = 2, in polar coordinates, ∫_0^1 y dy/(y(x+h)+hx)² ≤ (x+h)^{−1}∫_0^1 dy/(y(x+h)+hx), and the extra factor x/(x+h) ≤ 1 reduces to the case ℓ = 1.
(The bounded ranges are normalised to [0,1]; this only changes C.) So the integral is finite, (3) holds and Lemma 3 is proved. ∎

## 6. Existence of a starting point

**Lemma 4.** Almost surely L_1(I × (0,∞)^ℓ ∩ T_1) > 0 for every nonempty open interval I ⊂ (0,∞).

*Proof.* Let I be a rational compact interval in (0,∞), J = [1,2] in case (Z), J = [1,2]×[3,4] in case (Y), J_n = 2^{−n}J. For ε > 0 let ψ^ε be the N(0,ε Id) density on R^d. Since (B(s,2^{−n}t)) has the law of 2^{−n/2}B, ∫_{I×J_n}ψ^ε(X)dz
has the law of 2^{−nℓ+nd/2}∫_{I×J}ψ^{2^nε}(X)dz, and d/2 = ℓ. The argument of Lemma 2 gives L² limits as ε → 0 through real values, so L_1(I×J_n) has the law of L_1(I×J). As E L_1(I×J) = ∫f_z(0)dz > 0, the events
E_n = {L_1(I×J_n) > 0} have the same probability c > 0, and P(limsup E_n) ≥ c. Up to null sets E_n depends only on the noise in (0,max I]×(0,4·2^{−n}]; these sets decrease to a null set, so P(limsup E_n) = 1. ∎

## 7. Proof of Theorem 1

Work on the almost sure event of Lemmas 2, 3, 4, and fix I. We construct admissible rational boxes Q_n = I_n × ∏_{σ∈{0,1}^n} J_σ ⊂ T_{2^n} with L_{2^n}(int Q_n) > 0, I_0 ⊂ I, I_{n+1} ⊂ int I_n, J_{σ0},J_{σ1} ⊂ int J_σ and diam I_n, diam J_σ ≤ 2^{−n} for n ≥ 1.

By Lemma 4, L_1 charges the open set int I×(0,∞)^ℓ∩T_1, which is a countable union of interiors of admissible rational boxes contained in I × (0,∞)^ℓ; this gives Q_0. Given Q_n, choose a point z ∈ int Q_n for which the conclusion of Lemma 3 holds (L_{2^n}-almost every point does). Split its first base point: with ε small,
L_{2^n+1}(S_{1,ε}(z)) > 0, and all points of S_{1,ε}(z) have s' ∈ int I_n and each base point in the interior of the J_σ of its parent. Choose in this set a point for which Lemma 3 holds at level 2^n+1, and split the second original base point, with a new small ε; continue until each of the 2^n original base points has been split. The final open set in T_{2^{n+1}}, contained in the set of configurations with s' ∈ int I_n and exactly two base points in each int J_σ, has positive L_{2^{n+1}}-measure. Cover it (after relabelling coordinates, under which L is invariant) by countably many interiors of small admissible rational boxes contained in it; one of them has positive measure, and this is Q_{n+1}.

Let {s*} = ⋂I_n and, for σ ∈ {0,1}^ℕ, {τ_σ} = ⋂_n J_{σ|n}. By Lemma 2(2) there is z_n ∈ Q_n with X^{2^n}(z_n) = 0. Its coordinates s_n and τ^{(n)} ∈ J_{σ|n} satisfy X(s_n,τ^{(n)}) = 0 and converge to s* and τ_σ. By continuity X(s*,τ_σ) = 0. The map σ ↦ τ_σ is continuous, and injective since J_{σ0}∩J_{σ1} = ∅, so its image 𝒦 is a Cantor set. In case (Z) 𝒦 ⊂ Z(s*). In case (Y) the two time sides of Q_0 are disjoint, so u ≠ v on 𝒦 with a fixed order; exchanging coordinates if necessary, 𝒦 ⊂ Y*(s*). Finally s* ∈ I. ∎

(Relabelling: L_p is invariant under permutations of the base points because |X^p| is.)

## 8. Proof of Theorem 2

Let I_1, I_2, … enumerate the compact rational intervals. For I = I_m carry out the construction of Section 7 choosing at each step the first box, in a fixed enumeration of the countable set of admissible rational boxes, that satisfies all requirements; such a box exists by Section 7. Then the boxes are measurable functions of ω. Let Δ_n^{(m)} > 0 be the minimum over distinct σ,σ' ∈ {0,1}^n of the distance between J_σ and J_σ'.
Choose deterministic η_1 > η_2 > … → 0, η_1 < 1, with P(Δ_n^{(m)} < η_n) ≤ 2^{−n} for all m ≤ n. By Borel–Cantelli, a.s. for every m, Δ_n^{(m)} ≥ η_n for all n ≥ n_0(m,ω). Put φ(r) = 2^{−n} for η_{n+1} ≤ r < η_n and φ(r) = 1 for r ≥ η_1. It is nondecreasing and φ(0+) = 0.

Let ν be the image on 𝒦 of the uniform measure on {0,1}^ℕ. If A has diameter in [η_{n+1},η_n) with n ≥ n_0, then A meets at most one J_σ with |σ| = n, so ν(A) ≤ 2^{−n} = φ(diam A). A set of diameter 0 has ν-measure 0. So any countable cover of 𝒦 by sets A_i of small diameter has Σφ(diam A_i) ≥ ν(𝒦) = 1, that is H_φ(𝒦) ≥ 1. Every nonempty open interval contains some I_m. ∎

(To have φ continuous, replace it by a continuous nondecreasing majorant with limit 0 at 0+.)

## 9. Proof of Theorem 3

Let q be the number of real parameters and N the dimension of a field Φ, and suppose N/2 > q. Let Φ be one of
* d = 3: Φ = (B(s,t_1),B(s,t_2),B(s,t_3)), t_i distinct, q = 4, N = 9;
* d = 5: Φ = (B(s,v)−B(s,u), B(s,w)−B(s,u)), u,v,w distinct, q = 4, N = 10;
* d = 5: Φ = (B(s,v_i)−B(s,u_i))_{i≤3}, six distinct times, q = 7, N = 15;
* d = 5: Φ = B(s,u), q = 2, N = 5.

On a compact box of parameters with s bounded away from 0 and the times in disjoint compact subintervals of (0,∞), Φ(z) has a density bounded uniformly in z and is Hölder of every order γ < 1/2, with E exp(λ‖Φ‖_γ²) < ∞ for small λ. Divide the box into C δ^{−q} cubes of side δ. If Φ vanishes in a cube with centre z_0, then |Φ(z_0)| ≤ Cδ^{γ}‖Φ‖_γ, so
P(Φ has a zero) ≤ C δ^{−q}(δ^{γ'})^{N} + P(C‖Φ‖_γ > δ^{γ'−γ}) for γ' < γ. With γ'N > q both terms tend to 0. Countably many boxes cover all cases. So a.s. no Φ in the list has a zero.

For d = 3 no slice has three distinct zeros. For d = 5 no slice has a triple time or a zero, so distinct pairs in Y*(s) involve disjoint sets of times, and there are no three such pairs. Hence #Z(s) ≤ 2 and #Y*(s) ≤ 2, for all s > 0. ∎

## 10. Checks

* `check.py` computes the conditional covariance of D(z'') given D(z') exactly for p = 2, j = 1 and random points of Q_r, in both cases, and compares it with the quadratic form in (5) (all divided by r). The smallest generalised eigenvalue found over 1500 random pairs was, for r = 1/30, 10⁻², 10⁻³, 10⁻⁴: 0.23, 0.26, 0.26, 0.25 in case (Z) and 0.33, 0.39, 0.41, 0.41 in case (Y). This supports the uniformity in r in (5); it proves nothing.
* Consistency: Khoshnevisan's Theorem 1.2 (Z(s) has dimension 0 for all s, d = 2) and Shmalo's result (Y*(s) has dimension 0 for all s, d = 4) are compatible with Cantor sets of dimension 0; Section 7 gives no control of the gaps.
* Points that deserve a second reading: (i) the Palm formula is applied to functionals of the approximations ψ_{n_k}(X^{p+1}), not of L_{p+1}, because L_{p+1} is defined only P-a.s. and P_z is singular to P; (ii) inequality (5) for the two children of the same base point; (iii) the zero–one law is used under P for increments and then moved to P_z.

## 11. Literature

* D. Khoshnevisan, arXiv:math/0510518 (source).
* K. Chen, EPFL thesis no. 11211 (2026): Theorems 1.3.1–1.3.4, Chapter 4. Read in the parts used above. It splits multiple points of additive Brownian motion with a Palm formula, following Le Gall's work on planar Brownian motion; the same idea is used here, for the sheet itself.
* Y. Shmalo, zenodo.org/records/24233317 (2026): Y*(s) has dimension 0 for all s, d = 4, 5.
* K. Chen, G. Woessner, arXiv:2405.20019: Open Problem 4 of the source.
* arXiv:2611.17002 (2026; abstract only read): gauges for level sets of planar Brownian motion, h_0(r) = 1/log(1/r) for some levels. It concerns a single path, not slices of the sheet, but suggests what an explicit φ might be here.
* Searched for the uncountable or gauge statement: OpenAlex (papers citing the source, and title/topic queries), Crossref, zbMATH (some queries failed), general web, and web searches restricted to arxiv.org, zenodo.org and hexagonmath.org. Nothing found. Not searched: MathSciNet, Google Scholar. Not opened: Penrose, *Quasi-everywhere properties of Brownian level sets and multiple points* (Stochastic Process. Appl. 36 (1990)), the older paper closest in subject.

## Remarks added after the review

An independent AI referee rederived every step and found **no error in any theorem or in Lemma 3**; Theorem 2
needs a one-line repair ([report](../sheet-slice-review/REPORT.md)). Not human peer review. The edits below have
not been carried out in the text above.

1. **Repair to Theorem 2.** The source's definition of "measure function" also requires φ(2x) = O(φ(x)), which the
   constructed φ need not satisfy; requiring η_{n+1} ≤ η_n/2 fixes it. Optional: also requiring η_n ≤ exp(−4ⁿ)
   gives φ(r)/r^α → ∞ for every α > 0, which covers the other sensible reading of the misprint.
2. **The three steps the author doubted hold.** Inequality (5) holds with constants independent of r. The Palm
   step is sound: "good" is defined only through the fixed approximations and L_{p+1} is identified afterwards,
   P-almost surely. The zero–one law is used under P, and equivalence is applied at one fixed small ε at a time.
3. **Logarithms** appear only in h = |s′−s″|/r and are integrable over the free s-direction, so E N ≍ r and
   E N² ≍ r² with no logarithm in r.
4. **Source.** The quotations are exact, and reading (i) as φ(0+) = 0 is forced. The gauge conjecture is proved for
   d = 2 and, off the diagonal, for d = 4; it is false for d = 3 and d = 5. Theorem 3's finiteness is Chen's.
5. **Prior art.** No source stating uncountable slices or a gauge for d = 2 or 4 was found. Chen's thesis (relevant
   parts read) is the closest: it adds one zero per step and concludes "a countably infinite set of zeros"; its
   proof for the sheet is a sketch and its d = 4 step (4.42) is wrong, as Shmalo says. The splitting method is in
   the style of Le Gall and Chen, so only the results should be called new. Penrose 1990 was not reached in full
   (its review describes d = 1 level sets and finite-multiplicity planar points for quasi-every path); it very
   probably does not pre-empt these theorems, but this is unconfirmed.
6. **Small edits.** Insert a rational box around Q_r in Step 4 of Lemma 3. Cite Lyons 1986, Mountford 1990,
   Penrose 1989 and Le Gall on points of infinite multiplicity.
7. **Numerics by the referee** (its own code, not rigorous): the smallest eigenvalue ratio for (5) is stable
   between r = 10⁻² and 10⁻⁵ (0.227 and 0.238 for d = 2, p = 2); E N²/(E N)² levels off down to r = 10⁻⁸; a
   deliberately wrong version of (5) fails.
