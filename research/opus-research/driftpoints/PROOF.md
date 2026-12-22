# Double points of four-dimensional Brownian motion with drift: the sharp modulus test

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, theorem

**Source.** Mörters–Peres, *Brownian Motion*, Selected Open Problem 1(d), printed p. 383,
<https://www.mi.uni-koeln.de/~moerters/book/book.pdf>:

> *No double points.* Take Brownian motion {B(t) : 0 ⩽ t ⩽ 1} in dimension d = 4. Characterise those functions
> f ∈ C([0, 1], R⁴) such that the process {B(t) + f(t) : 0 ⩽ t ⩽ 1} has no double points.

**Verdict.** The *modulus-of-continuity* version is SOLVED here, subject to refereeing: the exact integral test on the
modulus is found, with proof on both sides. The critical logarithmic exponent is **p = 1/5**, and p = 1/5 itself is
harmless. The question about each individual f is only answered by the (essentially known) energy criterion of
Section 1; no more explicit description of the individual good f is claimed.

Throughout L : (0,1] → (0,∞) is nonincreasing and ω(h) = √h L(h). A function f has modulus Cω if
|f(t)−f(s)| ≤ Cω(|t−s|) for s ≠ t.

**Theorem.**

* **(A) Drifts that create double points.** If ∫₀¹ L(h)^{-5} dh/h < ∞, then for every C>0 there is a deterministic
  f : [0,1] → R⁴ of modulus Cω such that B+f almost surely has infinitely many pairs of double times.
* **(B) Harmless moduli.** Assume in addition that ω is nondecreasing near 0 and L(h²) ≤ C₀L(h) for small h.
  If ∫₀¹ L(h)^{-5} dh/h = ∞, then for every C and every deterministic f of modulus Cω, B+f almost surely has no
  double points.

**Corollary.** For ω_p(h) = √h (log(e/h))^p: if p ≤ 1/5 no drift of modulus Cω_p creates double points; if p > 1/5
some drift of modulus Cω_p (any C>0) does, almost surely.
More finely, for L(h) = (log)^{1/5}(log log)^{q} the threshold is q > 1/5.

(For L = log(e/h)^p one has L(h²) ≤ 2^p L(h), and ω_p is increasing where log(e/h) > 2p.)

In (B) the drift is fixed before the Brownian path; the null set depends on f. Peres–Sousi (arXiv:1010.2987, Theorem
1.6) is the case L = const of (B). Earlier in this repository p ≤ 1/8 and p > 1/4 were obtained; nothing from that note is
used here without proof.

**Notation.** φ_s is the density of N(0, s I₄) (s is the variance). |·| is Euclidean on R⁴; on the time plane
R² we use |w|_∞, and |w| for the Euclidean norm. C, c are absolute constants that may change from line to line;
C_κ may depend on κ. "Dyadic" means of the form 2^{-i}.

**Why 5.** One arm of a curve of amplitude L√h at time scale h, arranged like a Peano curve, comes back to
distance √h after time about h only near the boundary of its cell (probability 1/L), and then with
probability L^{-2}; the other arm contributes another L^{-2}. Section 2 does this. Section 3 shows that nothing better
is possible.

## 1. The energy criterion

Let I=[a,b], J=[c,d] ⊂ [0,1] with b<c, and K=[0,b−a]×[0,d−c] ⊂ [0,1]². For z=(u,v) ∈ K put
g(z) = f(b−u) − f(c+v). For a finite positive measure ν on K and ε>0 let

  E_ε(ν) = ∬ φ_{ε+|u−u'|+|v−v'|}(g(z)−g(z')) ν(dz)ν(dz')
     = (2π)^{-4} ∫ e^{−ε|ξ|²/2} I_ν(ξ) dξ,  I_ν(ξ)=∬ e^{−(|ξ|²/2)(|u−u'|+|v−v'|)} e^{iξ·(g(z)−g(z'))} dνdν.   (1.1)

I_ν ≥ 0, since (s,t) ↦ e^{−λ|s−t|} is positive definite. So E_ε(ν) increases as ε↓0; its limit is
E(ν) = (2π)^{-4}∫I_ν ∈ [0,∞]. By Fatou,

  ∬ φ_{|u−u'|+|v−v'|}(g(z)−g(z')) dνdν ≤ E(ν)   (φ₀(x) := ∞·1{x=0}).              (1.2)

**Proposition 1.** (i) If some probability μ on K has E(μ)<∞, then P(∃ s∈I, t∈J: B_s+f(s)=B_t+f(t)) > 0.
(ii) If this probability is positive, then some probability μ on K has E(μ)<∞.

*Proof.* With s=b−u, t=c+v write B_t−B_s = X₁(u)+X₂(v)+Z, X₁(u)=B_b−B_{b−u}, X₂(v)=B_{c+v}−B_c, Z=B_c−B_b. These are
independent, X₁, X₂ are Brownian motions and Z ~ N(0,(c−b)I₄). The event is {∃z∈K: W_z=0}, W_z = X₁(u)+X₂(v)+Z−g(z).

(i) Let Z_ε=∫φ_ε(W_z)μ(dz). Then EZ_ε=∫φ_{ε+u+v+c−b}(g(z))μ(dz) ≥ c₁>0 for all ε ≤ 1, as g is bounded. Conditionally on
X₁,X₂, Z has a density bounded by C₂, so E[φ_ε(W_z)φ_ε(W_{z'}) | X] ≤ C₂ φ_{2ε}(A) where
A = W_z − W_{z'}. A is Gaussian with mean −(g(z)−g(z')) and covariance (|u−u'|+|v−v'|)I₄. Hence EZ_ε² ≤ C₂E_{2ε}(μ) ≤ C₂E(μ).
By Paley–Zygmund P(Z_ε ≥ c₁/2) ≥ c₃>0 for all ε. If Z_ε ≥ c₁/2 then φ_ε(W_z) ≥ c₁/2 for some z, so
min_K|W| ≤ η(ε) with η(ε)→0. By continuity and compactness P(min_K|W|=0) ≥ c₃.

(ii) Z has a positive density bounded above, so ∫_{R⁴} P(∃z∈K: X₁(u)+X₂(v)+x=g(z)) dx > 0. Consider the two independent Lévy processes in
R⁶ Y₁(t)=(t,0,X₁(t)) and Y₂(t)=(0,t,X₂(t)) and the compact set F={(−u,−v,−g(u,v)): (u,v)∈K}. For a₁,a₂ ≥ 0, a point (a₁,a₂,x) is in
Y₁(R₊)+Y₂(R₊)+F iff X₁(u+a₁)+X₂(v+a₂)−g(u,v)=x for some (u,v)∈K. Writing X_i(·+a_i)=X_i(a_i)+X_i'(·), the expected
Lebesgue measure of such x does not depend on (a₁,a₂) and equals the positive integral above. So the expected Lebesgue
measure λ₆ of Y₁(R₊)+Y₂(R₊)+F is positive. By Khoshnevisan–Xiao (*Harmonic analysis of additive Lévy processes*,
arXiv:0706.4164, Theorem 1.1), which holds for all additive Lévy processes and all Borel sets, there is a probability μ on K with

  ∫_{R⁶} |μ̂_F(ω₁,ω₂,ξ)|² Π_{j=1,2} Re (1+Ψ_j)^{-1} dωdξ < ∞,  Re(1+Ψ_j)^{-1} = (1+λ)/((1+λ)²+ω_j²), λ=|ξ|²/2,

μ_F being the image of μ on F. For λ ≥ 1/2 the last factor is ≥ c·2λ/(λ²+ω_j²), and 2λ/(λ²+ω²) is the Fourier transform of
e^{−λ|s|}; so ∫_{|ξ|≥1}I_μ(ξ)dξ < ∞. For |ξ|<1, I_μ ≤ 1. Hence E(μ)<∞. ∎

The countably many pairs I,J with rational endpoints cover all pairs s<t in [0,1]. So *B+f has no double points a.s.
iff E(μ)=∞ for all such rectangles and all probabilities μ on them.*

## 2. Proof of (A): an amplified Peano curve

**2.1 Amplitudes.** Let l_n = max(1, L(9^{-n})), nondecreasing in n. The hypothesis gives Σ l_n^{-5} < ∞. Put
l'_n = min{3^{n/2}, min_{i≤n} l_i 3^{(n−i)/2}} and m(n)=⌊log₃ l'_n⌋. Then l'_{n+1}=min(√3 l'_n, l_{n+1}) and l'_n ≤ l_n ≤ l_{n+1}, so
l'_n ≤ l'_{n+1} ≤ √3 l'_n. Consequently m(0)=0, m(n+1)−m(n) ∈ {0,1}, 3^{m(n)} ≤ min(l_n, 3^{n/2}),
m(n')−m(n) ≤ (n'−n)/2+1 for n'≥n, and

  Σ_n 3^{−5m(n)} ≤ 3⁵ Σ_n (3^{−5n/2} + Σ_{i≤n} l_i^{-5}3^{−5(n−i)/2}) < ∞.                 (2.1)

Call n ≥ 1 a *fold* if m(n)=m(n−1)+1. If p is the k-th fold then m(p)=k.

**2.2 The curve.** Fix ε∈(0,1], S_n = ε3^{−n}3^{m(n)}. Level-n cells are the 9-adic intervals of length 9^{−n} in [0,1]. To each
level-n cell we attach a closed axis-parallel square of side S_n and a pair of opposite corners (entrance, exit). Level 0: [0,ε]²,
from (0,0) to (ε,ε). Let a cell have entrance x and exit x+v, v=(±S,±S), S=S_{n−1}. Its nine children, in order, have displacements:

* if n is not a fold (S_n=S/3): the componentwise products of v/3 with
  (1,1),(−1,1),(1,1),(1,−1),(−1,−1),(1,−1),(1,1),(−1,1),(1,1);
* if n is a fold (S_n=S): v,−v,v,−v,v,−v,v,−v,v.

Each child enters where its predecessor leaves, the first enters at x, and the displacements add up to v. In the first case (Peano) the nine
child squares are the nine tiles of the 3×3 subdivision of the parent square; in the second each child square *is* the parent square.
As S_n ≤ ε3·3^{−n/2} → 0, this defines a continuous γ:[0,1]→[0,ε]² mapping each cell into its square. Two facts:

(P1) *The image under γ of normalised Lebesgue measure on a level-n cell is the uniform probability on its square.* The average
of the uniform laws on the squares of the level-N descendants is the uniform law on the parent square, for every N (both rules
preserve this), and it converges weakly to the image measure as S_N→0.

(P2) *If no level in (p,N] is a fold, distinct level-N cells inside one level-p cell have squares with disjoint interiors.*

**2.3 Modulus.** If 9^{−n−1}<|t−s| ≤ 9^{−n} then s,t are in the same or adjacent level-n cells, so |γ(t)−γ(s)| ≤ 2√2 S_n. For
|t−s| ≤ h, h∈(9^{−n−1},9^{−n}] we get, by S_{n'} ≤ 3S_n (n' ≥ n), that |γ(t)−γ(s)| ≤ CS_n ≤ Cε√h max(1,L(h)) ≤ C_Lε ω(h), where
3^{m(n)} ≤ l_n ≤ max(1,L(h)) was used and C_L=C(1+1/L(1)).

**2.4 The drift.** Let I=[1/8,1/4], J=[3/4,7/8]. Put f(1/4−u/8)=8^{-1/2}(γ(u),0), f(3/4+v/8)=8^{-1/2}(0,γ(v)) for u,v∈[0,1]
(R⁴=R²×R²), f(0)=f(1)=0, and f linear on the three remaining intervals. The linear parts have slope ≤ Cε. Splitting an increment at the
break points gives, with S(h):=S_n for h∈(9^{−n−1},9^{−n}],

  |f(t)−f(s)| ≤ C S(h) whenever |t−s| ≤ h, and C S(h) ≤ C_Lε ω(h).                     (2.2)

(On linear parts ε h ≤ ε√h ≤ CS(h).) In rescaled times g(u,v) = 8^{-1/2}(γ(u),−γ(v)).

**2.5 Finite energy.** Let μ be Lebesgue measure on [0,1]² in the variables (u,v). The time variance is (|u−u'|+|v−v'|)/8 and
|g−g'|²=(|γ(u)−γ(u')|²+|γ(v)−γ(v')|²)/8, so E(μ)=lim E_ε'(μ) is, up to the factor 64, the limit of the integrals of the kernels
φ_{ε'+|Δu|+|Δv|}(γ(u)−γ(u'), γ(v)−γ(v')). We bound them uniformly in ε'. By symmetry consider |Δv| ≤ |Δu|, and split by
9^{−n−1}<|Δu| ≤ 9^{−n}, n≥0. For ε' ≤ 9^{−n−1} the variance σ satisfies 9^{-n-1} ≤ σ ≤ 3·9^{−n}, so with β=1/6

  φ_σ ≤ C 81ⁿ exp(−β9ⁿ|γ(u)−γ(u')|²) exp(−β9ⁿ|γ(v)−γ(v')|²).

For ε'>9^{−n−1} use the bound φ_σ ≤ Cε'^{-2}: these n contribute ≤ C Σ_{9^{-n}<9ε'} ε'^{-2}·81^{−n} ≤ C.
Write ℓ_n = ε3^{m(n)} = S_n 3^n.

*Inner bound.* For every v, and also with v replaced by u,

  ∫_{|v'−v| ≤ 9^{−n}} exp(−β9ⁿ|γ(v)−γ(v')|²)dv' ≤ C 9^{−n} ℓ_n^{-2}.                          (2.3)

Indeed v' lies in at most three level-n cells, on each of which the image of dv' has density ≤ 9^{−n}S_n^{-2} by (P1), and
∫_{R²}exp(−β9ⁿ|x|²)dx=C9^{−n}.

*Outer integral.* Let N=n+2 and let p=p(n) be the largest fold ≤ N (p=0 if there is none). Since |u−u'|>9^{−n−1}, u and u' lie in different
level-N cells.

(a) u,u' in the same level-p cell. By (P2) their level-N squares q∋γ(u), q'∋γ(u') have disjoint interiors, so |γ(u)−γ(u')| ≥ D(u):=dist(γ(u),∂q).
Hence the u'-integral is ≤ C9^{−n}ℓ_n^{-2}exp(−β9ⁿD(u)²/2), by (2.3) with β/2. By (P1), D(u) < t for a proportion
≤ 4t/S_N ≤ 36t/S_n of u in each level-N cell, so ∫₀¹exp(−β9ⁿD(u)²/2)du ≤ C3^{−n}/S_n=Cℓ_n^{-1}. Together with (2.3) for v', the
contribution of (a) to scale n is ≤ C81ⁿ·9^{−n}ℓ_n^{-2}·ℓ_n^{-1}·9^{−n}ℓ_n^{-2} = Cℓ_n^{-5}.

(b) u,u' in different level-p cells (p≥1). Then u is within 9^{−n} of an end point of a level-p cell, a set of measure ≤ 4·9^{p−n}. Using (2.3)
twice, the contribution is ≤ C9^{p−n}ℓ_n^{-4}.

Summing, by (2.1) the terms (a) give Σ_nCℓ_n^{-5} ≤ Cε^{-5}Σ3^{−5m(n)}<∞. In (b), n ≥ p−2 and m(n) ≥ m(p)−2, so for a fixed fold p the sum over n is
≤ Cε^{-4}3^{−4m(p)}; the values m(p) are 1,2,3,… for successive folds, so the total is finite. Thus E(μ)<∞, and by Proposition 1(i)
P(B+f has a double pair in I×J)=:P₀>0.

**2.6 Infinitely many double points.** Let T_k=[2^{−k},2^{−k}+2^{−k−2}], r_k=2^{−k−2}, k≥1. Let F(t)=√r_k f((t−2^{−k})/r_k) on T_k and F=0 elsewhere. F is
continuous, as f(0)=f(1)=0. Within T_k, (2.2) and monotonicity of m give for |t−s| ≤ h ≤ r_k: √r_k S(h/r_k) ≤ C ε√h 3^{m(n)} ≤ CS(h), where
9^{−n−1}<h≤9^{−n}, since m(n'), the amplitude exponent at the larger scale h/r_k, is ≤ m(n). For s,t in different intervals, or outside them,
insert end points where F=0 and use the same bound twice. So F has modulus CC_Lεω, and ε is at our disposal. The events "B+F has a double pair in
T_k" depend on the increments of B in disjoint intervals, so they are independent, and by scaling each has probability ≥ P₀. By Borel–Cantelli
infinitely many occur a.s. This proves (A). ∎

## 3. Proof of (B)

Replacing L by CL we may take C=1 for the modulus of f, and replacing L by max(L,1) we may take L ≥ 1 (all hypotheses
are kept: the integral still diverges, since L is monotone; √h·max(L,1) is still nondecreasing). Since L is nonincreasing, the integral
is comparable to a dyadic sum: Σ_i L(2^{−2i})^{-5}=∞.

Assume, for contradiction, that B+f has double points with positive probability. By Proposition 1(ii) there are a rectangle
K ⊂ [0,1]² and a probability μ on K with E:=E(μ)<∞. From now on μ and g are fixed. For z,z'∈K

  |g(z)−g(z')| ≤ 2ω(|z−z'|_∞)  when |z−z'|_∞ is small.                                      (3.1)

Plan: define costs c_r ≥ 0 at each dyadic scale r with Σc_r ≤ CE (3.1–3.2), and show that a weighted average of c_r around each
scale is at least cL^{-5} (3.3–3.7).

### 3.1 Cells, resolutions, costs

Let χ₀∈C_c^∞(R) be even, ≥0, strictly decreasing on [0,1/2], zero outside (−1/2,1/2), ∫χ₀²=1. Let θ₀=χ₀*χ₀, χ(w)=χ₀(w₁)χ₀(w₂),
θ=χ*χ=θ₀⊗θ₀ on R². Then θ₀(0)=1, θ₀ is even, supported in [−1,1], and strictly decreasing on [0,1] (θ₀'(t)=∫₀^{1/2}χ₀'(s)[χ₀(t−s)−χ₀(t+s)]ds<0 for
0<t<1). Moreover 0 ≤ 1−θ(w) ≤ C|w|². For all δ>0,

  ∫_{R²} χ((z−a)/δ)χ((z'−a)/δ) δ^{-2}da = θ((z−z')/δ).                                    (3.2)

Define, for ρ,δ>0 (ρ = spatial resolution, δ = time size), E(ρ,δ)=∬θ((z−z')/δ)φ_{ρ²}(g(z)−g(z'))μ(dz)μ(dz'). By (3.2)

  E(ρ,δ) = (2π)^{-4}∫ e^{−ρ²|ξ|²/2}J_δ(ξ)dξ, J_δ(ξ)=∫|∫χ((z−a)/δ)e^{iξ·g(z)}μ(dz)|² δ^{-2}da ≥ 0.    (3.3)

So E(ρ,δ) is nonincreasing in ρ; it is nondecreasing in δ since θ₀ decreases on [0,∞). Let κ∈(0,1/8] be a dyadic absolute constant, fixed in Lemma 3. For dyadic r

  A_r=E(κr,r²), Λ_r=E(κr,r²)−E(2κr,r²) ≥ 0, X_r=E(2κr,4r²)−E(2κr,r²) ≥ 0, so A_{2r}=A_r−Λ_r+X_r.    (3.4)

Λ_r is the density lost by a time cell when it is viewed more coarsely; X_r counts pairs at time distance of order r² that are within distance of order κr.

**Lemma 2.** A_r ≤ C_κE for all r>0.

*Proof.* Let ν be a positive measure on K, supported in {|z−z₀|_∞≤r², |g(z)−x₀|≤C'r}. Then ν(K)² ≤ C r⁴E(ν). By the scaling z→r²z, x→rx it suffices to take
r=1. Choose H₁∈C_c^∞(R), equal to 1 on the relevant time intervals, and h∈C_c^∞(R⁴), equal to 1 on the relevant ball, *with ∫h=0*. Let
H(u,v,x)=H₁(u)H₁(v)h(x), and let ν̂ be the Fourier transform of the image of ν on the graph of g. By (1.1),
E(ν)=(2π)^{-6}∫|ν̂(ω₁,ω₂,ξ)|²Π_j 2λ/(λ²+ω_j²)dωdξ, λ=|ξ|²/2. By Cauchy–Schwarz
ν(K)²=|∫H dν|² ≤ C E(ν)∫|ĥ(ξ)|²(2λ)^{-2}Π_j∫|Ĥ₁(ω)|²(λ²+ω²)dω dξ. The last integral is finite: ĥ decays rapidly, and near ξ=0 we have |ĥ(ξ)|²≤C|ξ|²,
λ^{-2}=4|ξ|^{-4}, and |ξ|^{-2} is integrable in R⁴.

Let ν_{a,Q}=χ((z−a)/r²)η_Q(g(z))μ, where Q runs over the cubes of a grid of side r in R⁴ and 1_Q≤η_Q≤1_{3Q} are smooth. For each ε>0, since the kernel φ_{ε+τ}
is ≥0 and Σ_Qη_Q(x)η_Q(x') ≤ C, (3.2) gives ∫r^{-4}daΣ_QE_ε(ν_{a,Q}) ≤ C E_ε(μ) ≤ CE; let ε↓0 (monotone convergence). Finally let n_a be the image under g of χ((·−a)/r²)μ.
By the Gaussian decay and 2n_a(Q)n_a(Q')≤n_a(Q)²+n_a(Q')², ∬φ_{κ²r²}dn_adn_a ≤ C_κr^{-4}Σ_Qn_a(Q)² ≤ C_κΣ_QE(ν_{a,Q}). Integrate over a. ∎

**Lemma 3.** There is an absolute dyadic κ such that Σ_{r≤1 dyadic}(Λ_r+X_r) ≤ C E.

*Proof.* Let r_min be dyadic and let S^X, S^Λ be the sums over r_min≤r≤1; they are finite. By (3.4) and Lemma 2
S^Λ = S^X + A_{r_min}−A_2 ≤ S^X+C_κE.

Fix r and write w=(z−z')/r², x=g(z)−g(z'), τ=|u−u'|+|v−v'|. X_r integrates [θ(w/4)−θ(w)]φ_{4κ²r²}(x); the bracket is ≤C min(1,|w|²) and vanishes for |w|_∞≥4.

*Pairs with |w|_∞ ≥ 4κ².* Then τ≥4κ²r², so φ_{4κ²r²}(x) ≤ (τ/(4κ²r²))²φ_τ(x) ≤ C_κφ_τ(x). A given pair is of this kind for at most C_κ scales r. By (1.2)
these pairs contribute ≤C_κE to S^X.

*Pairs with 0<|w|_∞<4κ².* Let D_i(w)=θ(4^iw/4)−θ(4^iw) ≥ 0, i≥1. If 4^i|w|_∞∈[1,4), then D_i(w)+D_{i−1}(w)=θ(4^iw/16)−θ(4^iw)=θ(4^iw/16) ≥ θ₀(1/4)²>0, and
4^{-i}≤|w|_∞<4κ². So |w|² ≤ CΣ_{i≥i₀}4^{−2i}D_i(w), where i₀≥1 is the least integer with 4^{−i₀}≤16κ². With r_i=2^{−i}r these pairs contribute at most
CΣ_{i≥i₀}4^{−2i}Y_i, Y_i=E(2κr,4r_i²)−E(2κr,r_i²).

If r_i ≥ r_min: monotonicity in ρ gives Y_i ≤ E(2κr_i,4r_i²)−E(2κr,r_i²)=X_{r_i}+[E(2κr_i,r_i²)−E(2κr,r_i²)]. With s=κ²r_i²|ξ|²/2 the bracket has the multiplier
e^{−4s}−e^{−4^{i+1}s} ≤ 4^{i+1}se^{−4s} ≤ 4^{i+1}(e^{−s}−e^{−4s})/3. By (3.3), Y_i ≤ X_{r_i}+C4^iΛ_{r_i}.
The remaining i: let i₁ be the least i≥i₀ with r_i<r_min. The Y_i telescope, so Σ_{i≥i₁}4^{−2i}Y_i ≤ 4^{−2i₁}E(2κr,4r_{i₁}²) ≤ (r_min/r)⁴E(κr_min,r_min²)=(r_min/r)⁴A_{r_min} when
i₁>i₀, and when i₁=i₀ (r<2^{i₀}r_min; at most i₀ values of r) the sum is ≤ E(2κr,4r_{i₀}²)≤A_{r_min}. [Here 4r_{i₁}²≤r_min².] Summing over r, these terms give ≤C_κE.

Altogether S^X ≤ C_κE + C₁4^{−2i₀}S^X + C₁4^{−i₀}S^Λ ≤ C_κE+2C₁4^{−i₀}S^X, where C₁ does not depend on κ. As 4^{−i₀}≤16κ², fix κ with 32C₁κ²≤1/2. Then S^X≤C_κE and
S^Λ≤C_κE uniformly in r_min. ∎

From now on κ is this absolute constant and is absorbed in C, c.

### 3.2 States and one step down

Let ζ(w)=j₀^{-1}∫_{|c|_∞≤3/2}χ(4(w−c))dc, j₀=∫χ(4w)dw. Then 0≤ζ≤1, ζ=1 on |w|_∞≤1 and ζ=0 for |w|_∞≥2.
A *state at level r* is a pair (x,a), x∈R⁴, a∈r²Z². Let μ^r_x(dz)=φ_{κ²r²/2}(x−g(z))μ(dz) and

  p_r(x,a)=∫ζ((z−a)/r²)μ^r_x(dz)      (density near x of the part of the path with time near a).

For r dyadic and a state (x',a') at level 2r, let

  V_r(x',a') = ∬_{|z−a'|_∞,|z'−a'|_∞≤60r²} |(z−z')/r²|² μ^{2r}_{x'}(dz)μ^{2r}_{x'}(dz').

For a∈r²Z² let n_a be the image under g of ζ((·−a)/r²)μ, h_a=φ_{κ²r²/4}*n_a, G(y)=e^{−|y|²/16},

  λ_r(x',a)=∫|κr∇h_a(y)|² (κr)^{-4}G((y−x')/κr)dy,  e_r(x',a')=V_r(x',a')+Σ_{a∈r²Z², |a−a'|_∞≤60r²}λ_r(x',a).

**Lemma 4 (total cost).** Let c_r=Λ_{r/2}+Σ_{i=0}^{4}X_{2^ir}. Then ∫_{R⁴}Σ_{a'∈4r²Z²}e_r(x',a')dx' ≤ Cc_r, and Σ_{r≤1/16}c_r ≤ CE.

*Proof.* The second statement is Lemma 3. *V-part.* ∫φ_{2κ²r²}(x'−g)φ_{2κ²r²}(x'−g')dx'=φ_{4κ²r²}(g−g'), so the V-part is ≤ C∬|w|²1{|w|_∞≤120}φ_{4κ²r²}(g−g')dμdμ, w=(z−z')/r².
Now θ(w/4⁵)−θ(w)=Σ_{i=0}^4[θ(w/4^{i+1})−θ(w/4^i)], and it is ≥ c|w|² for |w|_∞≤120. Indeed it is at least
θ₀(w₂/4⁵)(θ₀(w₁/4⁵)−θ₀(w₁)) ≥ c(θ₀(w₁/4⁵)−θ₀(w₁)), which is ≥cw₁² by strict monotonicity, |w₁|/4⁵<1/4 and θ₀''(0)=−∫χ₀'²<0; similarly for w₂.
Since φ_s ≤ 16^iφ_{4^is} pointwise, the V-part is ≤CΣ_i∬[θ(w/4^{i+1})−θ(w/4^i)]φ_{4κ²(2^ir)²}(g−g')dμdμ=CΣ_{i≤4}X_{2^ir}.

*λ-part.* Each a is counted boundedly often and ∫(κr)^{-4}G((y−x')/κr)dx'=C, so this part is ≤CΣ_a∫|κr∇h_a|². Here n_a=j₀^{-1}∫_{|c|_∞≤3/2}n^χ_{a+r²c}dc, where n^χ_b is the
image of χ(4(·−b)/r²)μ. By Cauchy–Schwarz and bounded overlap this is ≤C∫r^{-4}db∫|κr∇φ_{κ²r²/4}*n^χ_b|². By (3.2), (3.3) with δ=r²/4 and s=κ²r²|ξ|²/8 this is C∫8s e^{−2s}J_{r²/4}(ξ)dξ, whereas Λ_{r/2}
has the multiplier e^{−s}−e^{−4s} ≥ c s e^{−2s} (s≥0). ∎

**Lemma 5 (smoothness).** Let |x−x'|≤2κr and s,s'∈[1/4,7/4], or replace either Gaussian by a fixed radial bump ψ∈C_c^∞(B(0,1)), ∫ψ=1, scaled by κr and centred at x'. Then
|φ_{sκ²r²}*h_a(x)−φ_{s'κ²r²}*h_a(x')| ≤ Cλ_r(x',a)^{1/2}.

*Proof.* Scale to κr=1. Interpolate linearly, s(t), x(t): the difference is ∫₀¹[½s'(t)∇φ_{s(t)}*·∇h_a+x'(t)·φ_{s(t)}*∇h_a](x(t))dt. The kernels, as functions of y, are ≤Ce^{−|y−x'|²/8} in absolute value
(as s≤7/4, |x(t)−x'|≤2). Cauchy–Schwarz against the weight G(y−x') gives the bound since ∫e^{−|y|²/4+|y|²/16}dy<∞. For the bump write ψ−φ_{7/4}=div F, F(y)=y|y|^{-4}∫₀^{|y|}(ψ−φ_{7/4})(t)t³dt, which is bounded and is ≤Ce^{−|y|²/4} for large |y| because the
full integral vanishes; integrate by parts and apply Cauchy–Schwarz again. ∎

**Lemma 6 (one step).** Let (x',a') be a state at level 2r with p:=p_{2r}(x',a')>0. There is a=a(x',a')∈r²Z² with |a−a'|_∞≤9r² such that

  Q_a(x'):=∫ζ((z−a)/r²)μ^{2r}_{x'}(dz) ≥ p−2V_r(x',a')/p,                                   (3.5)
  p_r(x,a) ≥ p−2V_r(x',a')/p−Cλ_r(x',a)^{1/2} for all |x−x'|≤κr.                               (3.6)

*Proof.* Let m=ζ((·−a')/4r²)μ^{2r}_{x'}, of mass p and supported in |z−a'|_∞≤8r². Let z̄ be its mean and a a point of r²Z² with |a−z̄|_∞≤r²/2. Then
|a−a'|_∞≤8.5r². ∫|z−z̄|²r^{-4}dm = (2p)^{-1}∬|z−z'|²r^{-4}dmdm ≤ V_r/(2p), so m(|z−z̄|_∞>r²/2) ≤ 2V_r/p. If |z−z̄|_∞≤r²/2 then ζ((z−a)/r²)=1. As m ≤ μ^{2r}_{x'}, (3.5) follows. Since
κ²(2r)²/2=2κ²r²=(1/4+7/4)κ²r², Q_a(x')=φ_{(7/4)κ²r²}*h_a(x'), and p_r(x,a)=φ_{κ²r²/4}*h_a(x). Lemma 5 gives (3.6). ∎

If p=0, put a(x',a')=a'.

### 3.3 Set-up at a scale r₁

Let r₁ be small and dyadic, let L_*=C₀L(r₁²) ≥ 1, and let η∈(0,1/64) be an absolute constant to be fixed at the end. Choose dyadic R and r₀ with

  64L_*r₁ ≤ R < 128L_*r₁,  32ηr₁/L_* < r₀ ≤ 64ηr₁/L_*.

So r₀≤r₁. The condition L(h²)≤C₀L(h) gives L(h) ≤ C(log 1/h)^C, so for small r₁: R≤1/16, r₀² ≥ r₁⁴ and hence

  L(h) ≤ L(r₁⁴) ≤ L_* for h ≥ r₀².                                                       (3.7)

*Top density.* Let A'=Σ_{a∈R²Z²}∫p_R(x,a)²dx. Then A' ≥ cL_*^{-4}. Indeed let M_a be the mass of n_a^R, the image of ζ((·−a)/R²)μ. By (3.1) and (3.7) n_a^R lives in a ball of
radius ≤2ω(4R²)=4RL(4R²)≤4L_*R, so at least half of M_a=∫p_R(x,a)dx comes from a set of measure ≤C(L_*R)⁴, and ∫p_R(x,a)²dx ≥ cM_a²(L_*R)^{-4}. Only CR^{-4} indices a matter and ΣM_a≥1, so
ΣM_a²≥cR⁴.

Let w₀∈R⁴ be a fixed vector with |w₀|=κR/2. For dyadic r∈[r₀,R/2] let N_r={x₀+j(2r/R)w₀: 0≤j≤R/(2r)}, points of spacing κr on the segment from x₀ to x₀+w₀, and N_R={x₀}. Then N_{2r}⊂N_r.
For y∈N_r let π(y)=y if y∈N_{2r}, and otherwise the neighbour of y in N_{2r} on the side of x₀; |y−π(y)|≤κr. (For r=R/2 both points have π=x₀.)

*Random base.* Choose (x₀,a_R)∈R⁴×R²Z² with density p_R(x₀,a_R)²/A' (Lebesgue × counting); write **P** for this probability and D=p_R(x₀,a_R)>0. Define states down the scales by
a_R(x₀)=a_R and a_r(y)=a(π(y),a_{2r}(π(y))), y∈N_r (Lemma 6). Then |a_r(y)−a_{2r}(π(y))|_∞≤9r², so |a_r(y)−a_R|_∞≤9Σ_{r<R}r²≤3R². As π(y)=y for y∈N_{2r}, the times attached to the same point y at two levels
ρ<ρ' are at distance ≤3ρ'².

Let ε_r=ε min(r/r₁,r₁/r)^{1/8}, where ε is a small absolute constant. For x'∈N_{2r} call the *step r at x'* bad if e_r(x',a_{2r}(x'))>ε_r²D², and good otherwise.

**Lemma 7.** For r₀≤r≤R/2 and a fixed j-th point x' of N_{2r}: **P**(step r at x' is bad) ≤ C c_r/(ε_r²A').

*Proof.* x'=x₀+v with v deterministic. By Chebyshev's inequality *with the factor D² of the density cancelling*,
**P**(bad)=(A')^{-1}Σ_{a_R}∫D²1{D²<e_r/ε_r²}dx₀ ≤ (ε_r²A')^{-1}Σ_{a_R}∫e_r(x₀+v,a_{2r}(x₀+v))dx₀. Bound e_r(x,a_{2r}) by the sum of e_r(x,a') over a'∈4r²Z² with |a'−a_R|_∞≤3R². Each a' occurs for at most 49 values of a_R. Apply Lemma 4. ∎

### 3.4 Good steps: density and time are controlled

A *chain* of y∈N_r consists of the steps by which a_r(y) was obtained: step ρ at the level-2ρ ancestor of y, ρ=r,2r,…,R/2.

**Lemma 8.** If ε is small enough and all steps in the chain of y∈N_r are good, then p_r(y,a_r(y)) ≥ D/2, and for the last step Q_a(x') ≥ 0.4D (x'=π(y), a=a_r(y)).

*Proof.* Induct: as long as p≥D/2, a good step loses at most 2ε_r²D²/(D/2)+Cε_rD ≤ Cε_rD, and Σ_rε_r≤Cε. Then use (3.5). ∎

**Lemma 9 (lateral control).** Let ε be small. Let x',x'' be adjacent points of N_{2r} with chains consisting of good steps, with steps r at x' and x'' also good, and
|a_{2r}(x')−a_{2r}(x'')|_∞≤10(2r)². Let a=a(x',a_{2r}(x')), b=a(x'',a_{2r}(x'')) be the two new times. Then |a−b|_∞≤10r².

*Proof.* Put a'=a_{2r}(x'). By Lemma 8 Q_a(x')≥0.4D and Q_b(x'')≥0.4D. As Q_b=φ_{(7/4)κ²r²}*h_b and |x'−x''|=2κr, Lemma 5 (centred at x'') gives Q_b(x')≥0.4D−Cλ_r(x'',b)^{1/2}≥D/4. Suppose
|a−b|_∞>10r². The functions ζ((·−a)/r²), ζ((·−b)/r²) are supported within 2r² of a and b, hence at mutual distance >6r², and within 11r², resp. 40r²+9r²+2r²=51r², of a'. So V_r(x',a')≥2·36·Q_a(x')Q_b(x')≥4D²>ε_r²D², contradicting goodness of step r at x'. ∎

**Lemma 10 (the path is really there).** Let ε be small and y∈N_r with a chain of good steps. Then there is z∈K with |z−a_r(y)|_∞≤2r² and |g(z)−y|≤4κr.

*Proof.* Let x'=π(y), a=a_r(y); scale to κr=1. It suffices to find z in the support of ζ((·−a)/r²) with |g(z)−x'|≤3. If there is none, then for |y'−x'|≤1 all of n_a lies at distance ≥2 from y'. Since Δφ_{1/4}(y)=(16|y|²−16)φ_{1/4}(y)≥48φ_{1/4}(y) for |y|≥2,
Δh_a≥48h_a on B(x',1). With the bump ψ of Lemma 5, ∫ψ(·−x')Δh_a=−∫∇ψ·∇h_a≤Cλ_r(x',a)^{1/2}≤CεD, while ∫ψ(·−x')h_a≥Q_a(x')−Cλ_r(x',a)^{1/2}≥D/4. So 12D≤CεD, impossible for small ε. ∎

Fix ε, absolute, such that Lemmas 8–10 hold. (λ_r(x',a) is one of the terms in e_r(x',a'), since |a−a'|_∞≤9r².)

### 3.5 Walking along the segment

Let S=Σ_{r₀≤r≤R/2} W_r c_r/A', W_r=min(r/r₁,r₁/r)^{3/4}.

**Proposition 11.** If η is a small enough absolute constant, then S>η/L_* for all small r₁.

*Proof.* Suppose S≤η/L_*. Consider the dyadic subintervals of [x₀,x₀+w₀] whose end points are adjacent points of N_r ("intervals of level r"; the whole segment has level R/2, and level r₀ is the finest). Stopping rule: start with the whole
segment; an interval of level 2r (r≥r₀) that has been reached is *stopped* if step r is bad at one of its end points, otherwise it is halved. Intervals of level r₀ are stopped. The stopped intervals tile the segment.

*End points of reached intervals.* If an interval of level r<R/2 is reached, its parent interval, of level 2r, was reached and not stopped, and the π-images of its end points are end points of the parent. By induction, *provided step R/2 at x₀ is good*, both
end points of a reached interval have chains of good steps. Moreover their times satisfy |a_r(y)−a_r(y⁺)|_∞≤10r²: at level R/2 both end points have the same parent x₀, hence the same time. If it holds for a parent [x',x''] that is
halved at y, then a_r(x')=a_r(y), since both have π-image x', and |a_r(y)−a_r(x'')|_∞≤10r² by Lemma 9.

*(i) No bad steps at r≥r₁.* |N_{2r}|≤2R/r. By Lemma 7, with ε_r^{-2}=ε^{-2}max(r/r₁,r₁/r)^{1/4}, the probability that some step r∈[r₁,R/2] is bad is at most
Σ_{r≥r₁}(2R/r)Cε_r^{-2}c_r/A' = C(R/r₁)Σ_{r≥r₁}(r₁/r)^{3/4}c_r/A' ≤ C(R/r₁)S ≤ 128CL_*·η/L_* = Cη.

*(ii) Bad steps at r<r₁.* Let T=Σ(2r)², summed over the stopped intervals of level 2r with a bad step r at an end point, r₀≤r<r₁. A point of N_{2r} is an end point of at most two such intervals, so
**E**T ≤ Σ_{r₀≤r<r₁}8r²(2R/r)Cε_r^{-2}c_r/A' = C R r₁Σ_{r<r₁}(r/r₁)^{3/4}c_r/A' ≤ CRr₁S ≤ CηR²/L_*², using r₁≤R/(64L_*).

*(iii) Finest intervals.* There are at most R/(2r₀) of them, so Σρ² over them is ≤Rr₀ ≤ 64ηRr₁/L_* ≤ ηR²/L_*².

For small η, with positive probability none of the steps in (i) is bad and T≤4**E**T. Fix such an outcome. All stopped intervals have level ≤r₁ (level 2r with r<r₁, or r₀). Let them be J₁,…,J_k from x₀ to x₀+w₀, with levels ρ₁,…,ρ_k. Along J_i the time a_{ρ_i}
changes by ≤10ρ_i²; at the common end point of J_i and J_{i+1} the times at levels ρ_i and ρ_{i+1} differ by ≤3max(ρ_i,ρ_{i+1})². Hence

  |a_{ρ₁}(x₀)−a_{ρ_k}(x₀+w₀)|_∞ ≤ 16Σρ_i² ≤ 16(T+ηR²/L_*²) ≤ CηR²/L_*².

By Lemma 10 there are z₁,z₂∈K with |z₁−a_{ρ₁}(x₀)|_∞≤2ρ₁², |z₂−a_{ρ_k}(x₀+w₀)|_∞≤2ρ_k², |g(z₁)−x₀|≤4κr₁, |g(z₂)−x₀−w₀|≤4κr₁. So |z₁−z₂|_∞ ≤ Δ*:=C₂ηR²/L_*², with C₂≥1 absolute, and
|g(z₁)−g(z₂)| ≥ κR/2−8κr₁ ≥ κR/4 since R≥64r₁. On the other hand Δ*≥r₀² (because r₀≤ηR/L_* and η≤1), so L(Δ*)≤L_* by (3.7), and since ω is nondecreasing near 0, (3.1) gives

  |g(z₁)−g(z₂)| ≤ 2ω(Δ*) = 2√Δ* L(Δ*) ≤ 2√(C₂η) R.

For η small, depending only on the absolute constants κ and C₂, this is <κR/4: a contradiction. ∎

### 3.6 Conclusion

Fix η. For every small dyadic r₁, Proposition 11 and A'≥cL_*^{-4} give

  Σ_{r₀≤r≤R/2} min(r/r₁,r₁/r)^{3/4}c_r ≥ cL_*^{-5} = c'L(r₁²)^{-5},                          (3.8)

with c' depending only on C₀. All r here are ≤1/16. Sum over all small dyadic r₁ and exchange the sums; for fixed r, Σ_{r₁}min(r/r₁,r₁/r)^{3/4}≤C. By Lemma 4

  c'Σ_{r₁ small dyadic} L(r₁²)^{-5} ≤ CΣ_{r≤1/16}c_r ≤ CE(μ) < ∞.

But the left side is infinite by hypothesis. So no probability μ on any K has finite energy, and B+f has no double points almost surely. ∎

## 4. Remarks and limits

1. In (B), regularity L(h²)≤C₀L(h) is used only to compare L at the scales r₀² and r₁², whose ratio is a power of L. It holds for all products of powers of iterated logarithms. No claim is made for irregular L. Part (A) needs only that L is nonincreasing.
2. (B) uses the product structure of g only through (3.1) and through Proposition 1.
3. For a single function f, Section 1 gives the energy criterion. That criterion is an application of known additive-Lévy potential theory. Which individual f of modulus worse than critical create double points is not described more explicitly.
4. (3.8) is quantitative: under the hypotheses of (B) on ω, if E(μ)<∞ then Σ_{i≥i₀}L(4^{-i})^{-5}≤C E(μ), where C depends on C₀ and i₀ on ω.
5. `peano_check.py` is only a floating-point sanity check of the curve in 2.2 and of the exponent count in 2.5; the proof does not depend on it.
6. Literature: Peres–Sousi, arXiv:1010.2987; Khoshnevisan–Xiao, arXiv:0706.4164; Erraoui–Hakiki, arXiv:2306.10922 (one-parameter hitting); Antunović–Peres–Vermesi, arXiv:1003.0228 (Hilbert-curve drifts hitting points);
   Le Gall, *Sur les fonctions polaires pour le mouvement brownien*, Sém. Prob. XXII (1988). Web searches found no published modulus test for double points in R⁴; the searches were not exhaustive.

## Remarks added after the review

An independent AI referee rederived every step of both parts (Lemmas 2–10, Proposition 11, the order of the constants),
read the cited sources, recomputed the one-arm cost with its own code, and found no gap in (A) or in (B)
([report](../driftpoints-review/REPORT.md)). Its remarks, which are part of this document:

- **Scope.** This is a sharp modulus test (critical exponent 1/5, with 1/5 itself harmless). It is not a solution of
  Mörters–Peres Open Problem 1(d) as printed, which asks to characterise individual drifts f; for that only the
  essentially known energy criterion of Section 1 is given.
- **To cite.** X. Peng, hexagonmath.org/2612.03404 (December 2026), proves a two-sided graph-capacity estimate that allows
  arbitrary drifts and mentions double points; it essentially contains the energy criterion of Section 1. The referee
  found no modulus test and no analogue of (A) or (B) there. This note does not use that preprint. No earlier modulus
  test for double points in R⁴ was found (arXiv, web, Hexagon, Zenodo searched; MathSciNet and zbMATH not searched;
  Mountford 1989 and Graversen 1982 not read).
- **Possible strengthening, not yet checked by a second reader.** The referee argues (report, Section 4) that both
  regularity hypotheses in (B) can be dropped, giving an exact dichotomy for every nonincreasing L: monotonicity of ω is
  avoided by passing through a third time point, and scales where L more than doubles between r₁² and r₀² contribute a
  convergent amount to Σ L⁻⁵ and can be skipped.
- The double points in (A) are infinitely many distinct points, not only pairs of times (short argument in the report).
- The exponent 5 is forced: the lower bound holds for every drift of the given modulus and every measure.
- Not checked: the proof of the Khoshnevisan–Xiao theorem; (B) has no numerical test.
