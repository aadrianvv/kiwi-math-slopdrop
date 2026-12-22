# A boundary estimate for exponential Riesz spectra and a two-window Fourier obstruction

These are necessary estimates, not converses. Section 2 applies to unrestricted real-frequency exponential Riesz bases, with no model-set or periodicity assumption. Section 3 uses a model set but no directional nonresonance or smoothness of either window. Write $e(a)=\exp(2\pi i a)$ and $\widehat h(\xi)=\int h(x)e(-\xi\cdot x)\,dx$.

## 1. Physical and spectral cutoffs have the same normalized trace

Suppose $\Omega\subset\mathbb R^d$ is bounded measurable of positive volume and $(e_\lambda)_{\lambda\in\Lambda}$, $e_\lambda(x)=e(\lambda\cdot x)$, is a Riesz basis of $L^2(\Omega)$ with synthesis isomorphism $T$. Put $C_R=[-R,R]^d$; let $D_R$ be the coordinate projection on $\ell^2(\Lambda)$ to labels in $C_R$. Let $J$ be zero extension from $\Omega$ followed by Fourier transformation, an isometry. Set
\[
 Q_R=T D_R T^{-1},\qquad A_R=J^*\mathbf1_{C_R}J .
\]
Then
\[
 \|Q_R-A_R\|_1=o(|C_R|), \tag{1}
\]
with trace norm. The same estimates are uniform over translating the cube, although centred cubes suffice here.

Indeed $\Lambda$ is uniformly separated by the lower Riesz bound tested on two frequencies and continuity of modulation on a bounded set. Write $N_R=\#(\Lambda\cap C_R)=O(|C_R|)$. One has $0\le A_R\le I$ and $\operatorname{tr}A_R=|\Omega||C_R|$ by the Hilbert–Schmidt norm of $\mathbf1_{C_R}J$. Further,
\[
 \sum_{\lambda\in\Lambda\cap C_R}\langle(I-A_R)e_\lambda,e_\lambda\rangle
 +\sum_{\lambda\in\Lambda\setminus C_R}\langle A_Re_\lambda,e_\lambda\rangle
 =\int |\widehat{\mathbf1_\Omega}(z)|^2
 \sum_{\lambda\in\Lambda}|\mathbf1_{C_R}(\lambda+z)-\mathbf1_{C_R}(\lambda)|\,dz
 =o(|C_R|).
\]
For fixed $z$ the inner count is $O_z((1+R)^{d-1})$ by separation and the bounded-width boundary strip. Uniformly in $z$ it is $O((1+R)^d)$, using the two cubes. Apply dominated convergence after normalization, by Plancherel.

In $Q_R-A_R=(I-A_R)Q_R-A_R(I-Q_R)$ the first term has rank $\le N_R$ and Hilbert–Schmidt norm $o(|C_R|^{1/2})$ by the first sum, since $(I-A_R)^2\le I-A_R$ and $T^{-1}$ is bounded. It therefore has trace norm $o(|C_R|)$. The second factors as
$A_R^{1/2}\,[A_R^{1/2}T(I-D_R)]T^{-1}$:
the first two factors have Hilbert–Schmidt norms $O(|C_R|^{1/2})$ and $o(|C_R|^{1/2})$ by the trace identity and the second sum. This proves (1).

For disjoint measurable $B,D\subseteq\Omega$ one also has
\[
 \|\mathbf1_B A_R\mathbf1_D\|_1=o(|C_R|). \tag{2}
\]
First its squared Hilbert–Schmidt norm divided by $|C_R|$ tends to zero, since it is
$\iint_{B\times D}|\check{\mathbf1}_{C_R}(x-y)|^2/|C_R|\,dx\,dy$.
The kernel in the difference variable is an approximate identity by dilation and Plancherel, and the overlap $|B\cap(D+z)|$ is continuous and zero at zero. By (1) and bounded operator norms, $\|Q_R-A_R\|_2^2\le\|Q_R-A_R\|\|Q_R-A_R\|_1=o(|C_R|)$. Thus $\mathbf1_B Q_R\mathbf1_D$ has the same small Hilbert–Schmidt bound and rank $\le N_R$, hence trace norm $o(|C_R|)$. Apply (1) once more to deduce (2).

## 2. Universal simultaneous Fourier–Bohr estimate

Let $f(\lambda)=\sum_{b\in F} c_b e(b\cdot\lambda)$ with $F\subset\mathbb R^d\setminus\{0\}$ finite, and write $\kappa=\|T\|\|T^{-1}\|$. Then
\[
 \limsup_{R\to\infty}\frac1{|C_R|}
 \left|\sum_{\lambda\in\Lambda\cap C_R} f(\lambda)\right|
 \ \le\ \kappa\,\sup_{\lambda\in\Lambda}|f(\lambda)|\,
 \left|\bigcup_{b\in F}\big(\Omega\setminus(\Omega-b)\big)\right|. \tag{3}
\]
In particular the right side for a single nonzero phase of coefficient 1 is $\kappa|\Omega\setminus(\Omega-b)|$. The simultaneous estimate uses the supremum of the sum, not the sum of its absolute coefficients.

Set $M=T\operatorname{diag}(f)T^{-1}$. The sum in (3) is $\operatorname{tr}(MQ_R)$ and can be replaced up to $o(|C_R|)$ by $\operatorname{tr}(MA_R)$. Let $B$ be the boundary union in (3) and $D=\Omega\setminus B$. On $D$ one has $(Mg)(x)=\sum_{b\in F}c_b g(x+b)$, first for finite exponential sums, then by density and the boundedness of the restricted translations. Thus
\[
 \operatorname{tr}(\mathbf1_D M A_R)
 =\int_{C_R}\langle\mathbf1_D M e_\xi,e_\xi\rangle\,d\xi
 = |D|\sum_{b\in F} c_b\int_{C_R}e(b\cdot\xi)\,d\xi=o(|C_R|).
\]
Here $A_R$ is the trace-class integral of the rank-one operators $e_\xi\otimes e_\xi^*$, and the inner product is linear in the first variable. By cyclicity and (2), $\operatorname{tr}(\mathbf1_B M A_R)=\operatorname{tr}(M\mathbf1_B A_R\mathbf1_B)+o(|C_R|)$. Positivity of the compressed cutoff gives an absolute bound $\|M\|\operatorname{tr}(\mathbf1_B A_R\mathbf1_B)=\|M\||B||C_R|$ for that main term. This proves (3).

## 3. Model-set consequence with a Jordan internal window

Let $L\subset\mathbb R^d\times\mathbb R^m$ be a full lattice with both projections injective and dense, $S\subset\mathbb R^d$ and $W\subset\mathbb R^m$ bounded measurable sets of positive volume; assume only that $W$ has null boundary. Suppose
\[
 \Lambda_W=\{a:(a,b)\in L,\ b\in W\}
\]
is an exponential Riesz spectrum of $S$. Then, along $(a,b)\in L$ with $|a|\to\infty$,
\[
 |\widehat{\mathbf1_S}(a)|=o\big(|W\setminus(W-b)|\big). \tag{4}
\]
If $S$ also has null boundary, the same conclusion holds with $S,W$ and the two coordinate spaces exchanged and $L$ replaced by its exchanged dual, by [Grepstad–Lev, Corollary 3.2](https://arxiv.org/pdf/1602.00495#page=6) applied at a nonsingular translate of $S$. Translating a window changes neither the Fourier modulus nor its boundary loss. Neither (4) nor its dual needs a facet direction hypothesis.

Call $u$ regular if $(\partial W-u)\cap p_2L=\varnothing$. For every regular $u$, $\Lambda_{W-u}$ is a Riesz spectrum of $S$ with common bounds. Indeed translate the original spectrum by lattice projections and approximate $u$ by such parameters. On bounded frequency ranges the labels agree eventually, so the finite synthesis inequalities pass. For the lower frame bound, fix a ball $B$ containing $\overline S$ in its interior. All these spectra are separated with a common constant (differences of labels lie in a fixed internal strip), so their analysis operators on $L^2(B)$ have a common upper bound by the smooth majorant argument in §2 of [the higher-rank note](../../s0266-simple-quasicrystal-riesz-iff/riesz-higher-bd.md). Approximate the zero extension of any $f\in L^2(S)$ in $L^2(B)$ by $g\in C_c^\infty(B)$. For $g$ the sampled Fourier norms converge by local stabilization and uniformly summable tails from rapid decay and separation. The common upper bound controls the norm error for $f-g$ uniformly, so the sampled norms converge also for $f$ and the lower bound passes. This does not require any interior points of $S$. In particular, for regular $u\in W$, let $h_u\in L^2(S)$ be the member of the dual basis at frequency zero. Thus
\[
 \widehat{h_u}(0)=1,\qquad
 \widehat{h_u}(a)=0\quad\text{if }(a,b)\in L\setminus\{0\},\quad u+b\in W .
 \tag{5}
\]
Set $h_u=0$ at exceptional $u$.

These functions form a relatively compact family in $L^2(S)$. In fact use the ambient synthesis $T_0$ on the separated strip $p_2\lambda\in W-W$, bounded by the smooth majorant argument in §2 of the higher-rank note. Along any sequence of regular $u\in W$ the corresponding coordinate masks $P_u$ have a pointwise converging subsequence, hence converge strongly on the label space. The frame operators $F_u=T_0 P_uT_0^*$ converge strongly with a common positive lower bound. Their inverses converge strongly by the inverse difference identity, since the limit also has this lower bound. Now $h_u=F_u^{-1}e_0$ with $e_0=\mathbf1_S$ in the domain space. The same argument gives continuity along regular points when the parameter approaches a regular point. In the integration argument below, one needs a function continuous at regular parameters even along exceptional sequences: use the following extension for this purpose. For **every** parameter in $W$ take the mask just defined by literal membership and use $g(F_u)e_0$ for a continuous bounded scalar $g$ agreeing with $1/x$ on the common spectral interval of the regular frame operators. Functional calculus on $[0,\|T_0\|^2]$ is strongly continuous on these bounded self-adjoint operators by polynomial approximation. This extension equals $h_u$ a.e. and is continuous at each regular interior point, since every individual label stabilizes there. Its scalar integrals against fixed $L^2$ functions, extended by zero off $W$, are bounded and Riemann measurable.

We claim the averaging identity
\[
 \int_W h_u\,du=\operatorname{covol}(L)\,\mathbf1_S
 \quad\text{in }L^2(S). \tag{6}
\]
Fix a regular parameter $u_0$ and use the basis $\Lambda_{W-u_0}$ in (1). If $(\lambda,b_\lambda)\in L$, $u_0+b_\lambda\in W$, translating by $-\lambda$ gives exactly the spectrum $\Lambda_{W-(u_0+b_\lambda)}$, and $u_0+b_\lambda$ is regular. Hence the dual vector at $\lambda$ is $e_\lambda h_{u_0+b_\lambda}$. For any bounded multiplier $\phi$ on $S$, taking the trace after multiplication by $\phi$ in (1) gives
\[
 \lim_{R\to\infty}\frac1{|C_R|}
 \sum_{\lambda\in\Lambda_{W-u_0}\cap C_R}
 \int_S\phi(x)\overline{h_{u_0+b_\lambda}(x)}\,dx
 =\int_S\phi(x)\,dx,
\]
since $\operatorname{tr}(\phi A_R)=|C_R|\int_S\phi$.

For any bounded Riemann measurable scalar weight $g$ supported on $W$, the corresponding normalized sum of $g(u_0+b_\lambda)$ tends to $\int_Wg/\operatorname{covol}(L)$. Indeed periodize $\psi(x)g(u_0+y)$ by $L$ with $\psi$ a continuous compactly supported unit-mass function on $\mathbb R^d$, and average the periodization along the first factor over $C_R$. This gives the torus Haar integral by the character calculation and continuous upper and lower approximation, since the first-factor action has no nontrivial annihilating character by density of $p_2L$. The boundary discrepancy from smoothing the cube cutoff is $O((1+R)^{d-1})$ by separation. Apply this formula to the continuous-at-regular-points version of the scalar integrand above; no summand samples the exceptional values. We obtain (6).

Finally the Riemann–Lebesgue lemma is uniform on relatively compact subsets of $L^1(S)$ by a finite net. Since $S$ has finite volume, this applies to the $h_u$. By (5)–(6),
\[
 \operatorname{covol}(L)\,|\widehat{\mathbf1_S}(a)|
 \le |W\setminus(W-b)|\sup_{u\in W\ {\rm regular}}|\widehat{h_u}(a)|,
\]
proving (4). In particular for polyhedral $W$ this forces $|\widehat{\mathbf1_S}(a)|=o(|b|)$ along nonzero lattice pairs with $b\to0$, since then $|a|\to\infty$. This provides a direct alternative obstruction for the Liouville example, independently of higher-rank bounded displacement. The estimates alone do not assert bounded displacement or existence of a basis.

## Prior framework

The exchange argument uses model-set duality from [Grepstad–Lev](https://arxiv.org/abs/1602.00495), whose arithmetic bounded-remainder theorem concerns simple spectra. The trace comparison here uses a Fourier concentration cutoff of the kind used in density arguments, but keeps the normalized trace-norm difference and permits arbitrary exponential Riesz spectra in the finite-phase estimate. Priority of those specific estimates remains provisional.
