> **ID:** `Wave 20.4` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Barnabei–Castronuovo–Silimbani, arXiv:2609.39952, Q8.17](https://arxiv.org/abs/2609.39952)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Both clauses of Q8.17, via infinitely many simple poles of F(s/(1+s^2)), are Theorem 1 of He, Zenodo 10.5281/zenodo.24700524 (created 1 Dec 2026), by the same resolvent and eigenvalue-crossing method. Retained scope: non-D-finiteness of F(x,y0) for every fixed real y0 > 0 (Section 4). Rescoped and moved down the ranking on 12 Dec 2026.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (rescoped to Section 4: the answer to Q8.17 is in a preprint of 1 December 2026) — [report](../../../review/reports/wave-20-4.md)

---

# (4321,4231)-avoiding involutions: F(x, y₀) is not D-finite for any fixed y₀ > 0

> **Scope (12 December 2026).** The theorem below for $`F(x)`$ and $`F(x,y)`$ answers Question 8.17 and is also Theorem 1 of Z. He, Zenodo [10.5281/zenodo.24700524](https://doi.org/10.5281/zenodo.24700524) (record created 1 December 2026), by the same method. It is kept because Section 4 builds on it. What this entry contributes is Section 4: $`F(x,y_0)`$ is not D-finite for every fixed real $`y_0>0`$.

**Theorem (full proof draft).** The series $`F(x)=\sum_{n\ge0}|\mathrm{In}_n(4321,4231)|x^n`$ is not D-finite. Neither is the bivariate series $`F(x,y)`$ counting descents. This answers both clauses of Barnabei–Castronuovo–Silimbani (2026), [Question 8.17](https://arxiv.org/abs/2609.39952). The distinct combinatorial-proof request for the continued fraction is not claimed.

**Setup and notation.** $`\mathrm{In}_n(4321,4231)`$ is the set of involutions $`\pi=\pi^{-1}`$ of $`\{1,\dots,n\}`$ containing no occurrence of the classical patterns 4321 and 4231; $`F(x,y)=\sum_{n\ge0}\sum_{\pi\in\mathrm{In}_n(4321,4231)}x^n y^{\mathrm{des}(\pi)}\in\mathbb Q[y][[x]]`$, where $`\mathrm{des}`$ is the number of descents, and $`F(x)=F(x,1)`$ (OEIS [A399659](https://oeis.org/A399659): $`1,1,2,4,8,18,38,87,192,440,\dots`$). D-finite means: satisfies a nonzero linear differential equation in $`x`$ with polynomial coefficients (for $`F(x,y)`$: coefficients in $`\mathbb Q[x,y]`$). The source (arXiv:2609.39952v1, §8.2.7, p. 41) asks, verbatim: *"Question 8.17. Is the generating function $`F_T(x,1)`$ of the involutions in $`\mathrm{In}(4321,4231)`$ non-D-finite? More generally, is the generating function $`F_T(x,y)`$ D-finite?"* The theorem answers: yes, $`F(x,1)`$ is non-D-finite; no, $`F(x,y)`$ is not D-finite. The continued fractions used below are the source's Theorem 8.18 (bivariate) and Corollary 8.19 ($`y=1`$), both p. 42–44.

In fact the analytic continuation of the pullback $`F(s/(1+s^2))`$ has infinitely many distinct simple poles on $`0<s<1`$, accumulating at 1. The proof uses the source's exact continued fraction, not a recurrence guess.

## 1. Continued fraction as a Jacobi resolvent

Write $`q=s^2`$, $`A=(1-s^2)^2`$, $`d_0=1-s^2-s`$, $`d_n=A-s^{2n+1}(1+s^2)`$ for $`n\ge1`$, and $`b_n=s^{2n+3}`$ for $`n\ge0`$. Consider the tridiagonal matrix $`J(s)`$ on $`\ell^2(\mathbb N_0)`$ with diagonal $`d_n`$ and symmetric adjacent entries $`b_n`$. The source's Corollary 8.19, after $`x=s/(1+s^2)`$, is

```math
F\bigl(s/(1+s^2)\bigr)=(1-s^4)\,(J(s)^{-1})_{00}
```

as a germ at $`s=0`$. To see this, the upper-left entry of each finite truncation's inverse is the fraction with diagonal entries $`d_0,\dots,d_N`$ and successive squared off-diagonals $`b_0^2,\dots,b_{N-1}^2`$, by Schur complementation. Near zero, $`J(0)=I`$; extending the truncations by $`A I`$ in the tail makes them converge to $`J`$ in operator norm uniformly on compact smaller disks (their tails are geometrically small). Their inverses converge locally near zero. The formal stabilized fraction is exactly the source's one, since $`b_n^2=s^{4n+6}=s^2q^{2n+2}`$, and every denominator has constant term 1.

On the entire disk $`|s|<1`$, $`J(s)`$ is a holomorphic compact perturbation of $`A I`$, with $`A\ne0`$. Indeed, divide by $`A`$ and use the same local operator-norm approximation by finite-rank holomorphic perturbations of the identity. The analytic Fredholm theorem, with invertibility at $`s=0`$, gives a single-valued meromorphic inverse on this disk. The equality of germs therefore identifies this explicit meromorphic continuation of the pullback.

## 2. A positive family with monotonically crossing eigenvalues

Let $`e_n`$ be the standard coordinate vectors and let

```math
K(s)=\frac{s}{1+s}\,e_0e_0^*
+\sum_{n\ge0}\frac{s^{2n+3}}{(1-s^2)^2}
(e_n-e_{n+1})(e_n-e_{n+1})^* .
```

Then $`J(s)=A(I-K(s))`$. For $`n\ge1`$, the edge contributions to the diagonal of $`A K(s)`$ sum to $`b_{n-1}+b_n=s^{2n+1}(1+s^2)`$. At zero the diagonal check is $`A-b_0-d_0=s(1-s)(1-s^2)=A\,s/(1+s)`$. The off-diagonals have the required sign and magnitude. The real family $`K(s)`$ is positive compact for $`0<s<1`$ and has a strictly positive quadratic-form derivative: each summand's weight has positive derivative, and simultaneous vanishing of the first coordinate and all adjacent differences implies the vector is zero. Termwise analytic differentiation is justified by locally uniform norm convergence of the series. In particular these assertions do not require a uniform positive lower bound for the derivative.

For any integer $`m\ge1`$, restrict to the $`m`$-dimensional span of $`e_2,e_4,\dots,e_{2m}`$. There are no cross terms in the compression of $`K(s)`$ to that space, and each diagonal entry tends to $`+\infty`$ as $`s\uparrow1`$. Hence for $`s`$ close enough to 1, $`K(s)`$ has at least $`m`$ eigenvalues greater than 1 by the min–max principle. Near zero it has none. For every fixed $`m`$ there is a point in $`(0,1)`$ where its $`m`$-th eigenvalue equals 1: the ordered eigenvalues of positive compact self-adjoint operators vary continuously in operator norm, including zero padding. Such an eigenvalue is simple, since any kernel vector of $`J(s)`$ is determined by its zeroth coordinate through the tridiagonal recurrence with $`b_n\ne0`$. In particular nonzero kernel vectors have nonzero zeroth coordinate. Thus the crossing points for different indices $`m`$ are different. They have no accumulation in the disk by the analytic Fredholm theorem; in the real interval their sole possible accumulation is 1.

## 3. Every crossing is a visible pole

Fix a crossing $`s_0\in(0,1)`$. The simple isolated eigenvalue near 1 has a holomorphic continuation $`\lambda(s)`$ locally, with rank-one spectral projection $`P(s)`$; this follows by using a small resolvent contour about 1. For a normalized eigenvector $`v`$ at $`s_0`$, $`\lambda'(s_0)=\langle v,K'(s_0)v\rangle>0`$. The complement resolvent of $`I-K(s)`$ is holomorphic near $`s_0`$. The singular part of its 00 entry comes from $`P(s)_{00}/(1-\lambda(s))`$ with $`P(s_0)_{00}=|v_0|^2>0`$. Since neither $`A`$ nor $`1-s^4`$ vanishes there, the pullback has a simple pole. For clarity, this argument precludes cancellation by the numerator, the rest of the spectrum, or missing support at the initial vertex. In fact each pole has negative real residue in the variable $`s`$.

A D-finite germ can have singularities only among the finitely many zeros of a leading polynomial coefficient of a nonzero annihilating differential equation. D-finite functions are closed under rational substitution (or use the chain rule to keep the pullback in a finite-dimensional derivative span), so the infinitely many poles above disprove D-finiteness of $`F(x)`$. If $`F(x,y)`$ were D-finite, its x-derivatives would satisfy a nontrivial relation over $`\mathbb Q[x,y]`$. Divide all operator coefficients by their common power of $`y-1`$; the identity survives because the power series ring has no zero divisors. Specialize at $`y=1`$ coefficientwise, allowed since each x-coefficient is a polynomial in y; the resulting nonzero differential operator would annihilate $`F(x)`$, a contradiction.

## Prior-work and scope

- [Barnabei–Castronuovo–Silimbani, arXiv:2609.39952](https://arxiv.org/abs/2609.39952), Question 8.17 and Corollary 8.19: exact series and continued fraction are prior; the authors report a recurrence search and explicitly leave D-finiteness open.
- Resolvent/continued-fraction and analytic Fredholm machinery is classical. The identification with this compact weighted path Laplacian and the infinite simple-pole argument are the candidate new ingredients.
- Exact and equivalent-target searches (patterns, arXiv ID, OEIS A399659, Jacobi, continued fraction, poles, GitHub, agent collections) found no earlier proof. This remains a proof draft, not peer-reviewed or priority-certified.
- The criterion "a D-finite function has only finitely many singularities" is classical (Flajolet–Gerhold–Salvy, *On the non-holonomic character of logarithms, powers, and the n-th prime function*, Electron. J. Combin. 11(2) (2005) A2, arXiv:math/0501379, Theorem 1). The analytic Fredholm theorem (e.g. Reed–Simon I, Theorem VI.14) and analytic perturbation of an isolated simple eigenvalue (Kato, *Perturbation Theory for Linear Operators*, Ch. VII §1) are used as black boxes. Proving non-D-finiteness of a permutation-class series by exhibiting infinitely many poles of an analytic continuation was done recently, by a different route ($`q`$-difference equations), for $`\mathrm{Av}(4123,4231,4312)`$ by Zinn-Justin, arXiv:2608.09078 (2026).
- Numerical prior evidence: the OEIS A399659 entry records a differential-approximant analysis (A. Guttmann, Oct 2026) suggesting a non-D-finite series with a simple dominant pole at $`x=1/\mu_1`$, $`\mu_1\approx2.3482`$; in the variable $`s`$ this is $`s\approx0.5605`$, the first crossing point of Section 2.
- **What is new here:** the strengthening of Section 4. The proof of both clauses of Question 8.17 is also in the Zenodo record below; it goes via the identification of the source's continued fractions with resolvent entries of a compact perturbation of a multiple of the identity and a monotone eigenvalue-crossing argument. No earlier proof was found (verification campaign search, 2026-12; see the report).

- **Zenodo record** (added in the verification campaign, 11 December 2026). The same theorem is stated in Z. He, *Infinitely many simple poles in a pattern-avoiding involution series*, Zenodo [10.5281/zenodo.24700524](https://doi.org/10.5281/zenodo.24700524) (record created 1 December 2026), Theorem 1: $`F(s/(1+s^2),1)`$ extends meromorphically to $`|s|<1`$ with infinitely many simple poles in $`(0,1)`$, and neither $`F(x,1)`$ nor $`F(x,y)`$ is D-finite. The method is the same: the Corollary 8.19 continued fraction as an entry of the inverse of a tridiagonal operator, negative directions accumulating as $`s\to1`$, and a simple pole at each crossing; the bivariate clause follows there by specialization at $`y=1`$. Not in the record: Section 4 here (non-D-finiteness of $`F(x,y_0)`$ for every fixed real $`y_0>0`$). A second record by the same author, [10.5281/zenodo.24859346](https://doi.org/10.5281/zenodo.24859346) (created 5 December 2026), gives a combinatorial proof of the bivariate continued fraction, the separate request that this entry does not claim.

## Reproducibility

The proof uses no computation (`computation_role: NONE`). The verification campaign checked, in scratch code not bundled here, that the Corollary 8.19 continued fraction reproduces brute-force counts of $`\mathrm{In}_n(4321,4231)`$ for $`n\le9`$, the algebraic identity displayed in Section 4, and that the eigenvalue count of a $`400\times400`$ truncation of $`K(s)`$ above 1 increases through $`s\approx0.560, 0.684, 0.742,\dots`$.

## 4. Strengthening: every positive descent weight is non-D-finite

In fact, for every fixed real $`y>0`$, the Taylor series $`F(x,y)`$ in x is not D-finite over $`\mathbb C(x)`$. This holds for $`y=1`$ by the stronger simple-pole result above. For other positive y, use the published bivariate fraction in Theorem 8.18 directly.

Put $`R=(1+\sqrt y)^{-1}`$, $`u=u_0(x,y)`$, $`\sigma=1-(1-y)xu`$, $`q=y u^2/\sigma^2`$, $`C=(1-y)x`$, $`P=y u(1-u^2)`$, and let

```math
B=\sigma(1-u^2)-y u,\qquad A=(1-u^2)^2.
```

On $`0<x<R`$, the smaller positive root $`u`$ of $`u+1/u=x^{-1}+(1-y)x`$ is in $`(0,1)`$ and tends to 1 as $`x\uparrow R`$. In fact $`x^{-1}+(1-y)x>2`$ and decreases until R. The source's identities give $`\sqrt q=\sqrt y\,x/(1-xu)`$ on this interval, so $`0<\sqrt q<1`$ since $`x(1+\sqrt y)<1`$ and $`u<1`$; also $`\sqrt q\to1`$ at R. The factors $`\sigma`$, $`1-C`$, and $`A`$ have no zeros on the open interval and $`P>0`$ there. Indeed $`1-(1-y)x>0`$, and $`\sigma\ge \min(1,1-C)>0`$.

In the theorem's formula $`\xi=P/(B-y^2u^4q/\Phi)`$, write $`D=B-y^2u^4q/\Phi`$. Direct algebra gives

```math
F(x,y) = \frac{C}{x(1-C)}
+\frac{P}{x(1-C)^2}\,\left(D-\frac{CP}{1-C}\right)^{-1}.
```

The inverse on the right is the 00-entry of the inverse of the Jacobi matrix $`J_y(x)`$ with diagonal $`B-CP/(1-C)`$ at zero, $`A-yu(1+u^2)q^n`$ at n≥1, and off-diagonal $`y u^2 q^{n+1/2}`$ between n and n+1 for n≥0. This agrees near zero by the same finite-truncation argument. The matrix is a locally holomorphic compact perturbation of $`A I`$ in a connected complex neighborhood of $`[0,R)`$: take the algebraic branch $`u(0)=0`$, the indicated analytic choice for $`\sqrt q`$, and shrink around each real point to preserve $`A\ne0`$, $`|q|<1`$ and the displayed nonzero denominators. Invertibility at zero and the analytic Fredholm theorem apply.

The matrix is positive definite near zero. As $`x\uparrow R`$, all fixed-index diagonals with n≥1 tend to $`-2y`$. Compressing to $`e_2,e_4,\dots,e_{2m}`$ as before gives arbitrarily many negative eigenvalues. On any compact subinterval of $`(0,R)`$, the essential spectral value is positive and the negative eigenvalue count changes only at isolated noninvertible parameters; each kernel is one-dimensional since all off-diagonals are nonzero. The count can change by at most one at any crossing, because the other spectrum remains separated from zero locally. There are thus infinitely many distinct noninvertible parameters accumulating at R. At each one, the simple isolated zero eigenvalue continues analytically near the parameter, with finite-order vanishing (invertibility fails only on a discrete set). The zero eigenspace has nonzero first coordinate by the recurrence, so the scalar resolvent and hence F have a pole there. The additional analytic summand and nonzero prefactor cannot erase it. No statement about orders of poles is needed for general y. This proves non-D-finiteness for every positive y. The specialization at $`y=0`$ is rational: the only descent-free permutation of each length is the identity.
