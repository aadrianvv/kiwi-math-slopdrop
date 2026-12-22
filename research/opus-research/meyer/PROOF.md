# Meyer's Problem 2 (AIM 2013): the best projection/section ratio has order √n in every dimension

*AI-generated research draft. It has not been peer reviewed.*

## Question, verdict, scope

**Source.** M. Meyer, Problem 2 in the problem list of the 2013 AIM workshop "Sections of convex bodies", <https://aimath.org/pastworkshops/sectionsconvexproblems.pdf> (p. 2). For an origin-symmetric convex body $K\subset\mathbb R^n$ put
$$R(K)=\min_{u,v\in S^{n-1},\ u\cdot v\ne0}\frac{|P_{v,u^\perp}K|}{|K\cap u^\perp|},\qquad M_n=\sup_{K=-K}R(K),$$
where $P_{v,u^\perp}$ is the projection onto $u^\perp$ parallel to $v$. The question is the behaviour of $M_n$.

*Wording caveat.* On 22 December 2026 the AIM link returned a 404 page, and the archived copy could not be opened from the working environment. The definition above is therefore taken from the earlier note in this repository (`research/major-open-problems-2026-12-16/geometry/meyer-bounded-projection-ratio-polynomial-order.md`), not re-read in the source. That note records an exponential upper bound as the one printed in the list. The exact printed wording should be compared with the theorem.

**Verdict: SOLVED** for the formulation above, up to absolute constants. An independent AI referee rederived every step and found no error ([report](../meyer-review/REPORT.md)). No human expert has reviewed the proof, and the printed wording of the problem has not been compared yet.

> **Theorem.** There are absolute constants $c,C>0$ with $c\sqrt n\le M_n\le C\sqrt n$ for every $n\ge2$.

**Not claimed.** No asymptotic constant, no value of $M_n$ for any fixed $n$, no explicit body (the lower bound is probabilistic), and no reasonable numerical value of $c$. The upper bound depends on the Klartag–Lehec slicing theorem. The lower bound does not.

**What is new compared with the earlier note.** The earlier lower bound $c\sqrt{n/\log n}$, for $n=2^m$, used about $n^2$ facets. The covariance of the body was estimated by a union bound over the facets, and this cost the logarithm. Here there are only $N=\mathcal Cn$ random facets. The covariance is bounded below by an integration by parts with a vector field that is asymptotically tangent to all facets (§3), and the facet areas are controlled by log-concavity of the volume in the strip widths (§4).

**Related literature.** K. Ball, *Shadows of convex bodies*, Trans. AMS 327 (1991), uses random polytopes to show that the isomorphic Shephard problem has order $\sqrt n$. J. Hosle, *The isomorphic section-projection problem for convex bodies*, [arXiv:2607.10881](https://arxiv.org/abs/2607.10881), proves $|K|\le c\sqrt n|L|$ if $|K\cap\theta^\perp|\le|P_{\theta^\perp}L|$ for all $\theta$. These compare two different bodies; sharpness there uses a ball against a polytope. Here the sections and the projections belong to the same body, so one must also bound all central sections of the polytope. Hosle's theorem also gives the upper bound $M_n\le C\sqrt n$ (take $L$ a dilate of $K$). Searches did not find a published determination of $M_n$.

**Notation.** $|\cdot|$ is volume in the appropriate dimension, or the Euclidean norm of a vector. $\kappa_n=|B_2^n|$. $h_{\Pi K}(v)=|P_{v^\perp}K|$ for unit $v$ (orthogonal projection), extended to be 1-homogeneous. $Z$ is a standard Gaussian variable. "Absolute" means independent of $n$.

## 1. Reformulation and the upper bound

The orthogonal projection onto $v^\perp$ maps $u^\perp$ onto $v^\perp$ with $(n-1)$-dimensional Jacobian $|u\cdot v|$, and it maps $P_{v,u^\perp}K$ onto $P_{v^\perp}K$. Hence
$$\frac{|P_{v,u^\perp}K|}{|K\cap u^\perp|}=\frac{h_{\Pi K}(v)}{|u\cdot v|\,|K\cap u^\perp|}.\tag{1}$$
The right side tends to infinity as $u\cdot v\to0$, so the minimum exists. Since $P_{v,u^\perp}K\supseteq K\cap u^\perp$, always $R(K)\ge1$, so $M_n\ge1$. For invertible $A$ we have $R(AK)=R(K)$: for each pair, numerator and denominator lie in one hyperplane, and $A$ multiplies both by the same factor.

**Fact A.** Let $f$ be an even log-concave probability density on $\mathbb R$ with variance $\sigma^2$. Then $\frac{3}{16\sigma}\le f(0)\le\frac{\sqrt{14}}{\sigma}$.
*Proof.* $f$ is maximal at 0. By Chebyshev $\frac34\le\int_{-2\sigma}^{2\sigma}f\le4\sigma f(0)$. For the other bound let $a=f(0)$. Since $f$ is nonincreasing on $[0,\infty)$, $\frac12\ge\frac1af(\frac1a)$, so $f(1/a)\le a/2$, and by log-concavity $f(t)\le a2^{-at}$ for $t\ge1/a$. So $\sigma^2\le2a^{-2}\big(\frac13+\int_0^\infty s^22^{-s}ds\big)=2a^{-2}\big(\frac13+\frac{2}{(\ln2)^3}\big)<14a^{-2}$. ∎

**Upper bound.** By linear invariance assume $|K|=1$ and that $K$ has covariance $L_K^2I$. By Klartag–Lehec ([arXiv:2412.15044](https://arxiv.org/abs/2412.15044)) $L_K\le C$. The marginals of $K$ are even and log-concave, so Fact A gives $|K\cap v^\perp|\ge c_0$ for all unit $v$. Taking $u=v$ in (1), $h_{\Pi K}(v)\ge R(K)c_0$, that is $\Pi K\supseteq c_0R(K)B_2^n$.

Zhang's inequality $|(\Pi K)^\circ|\ge n^{-n}\binom{2n}n$ holds for $|K|=1$. Proof: $g(x)=|K\cap(K+x)|$ has $g(0)=1$, $\int g=1$, $g^{1/n}$ is concave on its support, and its one-sided derivative at 0 in direction $\theta\in S^{n-1}$ is $-\frac1nh_{\Pi K}(\theta)$ (on a chord of length $\ell$ parallel to $\theta$, translation by $t\theta$ removes the length $\min(t,\ell)$). So $g(x)\le(1-h_{\Pi K}(x)/n)_+^n$, and integrating in polar form
$$1\le|(\Pi K)^\circ|\int_0^n n r^{n-1}(1-r/n)^n dr=|(\Pi K)^\circ|\,n^n/\tbinom{2n}n .$$
With Blaschke–Santaló, $(c_0R(K))^n\kappa_n\le|\Pi K|\le\kappa_n^2n^n/\binom{2n}n$. Since $\kappa_n^{1/n}\le Cn^{-1/2}$ and $\binom{2n}n\ge4^n/(2n+1)$, we get $R(K)\le C\sqrt n$. ∎

It remains to prove the lower bound. For $n$ below an absolute constant $n_0$ it follows from $M_n\ge1$, so $n\ge n_0$ from now on.

## 2. The random polytope

Let $g_1,\dots,g_N$ be independent standard Gaussian vectors in $\mathbb R^n$, $N=\mathcal Cn$ with an absolute integer $\mathcal C\ge2$ to be fixed, $w_j=g_j/\sqrt n$, and $W$ the $N\times n$ matrix with rows $w_j$. For $h\in(0,\infty)^N$ set
$$K_h=\{x:|\langle x,w_j\rangle|\le h_j,\ j\le N\},\qquad V(h)=|K_h|,\qquad K=K_{\mathbf 1}.$$

**Constants.** They are chosen in this order, and all are absolute.
- $c_1=\sqrt{\pi/2}/(4e)$ and $\rho=c_1e^{-4}/\sqrt{2\pi e}$. Then $\mathcal C\ge2$ is an integer with $P(|Z|\le1/\rho)^{\mathcal C-2}\le\rho^2$.
- $B=\sqrt{\mathcal C}+2$ and $\eta=1/(e^5B\mathcal C^2)$.
- $\kappa\le1/(16\mathcal C)$ with $\kappa\mathcal C\ln(e/\kappa)\le1/64$.
- $T=\sqrt{2\ln\mathcal C}$ and $\varepsilon=1/(2T\mathcal C)$.

**Lemma 1.** For $n\ge n_0$, with positive probability all of the following hold, and the $w_j$ are pairwise non-parallel.
- (P1) $\|W\|_{op}\le B$ and $|w_j|\le2$ for all $j$.
- (P2) For each $J\subseteq[N]$ with $|J|\le\kappa N$ and $c\in\mathbb R^J$: $\big|\sum_{j\in J}c_jw_j\big|\ge\frac12|c|$.
- (P3) For each $G\subseteq[N]$ with $|G|\ge2n$ and each unit $v$: $\sum_{j\in G}|\langle w_j,v\rangle|\ge\frac\eta2\sqrt n$.
- (P4) $V(\mathbf 1)\le(c_1e^{-2})^n$.

*Proof.* (P1) By the standard bound for Gaussian matrices, $\|(g_j)\|_{op}\le\sqrt N+\sqrt n+\sqrt n$ off probability $e^{-n/2}$. Also $|g_j|\le2\sqrt n$ off probability $e^{-n/2}$ for each $j$; sum over the $\mathcal Cn$ values of $j$.

(P2) For $|J|=k\le\kappa N$ the smallest singular value of $(g_j)_{j\in J}$ is at least $\sqrt n-\sqrt k-\sqrt n/4\ge\sqrt n/2$ off probability $e^{-n/32}$, since $\sqrt{\kappa\mathcal C}\le\frac14$. The number of such $J$ is at most $(e/\kappa)^{\kappa N}\le e^{n/64}$.

(P3) We may take $|G|=2n$. Fix $G$ and unit $v$. For $\lambda>0$, $Ee^{-\lambda|Z|}\le\sqrt{2/\pi}\int_0^\infty e^{-\lambda t}dt\le1/\lambda$. So $P\big(\sum_G|\langle g_j,v\rangle|\le\eta n\big)\le e^{\lambda\eta n}\lambda^{-2n}=(e^2\eta^2/4)^n$ with $\lambda=2/\eta$. Take a $\theta$-net of the sphere with $\theta=\eta/(4B)$, of size at most $(3/\theta)^n=(12B/\eta)^n$. There are at most $(e\mathcal C/2)^{2n}$ sets $G$. The union bound gives failure probability at most $\big[\frac{e^2\eta^2}4\cdot\frac{12B}\eta\cdot\frac{e^2\mathcal C^2}4\big]^n=\big[\tfrac34e^4B\mathcal C^2\eta\big]^n\le e^{-n}$. Under (P1), moving $v$ by $w$ with $|w|\le\theta$ changes the sum by at most $\sqrt{2n}\,\|(g_j)\|_{op}\theta\le\sqrt2\,nB\theta\le\eta n/2$. So the sum is at least $\eta n/2$ for all unit $v$. Divide by $\sqrt n$.

(P4) By Fubini and independence,
$$E\,V(\mathbf 1)=\int_{\mathbb R^n}P\big(|Z|\le\sqrt n/|x|\big)^Ndx=\kappa_nn^{n/2}\int_0^\infty nr^{n-1}P(|Z|\le1/r)^{\mathcal Cn}dr .$$
Here $\kappa_nn^{n/2}\le(2\pi e)^{n/2}$. For $r\le\rho$ bound the probability by 1. For $r>\rho$ use $P(|Z|\le1/r)^{\mathcal Cn}\le P(|Z|\le1/\rho)^{(\mathcal C-2)n}\,r^{-2n}$, valid since $P(|Z|\le s)\le s$. This gives
$$E\,V(\mathbf 1)\le(2\pi e)^{n/2}\big[\rho^n+\rho^{2n}\rho^{-n}\big]=2(c_1e^{-4})^n .$$
By Markov, (P4) fails with probability at most $2e^{-2n}$.

The failure probabilities add up to less than 1 for $n\ge n_0$, and parallel pairs have probability 0. ∎

Fix such $w_1,\dots,w_N$. By (P3) every $K_h$ is bounded. Let $X$ be uniform on $K$. Let $A_j$ be the $(n-1)$-volume of $K\cap\{\langle x,w_j\rangle=1\}$ and
$$p_j=\frac{A_j}{|w_j|\,|K|},$$
which is the value at $1$ of the density $s\mapsto|K\cap\{\langle x,w_j\rangle=s\}|/(|w_j||K|)$ of $\langle X,w_j\rangle$ on $[-1,1]$. Since the $w_j$ are pairwise non-parallel, $\partial K$ is the union of the sets $K\cap\{\langle x,w_j\rangle=\pm1\}$ with overlaps of $(n-1)$-measure zero, and Cauchy's formula gives for every unit $v$
$$h_{\Pi K}(v)=\sum_jA_j\frac{|\langle w_j,v\rangle|}{|w_j|}=|K|\sum_{j=1}^Np_j|\langle w_j,v\rangle| .\tag{2}$$

## 3. All central sections of $K$ are bounded by an absolute constant times $|K|$

**Proposition 2.** There is an absolute $c_2>0$ with $E\langle X,v\rangle^2\ge c_2$ for all unit $v$. Hence $|K\cap u^\perp|\le\sqrt{14/c_2}\,|K|$ for all unit $u$.

The second statement follows from Fact A, because $|K\cap u^\perp|/|K|$ is the density of $\langle X,u\rangle$ at 0.

*Proof.* Write $s_j=\langle x,w_j\rangle$, and on $\operatorname{int}K$ define
$$\beta(s)=(1-s^2)^{-3},\qquad H(x)=I+\sum_j\beta(s_j)\,w_jw_j^T,\qquad Y(x)=H(x)^{-1}v .$$

**Step 1 (a weighted identity).** Let $\Phi(x)=\sum_j(1-s_j^2)^{-1}$, $\delta>0$, $\rho_\delta=e^{-\delta\Phi}$ on $\operatorname{int}K$, and $L=\operatorname{div}Y-\delta\langle\nabla\Phi,Y\rangle$, so that $\operatorname{div}(\rho_\delta Y)=\rho_\delta L$. Let $DY$ be the Jacobian matrix. With $U=(DY)Y-LY$, direct differentiation gives
$$\operatorname{div}(\rho_\delta U)=\rho_\delta\big[\operatorname{tr}((DY)^2)+\delta\langle\nabla^2\Phi\,Y,Y\rangle-L^2\big].\tag{3}$$
Indeed, with summation over repeated indices,
- $\operatorname{div}((DY)Y)=\partial_k(Y_i\partial_iY_k)=\operatorname{tr}((DY)^2)+Y_i\partial_i\operatorname{div}Y$;
- $\operatorname{div}(LY)=L\operatorname{div}Y+Y_i\partial_iL$, where $Y_i\partial_iL=Y_i\partial_i\operatorname{div}Y-\delta\langle\nabla^2\Phi Y,Y\rangle-\delta\langle\nabla\Phi,(DY)Y\rangle$;
- the weight contributes $-\delta\langle\nabla\Phi,U\rangle=-\delta\langle\nabla\Phi,(DY)Y\rangle+\delta L\langle\nabla\Phi,Y\rangle$.

Adding these, the terms $Y_i\partial_i\operatorname{div}Y$ and $\delta\langle\nabla\Phi,(DY)Y\rangle$ cancel, and $-L\operatorname{div}Y+\delta L\langle\nabla\Phi,Y\rangle=-L^2$.

*No boundary terms.* Let $m(x)=\max_j(1-s_j^2)^{-1}$. Since $H\ge I$, $\|H^{-1}\|\le1$. The derivatives of $H^{-1}$ are polynomials in $H^{-1}$ and the derivatives of $H$. So $Y$ and its derivatives of order at most 2 are bounded by a fixed power of $m$ (with constants depending on the polytope), and so are the derivatives of $\Phi$. Also $\rho_\delta\le e^{-\delta m}$, and $m(x)\ge c/\operatorname{dist}(x,\partial K)$ near $\partial K$. Therefore $\rho_\delta U$ and $\rho_\delta\langle x,v\rangle Y$, extended by zero, are $C^1$ fields of compact support, and their divergences integrate to 0.

**Step 2 (consequence).** Integrating $\operatorname{div}(\rho_\delta\langle x,v\rangle Y)=\rho_\delta\langle v,Y\rangle+\rho_\delta\langle x,v\rangle L$, and then using Cauchy–Schwarz and (3),
$$\Big(\int_K\langle v,Y\rangle\rho_\delta\Big)^2\le\int_K\langle x,v\rangle^2\rho_\delta\cdot\int_K\big[\operatorname{tr}((DY)^2)+\delta\langle\nabla^2\Phi\,Y,Y\rangle\big]\rho_\delta .$$

**Step 3 (bound of the bracket).** Note $\langle Y,HY\rangle=\langle v,Y\rangle=\langle v,H^{-1}v\rangle\le1$.

*Hessian term.* With $b(s)=(1-s^2)^{-1}$ we have $b''=2(1-s^2)^{-2}+8s^2(1-s^2)^{-3}\le10\beta$. So $\nabla^2\Phi\le10H$ and the term is at most $10\delta\langle v,Y\rangle$.

*Trace term.* Since $\partial_kY=-H^{-1}(\partial_kH)Y$,
$$DY=-\sum_j\beta'(s_j)\langle w_j,Y\rangle\,(H^{-1}w_j)\,w_j^T .$$
Put $r_j=\frac{\beta'(s_j)}{\beta(s_j)}\langle w_j,Y\rangle$ and $P_{jl}=\sqrt{\beta(s_j)\beta(s_l)}\,\langle w_j,H^{-1}w_l\rangle$. Then
$$\operatorname{tr}((DY)^2)=\sum_{j,l}\beta'(s_j)\beta'(s_l)\langle w_j,Y\rangle\langle w_l,Y\rangle\langle w_j,H^{-1}w_l\rangle^2=\sum_{j,l}r_jr_lP_{jl}^2 .$$
With $A=\operatorname{diag}(\sqrt{\beta(s_j)})W$ we have $H=I+A^TA$ and $P=A(I+A^TA)^{-1}A^T$, so $0\le P\le I$. The matrix $(P_{jl}^2)$ is a principal submatrix of $P\otimes P\le I$, hence is at most $I$. As $\beta'/\beta=6s/(1-s^2)$ and $(1-s^2)^{-2}\le\beta$, we get
$$\operatorname{tr}((DY)^2)\le\sum_jr_j^2\le36\sum_j\beta(s_j)\langle w_j,Y\rangle^2\le36\langle Y,HY\rangle=36\langle v,Y\rangle .$$

Let $\delta\to0$. All integrands are bounded on $\operatorname{int}K$ and $\rho_\delta\to1$ there. So with $q=E\langle v,H(X)^{-1}v\rangle\in(0,1]$ we obtain $q^2\le E\langle X,v\rangle^2\cdot36q$, that is
$$E\langle X,v\rangle^2\ge q/36 .\tag{4}$$
(So far only boundedness of $K$ was used.)

**Step 4 (lower bound of $q$).** Let $\tau=\min\{\kappa/4,\,1/(16B^2)\}$ and $J=J(X)=\{j:|\langle X,w_j\rangle|>1-\tau\}$. The density of $|\langle X,w_j\rangle|$ on $[0,1]$ is nonincreasing, since it comes from an even log-concave function. So $P(j\in J)\le\tau$ for each $j$. Hence $E|J|\le\tau N$ and $P(|J|>\kappa N)\le\tau/\kappa\le\frac14$.

For $j\notin J$, $1-s_j^2\ge1-|s_j|\ge\tau$, so $\beta(s_j)\le\tau^{-3}$. By (P1)
$$H\le aI+S,\qquad a=1+\tau^{-3}B^2,\qquad S=\sum_{j\in J}\beta(s_j)w_jw_j^T .$$
Let $Q$ be the orthogonal projection onto $\operatorname{span}\{w_j:j\in J\}$. As $S$ vanishes on the orthogonal complement of this span and maps the span into itself, $\langle v,H^{-1}v\rangle\ge\langle v,(aI+S)^{-1}v\rangle\ge a^{-1}|(I-Q)v|^2$.

If $|J|\le\kappa N$, let $W_J$ be the matrix with rows $w_j$, $j\in J$. By (P2) $W_JW_J^T\ge\frac14I$, and $Q=W_J^T(W_JW_J^T)^{-1}W_J$, so $|Qv|^2\le4\sum_{j\in J}\langle w_j,v\rangle^2$. (If $J=\emptyset$ both sides are 0.) Therefore
$$a\,q\ge E\big[\mathbf 1_{|J|\le\kappa N}(1-|Qv|^2)\big]\ge\tfrac34-4\sum_jP(j\in J)\langle w_j,v\rangle^2\ge\tfrac34-4\tau B^2\ge\tfrac12 .$$
By (4), $E\langle X,v\rangle^2\ge c_2:=1/(72a)$, which is absolute. ∎

## 4. More than $2n$ facets have non-negligible area

**Proposition 3.** The set $G=\{j:p_j\ge\varepsilon\}$ has more than $2n$ elements.

*Proof.* Suppose $|G|\le2n$. Since $N\ge2n$ we can choose $G'\supseteq G$ with $|G'|=2n$. Put $D=[N]\setminus G'$, so $p_j<\varepsilon$ on $D$, and let $h(t)=\mathbf 1+t\mathbf 1_D$, $\psi(t)=\ln V(h(t))$ for $t\ge0$. Because $(1-\lambda)K_h+\lambda K_{h'}\subseteq K_{(1-\lambda)h+\lambda h'}$, Brunn–Minkowski shows that $\psi$ is concave on $[0,\infty)$.

*(a) Slope at 0.* We claim $\psi'(0^+)\le2\sum_{j\in D}p_j$. The set $K_{h(t)}\setminus K$ is contained in the union over $j\in D$ of $\{x\in K_{h(t)}:1<|\langle x,w_j\rangle|\le1+t\}$. By symmetry this gives
$$V(h(t))-V(\mathbf 1)\le\sum_{j\in D}\frac{2}{|w_j|}\int_1^{1+t}|K_{h(t)}\cap\{\langle x,w_j\rangle=s\}|\,ds .$$
As $t\to0$ the sets $K_{h(t)}$ decrease to the compact set $K$. So the sections in the integral, translated to one hyperplane, lie eventually in any given neighbourhood of $K\cap\{\langle x,w_j\rangle=1\}$. Hence the $\limsup$ of the supremum over $s\in[1,1+t]$ of their volumes is at most $A_j$. Dividing by $t|K|$ proves the claim.

*(b) Lower bound at $T$.* Let $\Gamma$ be a centered Gaussian vector with covariance $\frac14I$. Its density is at most $(2/\pi)^{n/2}$, so $V(h)\ge(\pi/2)^{n/2}P(\Gamma\in K_h)$. By (P1) $\langle\Gamma,w_j\rangle$ has standard deviation at most 1, and by Šidák's inequality
$$P(\Gamma\in K_{h(T)})\ge P(|Z|\le1)^{2n}\,P(|Z|\le1+T)^{(\mathcal C-2)n} .$$
Here $P(|Z|\le1)\ge\frac12$ and $P(|Z|>1+T)\le e^{-T^2/2}=1/\mathcal C$. As $(1-1/\mathcal C)^{\mathcal C-1}\ge e^{-1}$, we get $V(h(T))\ge(\pi/2)^{n/2}4^{-n}e^{-n}=c_1^n$.

*(c) Contradiction.* By concavity, (a) and (P4),
$$n\ln c_1\le\psi(T)\le\psi(0)+T\psi'(0^+)\le n\ln c_1-2n+2T\varepsilon\mathcal Cn=n\ln c_1-n ,$$
which is false. ∎

## 5. Conclusion

Let $u,v$ be unit vectors with $u\cdot v\ne0$. By (2), Proposition 3 and (P3),
$$h_{\Pi K}(v)\ge\varepsilon|K|\sum_{j\in G}|\langle w_j,v\rangle|\ge\tfrac{\varepsilon\eta}2\sqrt n\,|K| .$$
By Proposition 2, $|u\cdot v||K\cap u^\perp|\le\sqrt{14/c_2}\,|K|$. So by (1)
$$\frac{|P_{v,u^\perp}K|}{|K\cap u^\perp|}\ge\frac{\varepsilon\eta}2\sqrt{\frac{c_2}{14}}\;\sqrt n ,$$
with absolute $\varepsilon,\eta,c_2$. Hence $M_n\ge c\sqrt n$ for $n\ge n_0$, and for $2\le n<n_0$ this holds after decreasing $c$, because $M_n\ge1$. With §1 this proves the theorem. ∎

## 6. External inputs

- Klartag–Lehec: $L_K\le C$. Used only for the upper bound.
- Blaschke–Santaló, Brunn–Minkowski, Cauchy's projection formula.
- Šidák's inequality: the Gaussian measure of an intersection of symmetric strips is at least the product of their measures.
- Gaussian matrices: for $k\le m$ the extreme singular values of an $m\times k$ standard Gaussian matrix lie outside $[\sqrt m-\sqrt k-t,\ \sqrt m+\sqrt k+t]$ with probability at most $e^{-t^2/2}$ on each side. For a single vector, $P(|g_j|\ge\sqrt n+t)\le e^{-t^2/2}$.

## 7. Points a referee should attack first

1. Step 1 of §3: the vanishing of the boundary terms, and identity (3).
2. Step 3 of §3: the trace bound through the Schur square of a contraction.
3. The order of constants. $c_1$ and $\rho$ must not depend on $\mathcal C$. They do not: in 4(b) the $\mathcal C$-dependence is absorbed by the choice of $T$.

## 8. Numerical sanity checks

`check.py` is not part of the proof. Run it with a Python that has numpy, scipy and sympy: `python check.py` (several minutes, one core). It checks (3) in exact rational arithmetic at three points of a planar example. In floating point it tests (4) on random planar polygons, including nearly degenerate ones, formula (2) with oblique projections in $\mathbb R^3$, and the slope and concavity statements of §4 in $\mathbb R^3$. It also samples one polytope with $n=16$, $N=48$.

Output obtained (the floating-point digits may vary):

```
A identity exact at 3 rational points: True
B min of  variance/(q/36)  (must be >=1): 26.00
C max relative error of (2): 6.0e-16
D slope error 2.1e-05 ; max second difference (<=0): -0.297
E covariance eigenvalues min 0.077 max 0.966; est. p_j min 0.000 median 0.183
```

In E some $p_j$ are essentially 0. This is consistent with Proposition 3, which only claims that more than $2n$ of the $p_j$ are at least $\varepsilon$, and it shows why a bound for every facet is not used. The parameters of E are far from the astronomically large $\mathcal C$ of the proof, so E illustrates the statements and does not test them.
