# All directions preserve the Hausdorff dimension of Brownian double times

17 December 2026. Research draft, independently proof-checked.

**Theorem.** Let \(B\) be standard Brownian motion in \(\mathbb R^d\), where \(d=2\) or \(3\). On a single event of probability one, for every time interval \(I\subset[0,\infty)\) of positive length and every unit vector \(e\in\mathbb R^2\),
\[
 \dim_{\rm H}\{e_1s+e_2t:s,t\in I,\ s<t,\ B_s=B_t\}=2-d/2.
\]
In particular the exceptional-direction set in [Evans--Pitman--Tang, Open Problem 4.4](https://www.columbia.edu/~wt2319/Spans.pdf#page=23) is empty almost surely, which also proves their Conjecture 4.3. Their Theorem 1.4 supplies the dimension of the full off-diagonal pair set, and their Theorem 1.1 treats the particular lag direction. Marstrand's theorem gives almost every direction, not the simultaneous assertion.

The same argument proves the following version for multiple times. Put
\[
 M_{d,k}(I)=\{(t_1,\ldots,t_k)\in I^k:t_1<\cdots<t_k,\ B_{t_1}=\cdots=B_{t_k}\}.
\]
For \(d=2\) and every fixed \(k\ge2\), every nonzero linear functional on \(\mathbb R^k\) projects \(M_{2,k}(I)\) to a set of dimension one, simultaneously in \(k,I\) and the functional. This also holds for \(d=1\) and every \(k\ge2\). The dimension-three assertion concerns \(k=2\) only. These are Hausdorff dimensions, not claims of positive projected Lebesgue measure.

## 1. Conditioning on separate Brownian samples

Work on a fixed nondegenerate box \(Q=J_1\times\cdots\times J_k\subset(0,1)^k\), with positive gaps between the consecutive compact time intervals \(J_a=[l_a,r_a]\). For \(z=(t_1,\ldots,t_k)\), let
\[
 X(z)=(B_{t_2}-B_{t_1},\ldots,B_{t_k}-B_{t_1})\in\mathbb R^{d(k-1)} .
\]
For \(m\) sample points \(z^{(j)}\in Q\), define
\[
 D_{j,a}=\operatorname{dist}(t_a^{(j)},\,\{l_a,r_a,t_a^{(1)},\ldots,t_a^{(j-1)}\}),\qquad
 P(w)=\sum_{b=1}^k\prod_{a\ne b}w_a.
\]
At Lebesgue-almost every sample configuration all these distances are positive. Given all the coordinate positions \(B_{t^{(i)}_a}\) at indices \(i<j\), and also the \(2k\) box endpoint positions, the remaining \(k\) positions for the \(j\)-th point have independent Brownian bridge deviations. The scalar variance \(v_a\) on its current sampling gap \((u,v)\) is \((t_a^{(j)}-u)(v-t_a^{(j)})/(v-u)\ge D_{j,a}/2\).
For each spatial coordinate the conditional covariance of \(X(z^{(j)})\) under this enlarged conditioning is
\[
 \operatorname{diag}(v_2,\ldots,v_k)+v_1{\bf1}{\bf1}^{\mathsf T}.
\]
Its determinant is \(P(v)\) by the rank-one determinant formula. Conditioning only on the previous \(X(z^{(i)})\) gives a covariance at least as large in positive-semidefinite order, by Gaussian orthogonal projection, and preserves independence of the \(d\) spatial coordinates. Hence the joint density of the \(m\) values is bounded by
\[
 C_{d,k}^m\prod_{j=1}^m P(D_{j,1},\ldots,D_{j,k})^{-d/2}.                    \tag{1}
\]
The same bound applies to the density convolved with any product of centered Gaussian mollifiers, since convolution by a probability measure cannot increase the supremum of the density.

## 2. Uniform strip integral

Write \(S(e,x,h)=\{z:|e\cdot z-x|<h\}\), with \(|e|=1\). Uniformly in \(a\in Q,e,x\), for every \(\beta<\gamma\) there is \(C_\beta<\infty\) such that
\[
 \int_{Q\cap S(e,x,h)}P(|z_1-a_1|,\ldots,|z_k-a_k|)^{-d/2}\,dz
 \ \le\ C_\beta h^\beta,\qquad 0<h\le1/2,                                    \tag{2}
\]
where \(\gamma=1\) for \(d=1,2\) and \(\gamma=1/2\) for \(d=3,k=2\). The integral over all of \(Q\) also has a uniform finite bound.

For \(d=1\), choose a strip coefficient \(|e_b|\ge1/\sqrt k\). Use \(P(w)\ge\prod_{a\ne b}w_a\), integrate in \(z_b\) over length at most \(2\sqrt k h\), and use the integrability of \(|z_a-a_a|^{-1/2}\) in each other coordinate.

For \(d=2\), partition into coordinate shells
\[
 2^{-q_a-1}<|z_a-a_a|\le 2^{-q_a},\qquad q_a\in\mathbb Z_{\ge0}.
\]
The union of excluded coordinate hyperplanes has Lebesgue measure zero. Write \(R_a=2^{-q_a}\), \(R_{\min}=\min_aR_a\). On a shell box \(P(w)^{-1}\le C_kR_{\min}/\prod_a R_a\), by dropping the smallest-scale coordinate in one term of \(P\). The volume of its intersection with the strip is at most \(C_k(\prod_a R_a)\min(1,h/R_b)\), using the same coordinate \(b\) with \(|e_b|\ge1/\sqrt k\). Thus the integral on the shell box is at most \(C_k\min(R_{\min},h)\). With \(L=\lfloor\log_2(1/h)\rfloor\) and \(O_k((q+1)^{k-1})\) vectors of indices having maximum \(q\), summation gives \(C_k h(1+\log(1/h))^k\). Without the strip the bound is the summable \(C_k 2^{-q}\) per shell box.

For \(d=3,k=2\), \(P(w)=w_1+w_2\), and the integrand is at most \(C|z-a|^{-3/2}\). The radius-\(h\) disk contributes \(O(h^{1/2})\). On a concentric shell of radius \(R\ge h\) the area in any strip is \(O(hR)\), so the dyadic shell sum is \(O(h^{1/2})\). The unstripped integral is finite too.

Now let \(p_\rho\) denote the centered Gaussian heat kernel with covariance \(\rho I\) on \(\mathbb R^{d(k-1)}\), and let \(\mu_\rho(dz)=p_\rho(X(z))\,dz\) on \(Q\). For every integer \(m\ge1\),
\[
 \mathbb E\big[\mu_\rho(Q\cap S(e,x,h))^m\big]\le C_{m,\beta}h^{m\beta}          \tag{3}
\]
uniformly in \(\rho>0,e,x,h\le1/2\). Indeed, Fubini and (1) reduce to integrating the nonnegative product in (1) over \(m\) copies of the strip. Integrate the \(j\)-th point in reverse order \(m,m-1,\ldots,1\). For the last factor being integrated, its reference centers form the Cartesian product of the \(k\) sets of already fixed coordinate samples and endpoints, of size at most \((j+1)^k\). Select the nearest center separately in each coordinate; at this product center each distance is exactly \(D_{j,a}\). The integrand is therefore bounded by the sum of the corresponding kernels over all product centers. Apply (2). This bounds the integral at step \(j\) by \((j+1)^k C_\beta h^\beta\), independent of the remaining points. The same argument using all of \(Q\) supplies uniform total-mass moments and, in particular, integrability of the product in (1).

## 3. The positive local-time measure and simultaneous projection bound

For each \(g\in C(Q)\), \(\mu_\rho(g)\) converges in \(L^2\) as \(\rho\downarrow0\). For its mixed second moments use the density of \((X(z),X(z'))\) after adding the independent Gaussian noises of variances \(\rho,\rho'\). At almost every pair, the nondegenerate Gaussian density at zero converges to that with no noises as both variances decrease to zero; (1) with \(m=2\) is a fixed integrable dominant. This yields the Cauchy criterion. Along a deterministic sequence \(\rho_j\downarrow0\) the integrals converge almost surely on a countable uniformly dense family of continuous tests including the constant one. Bounded total mass and compactness of \(Q\) give a unique finite positive weak limit \(\mu\). The Gaussian mollifiers converge uniformly to zero anywhere \(|X|\) is bounded away from zero; applying the open-set weak convergence inequality to small neighborhoods outside the zero set shows that \(\mu\) is supported on \(Q\cap M_{d,k}([0,1])\).

For each \(z\in Q\), \(X(z)\) has a nondegenerate density: the independent consecutive increments from \(t_a\) to \(t_{a+1}\) have positive variances, and an invertible triangular transformation yields \(X(z)\). Hence
\(\mathbb E\mu(Q)=\int_Q p_{X(z)}(0)\,dz>0\); as above this follows by dominated convergence and the \(L^2\) limit. In particular \(\mathbb P(\mu(Q)>0)>0\).

Portmanteau for the relatively open strips and Fatou transfer (3) to \(\mu\). Fix \(0<\alpha<\beta<\gamma\) and an integer \(m\) with \(m(\beta-\alpha)>k\). At scale \(h=2^{-j}\), take an \(h\)-net of the unit sphere and an \(h\)-net of the bounded interval of offsets relevant to \(Q\); the joint net has \(O_k(h^{-k})\) points. Each width-\(h\) strip meeting \(Q\) is contained on \(Q\) in a width-\(C_Qh\) strip of the net, by the triangle inequality. For sufficiently large \(j\), Markov's inequality and (3) bound the probability any net strip of this enlarged width has mass exceeding \(h^\alpha\) by
\[
 C h^{m(\beta-\alpha)-k}.
\]
This is summable in \(j\). Borel--Cantelli and dyadic comparison yield a random finite \(C_\alpha\) such that, simultaneously in every \(e,x,h\),
\[
 \mu(Q\cap S(e,x,h))\le C_\alpha h^\alpha,\qquad 0<h\le1.                     \tag{4}
\]
Take a countable sequence of exponents \(\alpha\uparrow\gamma\). On the event \(\mu(Q)>0\), all projected measures have the same positive mass and (4) is the lower Hausdorff dimension mass-distribution criterion for every projection simultaneously. This passage does not discard a separate null set for each \(e\).

## 4. Almost-sure localization and exact scope

The good event in a unit time block has probability at least \(\mathbb P(\mu(Q)>0)>0\). Inside any fixed positive-length interval, put countably many disjoint deterministic subintervals and rescale their increments to independent standard Brownian paths on \([0,1]\). The proof supplies a positive-mass block almost surely. A common translation and positive dilation of all \(k\) time coordinates preserves each projected dimension. Intersect over rational-endpoint intervals and the countably many \(k\)'s; every interval of positive length contains one of these rational intervals. This proves the lower bounds uniformly on the claimed ranges. For \(d=1,2\) the upper bound one is automatic; for \(d=3,k=2\) the dimension of the whole off-diagonal double-time set is \(1/2\) by [Evans--Pitman--Tang Theorem 1.4, citing Rosen](https://www.columbia.edu/~wt2319/Spans.pdf#page=4), and projections cannot increase it. Considering ordered pairs suffices for the lower bound in the original question and the upper bound holds for both orders.

The author-hosted published paper (2017; [2015 arXiv preprint](https://arxiv.org/abs/1506.02021)) lists fixed-direction Conjecture 4.3 and simultaneous Open Problem 4.4 separately. Targeted searches for both labels, the exact dimension formula, and projections of Brownian intersection-time sets did not locate a primary source with the simultaneous result; this is a provisional priority check, not a certification. The proof uses the classical local-time idea from that paper, but replaces the two-point energy computation by arbitrary-order, uniform strip moments.