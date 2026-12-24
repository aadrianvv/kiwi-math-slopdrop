# A continuous g-theorem for Wagner–Welzl h-functions: the exact uniform closure

Same-package manuscript, 19 December 2026. [Wagner–Welzl (2001), p. 218](https://link.springer.com/content/pdf/10.1007/s00454-001-0028-9.pdf#page=14) proposed continuous analogues of the generalized lower bound theorem and the \(g\)-theorem. [Wagner (2003), §4.3 Theorem 4.26](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf#page=68) established the former, namely monotonicity of \(h\) on the first half. This manuscript characterizes the entire uniform closure at each prescribed halfspace depth. The stronger question of realization of every permitted profile by a single absolutely continuous law is not asserted.

## 1. Explicit characterization

Fix \(d\ge2\) and depth \(a\in[0,1/2]\). For an absolutely continuous law \(\mu\) on \(\mathbb R^d\), use \(a(\mu)=\min_{u\in S^{d-1}}\mu\{\langle u,X\rangle>0\}\). Write \(h_\mu\) for the \(h\)-function about zero, equivalently the continuous function on \([0,1]\) with the moments
\[
  p_{d+k+1}(\mu)=2\binom{d+k+1}{d+1}\int_0^1 y^k h_\mu(y)\,dy,\qquad k\ge0,
 \tag{1}
\]
where \(p_N\) is the iid origin-absorption probability. This is Wagner’s (4.13), projecting a line-intersection problem as in Wagner–Welzl.

**Theorem.** The uniform closure of \(\{h_\mu:a(\mu)=a\}\) is exactly the following class. Choose a nonincreasing measurable \(\phi:[0,1/2]\to[0,a]\) equal to \(a\) below \(a\), set
\[
 \boxed{\quad h(y)=\frac{d(d+1)}2\int_0^y
          \bigl[t^{d-1}-(t-\phi(t))_+^{d-1}\bigr]\,dt
          \quad(0\le y\le1/2),\qquad h(1-y)=h(y),\quad }
 \tag{2}
\]
and allow any such \(\phi\). For \(0<a<1/2\) the same closure is obtained with everywhere positive \(C^\infty\) densities of depth exactly \(a\). Equivalently, on \((a,1/2)\) the quantity
\[
 y-\left(y^{d-1}-\frac{2h'(y)}{d(d+1)}\right)^{1/(d-1)}
\]
is almost everywhere a nonincreasing function in \([0,a]\), with the first-half initial profile \(h(y)=(d+1)y^d/2\) on \([0,a]\), absolute continuity across the first half, and symmetry. At the endpoints \(a=0,1/2\) the classes reduce to the zero and balanced profiles respectively. When \(d=1\) the one-dimensional sign formula gives the single profile \(\min(y,1-y,a)\).

The old lower and upper \(h\)-profiles come from \(\phi=0\) and \(\phi=a\) respectively on the part above \(a\). In between, (2) is a shape restriction on the whole derivative profile, not just pointwise upper/lower bounds. It also specifies the simultaneous moment closure of the complete sequence of hull probabilities through (1).

## 2. Necessity: compress the empirical g-vector

Take \(0<a<1/2\) and a law \(\mu\) of depth \(a\). An iid finite sequence \(S_n\) is jointly in general position with zero almost surely. Its empirical depth count \(a_n\) satisfies \(a_n/n\to a\) almost surely. One can use the uniform law of large numbers for halfspaces, or see it directly: the angular mass of strips \(|\langle u,X/|X|\rangle|\le\eta\) tends uniformly to zero as \(\eta\downarrow0\) by compactness of the normal sphere and the absence of hyperplane mass. Approximate every normal by a finite \(\eta\)-net, apply ordinary strong laws for the net’s halfspaces and strips, and let \(\eta\) decrease along a countable sequence.

For a fixed \(k\), the proportion of absorbing \((d+1+k)\)-subsets converges to \(p_{d+1+k}(\mu)\) almost surely along \(n=2^r\): its expectation is that probability, and its variance is \(O_{d,k}(1/n)\), since disjoint subsets have independent indicators and the fraction of overlapping pairs is \(O_{d,k}(1/n)\). This holds for all fixed \(k\) on one probability-one event. Use such a sample path and, from now on, this subsequence.

Let \(D_n=n-d-1,\ s_n=\lfloor D_n/2\rfloor\), and use the finite \(h\)-vector of \((S_n,0)\). For large \(n\), \(1\le a_n\le s_n\). The [finite prescribed-depth characterization](wagner-welzl-prescribed-depth-finite-h-vectors-and-sharp-lower-envelope.md) says that the first differences \(g_j\), \(0\le j\le s_n\), form a truncated Hilbert function in \(d\) variables, with first deficit in degree \(a_n\). By [Macaulay (1927), lex-segment realization](https://doi.org/10.1112/plms/s2-26.1.531), choose a homogeneous lex ideal with this Hilbert function in those degrees. One can first extend the truncated Hilbert function by zero, by adding all higher-degree monomials to a realizing homogeneous ideal. Order the variables \(x_1>\cdots>x_d\), so the omitted monomials in each degree are lexicographically the largest.

For \(a_n\le j\le s_n\), let \(\ell_{n,j}\) be the smallest \(x_1\) exponent among omitted monomials of degree \(j\). This is defined throughout that range because an omitted monomial remains omitted after multiplication by \(x_2\). The same multiplication shows \(\ell_{n,j+1}\le\ell_{n,j}\). Also \(\ell_{n,a_n}\le a_n\). For \(j<a_n\) set \(\ell_{n,j}=a_n\). In every degree \(j\), all exponents of \(x_1\) strictly below the threshold belong to the standard monomials, and all strictly above are omitted, with at most one partially occupied slice. Consequently
\[
 g_j=\binom{j+d-1}{d-1}-\binom{j-\ell_{n,j}+d-1}{d-1}+O_d(n^{d-2})
 \tag{3}
\]
uniformly on the first half, with the second binomial zero for \(j<\ell_{n,j}\). The error counts at most all monomials with the one fixed \(x_1\) exponent; this is also valid for \(d=2\), when that slice consists of one monomial.

Extend the step functions \(\ell_{n,\lfloor ny\rfloor}/n\) to \(1/2\) by their last value. By monotone Helly compactness they have a subsequence converging almost everywhere to a nonincreasing \(\phi\) with \(0\le\phi\le a\) and \(\phi=a\) below \(a\). The binomial approximation in (3) and dominated convergence show that \(n^{1-d}g_{\lfloor ny\rfloor}\), set to zero beyond the end of the last first-half grid cell, converges in \(L^1(0,1/2)\) to
\[
 \frac{y^{d-1}-(y-\phi(y))_+^{d-1}}{(d-1)!}.
\]
As \(h_j=\sum_{i\le j}g_i\), the rescaled first-half \(h\)-functions \(n^{-d}h_{\lfloor ny\rfloor}\) converge uniformly to the integral of this expression, denoted \(H(y)\). More formally one may keep them constant after the last first-half index: summation versus step-function integration differs uniformly by \(O_d(1/n)\). The finite symmetry \(h_j=h_{D_n-j}\) extends the convergence to the second half by reflecting \(H\) about \(1/2\); the center displacement \(D_n/(2n)-1/2=O_d(1/n)\) costs \(O_d(1/n)\) since each step changes the scaled vector by at most \(O_d(1/n)\).

By the finite transform and the empirical hull-count limits, fixed-degree binomial approximations give
\[
 p_{d+1+k}(\mu)=\lim_n\frac{\sum_j\binom jk h_j}{\binom n{d+k+1}}
    =\frac{(d+k+1)!}{k!}\int_0^1 y^k H(y)\,dy .
 \tag{4}
\]
In (4) the factor is \(d+k+1\) factorial, as the first-half \(h_j\) is of order \(n^d\), the weight is \(n^k y^k/k!\), and the sum has the Riemann factor \(n\). Comparing (4) with (1) gives \(h_\mu=(d+1)!H/2\) by polynomial density and continuity. This is precisely (2). The possible \(\phi\)'s form a sequentially compact class for almost-everywhere convergence along subsequences (using monotone Helly and representatives). Dominated integration in (2) gives uniform convergence along those subsequences. Thus the class in (2) is closed in the required topology.

## 3. Sufficiency in uniform closure

Given any \(\phi\) in (2), put \(a_n=\lfloor an\rfloor\), replacing it by \(a_n-1\) if \(an\) is an integer; use only sufficiently large \(n\). In \(d\) variables keep all monomials in degrees below \(a_n\). In degree \(a_n\le j\le s_n\), keep exactly those with \(x_1\) exponent strictly less than \(\min(a_n,\lfloor n\phi(j/n)\rfloor)\), and keep none at higher degrees. The kept monomials are closed under divisors: lowering degree raises the cutoff, and taking a divisor cannot increase the \(x_1\) exponent. The first deficit is in degree \(a_n\), where \(x_1^{a_n}\) is omitted. Hence the finite theorem realizes the resulting truncated Hilbert function as the \(g\)-vector of some \(n\)-point \(S_n\) of depth exactly \(a_n\). Its sum and binomial moments converge to (4) with \(H=2h/(d+1)!\), using (3) with zero partial-slice error and convergence of the sampled monotone cutoff at its continuity points.

Smooth the atoms and raise depth to exactly \(a\) by the even positive mixture from §2 of the finite companion. The distinct-label absorption decisions are preserved by sufficiently small supports, the collision probability is \(O(N^2/n)\) for each fixed \(N\), and the even mixing proportion tends to zero. This supplies positive \(C^\infty\) laws \(\mu_n\) of exact depth \(a\), with all the moments in (1) converging to those of the target \(h\). By the already proved necessary representation their \(h\)-functions lie in the compact class (2). Uniqueness from all the moments forces the entire sequence to converge uniformly to \(h\). This proves sufficiency at every interior depth, and the endpoints follow from the known balanced case and the vanishing absorption at depth zero.
