# Analyticity of biased-tree speed below minimum branching, and the leaves threshold

Research proof, 19 December 2026. We use \(\lambda\) for the relative weight of the parent (so increasing \(\lambda\) biases more toward the root).

**Results.** Let the progeny law have finite mean \(m>1\).
1. For a leafless law of minimum progeny \(d_*\ge1\), the speed is real analytic throughout \(0<\lambda<d_*\) and admits its natural analytic extension at zero, even for an unbounded progeny law. For \(d_*<m\) this restores only a range, not all of [Lyons–Pemantle–Peres Question 2.2 (1997), p. 7](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=7), equivalently [Lyons–Peres Question 17.34](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=609).
2. In the presence of leaves, with extinction probability \(q\in(0,1)\) and trap endpoint \(\lambda_c=F'(q)\in(0,1)\), the ballistic speed is analytic for \(\lambda_c<\lambda<1\). Its ballistic branch extends analytically through \(\lambda_c\) with an explicit positive first derivative. The actual speed is identically zero below \(\lambda_c\), so has a corner there, not a two-sided analytic extension.
3. With the leafless law, the harmonic-measure dimension is real analytic on the same \([0,d_*)\) range and
\[
d'(0)=-\bigl(1-\mathbb E[\nu^{-1}]\bigr)\operatorname{Cov}(\log\nu,\nu^{-1})>0
\tag{1}
\]
unless the law is deterministic. This proves an initial strict monotonicity interval only for [Lyons–Peres Question 17.29](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=599) / [Lin Question 1](https://arxiv.org/pdf/1707.01811#page=3), not its full range.

The online Lyons–Peres book attributes a full affirmative answer to Bowditch–Tokushige (2020). That paper was expressly [retracted, ECP 26 (2021), article 58](https://doi.org/10.1214/21-ECP437): uniform convergence along the real axis did not establish analyticity. [Bowditch–Tokushige's valid differentiability result](https://alea.math.cnrs.fr/articles/v17/17-24.pdf) in their CLT regime is distinct. We use [Aïdékon (2013), Theorem 1.1 and recurrence (4.17)](https://arxiv.org/pdf/1111.4313), which are prior; his near-trap one-sided linear lower bound is recorded in [Ben Arous–Fribergh, §3.2.3 p. 27](https://arxiv.org/pdf/1406.5076#page=27) in the reciprocal bias \(\beta=1/\lambda\). The claims here are a genuinely complex extension, exact trap slope and right analytic germ. Lin's strict inequality above visibility and his limits at \(0,m\), and the [Rousselin](https://arxiv.org/abs/1708.06965)–[Lin](https://arxiv.org/pdf/1707.01811#page=11) dimension formula, are prior. A targeted search did not identify a repair of full ballistic analyticity, the exact trap derivative, or (1).

## 1. A common complex neighborhood for every locally finite minimum-branching tree

Let \(B(T,\lambda)\) be the probability to avoid the parent when starting at the root of a fixed tree \(T\). With child subtrees \(T_i\) it satisfies \(B=S/(\lambda+S)\), \(S=\sum_i B(T_i,\lambda)\). This follows by conditioning on the first step and each return to the root, and also holds for finite truncations with boundary escape value 1 (success on reaching their lowest level). The truncated real escape probabilities decrease to \(B\): a path avoiding its parent cannot stay in a fixed finite set forever. Suppose all vertices have at least \(d_*\) children, and fix \(a\in[0,d_*)\). At \(a\), every truncated escape probability lies in \([b,1]\), \(b=1-a/d_*>0\), by backward induction.

Write the recursion in logarithms at complex \(z\):
\[
\mathcal T_z(w_1,\dots,w_k)=-\log\!\left(1+\frac z{\sum_i e^{w_i}}\right).
\]
For inputs within sup distance \(\rho\) of any \(w_i^0\in[\log b,0]\), let \(S_0=\sum_i e^{w_i^0}\ge d_*b\) and \(S=\sum_i e^{w_i}\). Then \(|S-S_0|\le(e^\rho-1)S_0\), and \(S,z+S\) lie in right half-planes for sufficiently small \(\rho,|z-a|\); the logarithm can be taken as \(\log S-\log(z+S)\). The sum of the absolute input derivatives is
\[
\frac{|z|}{|z+S|}\frac{\sum_i |e^{w_i}|}{|S|}.
\]
It is at most \(a/d_*<1\) at real center inputs and \(z=a\). The displayed relative bounds show it is at most a fixed \(\tau<1\) for all these input boxes, all \(k\ge d_*\), and \(|z-a|\le\varepsilon\), after reducing \(\rho,\varepsilon\). Also \(|\partial_z\mathcal T_z|\le C_a\) uniformly. Choose \(\varepsilon\) so \(\tau\rho+C_a\varepsilon<\rho\). Induction from the terminal value \(w=0\) then proves that every finite truncation is holomorphic on this disk and its log escape remains within \(\rho\) of the real \(a\)-truncation. Boundedness and real convergence on \((a-\varepsilon,a+\varepsilon)\cap(0,d_*)\) give by Vitali a holomorphic limit for every \(T\), with bounds uniform in \(T\). The same proof works at \(a=0\), with real comparison on positive \(z\) only. Cauchy estimates on a smaller disk give the uniform local Lipschitz bounds for the complex escape values. In particular no argument deduces analyticity from real uniform convergence alone.

If the progeny law is leafless, Aïdékon's speed formula uses an independent copy \(B_0\) and \(k=\nu\) independent \(B_i\)'s with weight \(B_0/(z-1+B_0+\sum_{i=1}^k B_i)\). At \(z=a\), the denominator is bounded below by \(c_a(k+1)>0\), since each \(B_i\ge b\). For \(a<1\) check the minimum \(k=d_*\), where the lower bound \(a-1+(d_*+1)b=d_*-a/d_*\) is positive, and then use the positive slope in \(k\); for \(a\ge1\) the bound is immediate. The uniform complex bounds preserve this linear-in-\(k\) lower bound in modulus after shrinking the disk. Thus multiplying this weight by \(k\pm z\) gives uniformly bounded holomorphic integrands. Expectations are holomorphic by dominated Morera, and the denominator expectation of the speed ratio is positive at \(a>0\), equal to 1 at \(a=0\). This proves result 1 without a maximum-degree assumption.

## 2. Exact cancellation of the finite-branch pole

Now suppose \(q>0\), let \(r=1-q\), and let \(K,J\) be the numbers of infinite and finite children at an original root **conditioned on survival**, so \(K\ge1\). The infinite-offspring skeleton is a leafless Galton–Watson tree with progeny law \(K\); \(B\) for an infinite child equals the escape probability on that skeleton, since a finite-branch excursion returns almost surely. We use independent copies \(B_0,B_1,\ldots\) from this backbone, independent of \(K,J\). Write \(S=\sum_{i=1}^K B_i\), and set
\[
W=\frac{B_0}{\lambda-1+B_0+S},\quad
F_\pm(\lambda)=\mathbb E[(K\pm\lambda)W],\quad H(\lambda)=\mathbb E[JW].
\]
The following exact identity holds in the entire ballistic interval (analyticity is asserted only below \(1\)):
\[
v(\lambda)=
\frac{(\lambda-\lambda_c)F_-(\lambda)}
     {(\lambda-\lambda_c)F_+(\lambda)+2\lambda H(\lambda)}.
\tag{2}
\]
In particular \(F_-/F_+\) is the backbone walk's escape speed, but we derive (2) directly from Aïdékon to avoid any moment claim about the time-change.

The binomial split of original offspring with survival probability \(r\) gives \(\mathbb P(K=1)=F'(q)=\lambda_c\). Define \(f_\lambda(B)=B/(\lambda-1+B)\), \(G(\lambda)=\mathbb E[S/(\lambda-1+S); K\ge2]\). Aïdékon's elementary recurrence (4.17) is \(f_\lambda(B)=\lambda^{-1}S/(\lambda-1+S)\). Therefore
\[
\mathbb E f_\lambda(B)=\frac{G(\lambda)}{\lambda-\lambda_c}.
\tag{3}
\]
For \(\lambda<1\) this computation is justified by following the leading unary pipe to its first branching vertex: its length has geometric tail \(\lambda_c^\ell\), independent of the branching-root tree, and each unary vertex multiplies \(f_\lambda\) by \(\lambda^{-1}\). At a branching root \(S\ge2(1-\lambda)\), so the remaining ratio is bounded; the geometric tilt is integrable for \(\lambda>\lambda_c\). At \(\lambda\ge1\), \(f_\lambda(B)\le1\), so the same averaging is immediate.

There is an exact marked-child identity. For \(k\ge1\),
\[
\mathbb E[J;K=k]=\frac{q}{r}(k+1)\mathbb P(K=k+1),
\tag{4}
\]
by replacing \((n-k)\binom nk\) by \((k+1)\binom n{k+1}\) in the conditional binomial probabilities divided by \(r\). The conditional weight \(W\) depends on \(K\) and independent \(B_i\)'s, not otherwise on \(J\). By exchangeability, \((k+1)\mathbb E[W\mid K=k]\) is the expected sum of \(k+1\) backbone escape values divided by \(\lambda-1\) plus that sum. Thus (4) gives \(H=(q/r)G\).

In the original Aïdékon formula, the term with \(\beta_0=0\) is interpreted as zero, as appropriate in the escape density. For \(\beta_0>0\) and at least one infinite child of the original root, the numerator and denominator contributions are \(r^2(F_-+H)\) and \(r^2(F_++H)\). The terms with \(\beta_0>0\) and *no* infinite child have weights \(r\,\mathbb E[(\nu\pm\lambda)q^\nu]\mathbb E f_\lambda(B)=r q(\lambda_c\pm\lambda)G/(\lambda-\lambda_c)\). This subtracts \(r qG=r^2H\) from the numerator, and the combined denominator extra becomes \(2r^2\lambda H/(\lambda-\lambda_c)\), proving (2).

Section 1 applies to the backbone with \(d_*=1\). Its linear-in-\(K\) denominator bound shows \(F_\pm,H\) are holomorphic near each real \(a\in(0,1)\); the majorant for \(H\) is even bounded by \(C J\), which is integrable since \(m<\infty\). At \(a=\lambda_c\), \(F_->0\) because \(K\ge1>\lambda_c\), and \(H>0\) by (4) and \(\mathbb P(K\ge2)>0\). The denominator of (2) is therefore nonzero at the endpoint. The exact right slope (and strict increase of speed just above \(\lambda_c\)) is
\[
v'_+(\lambda_c)=\frac{F_-(\lambda_c)}{2\lambda_c H(\lambda_c)}\in(0,\infty).
\tag{5}
\]
In the outward parameter \(\beta=1/\lambda\), the corresponding derivative from the ballistic side at \(\beta_c=1/\lambda_c\) is \(-\lambda_c^2\) times (5). This refines, and is consistent with, the earlier strict linear bound in that convention. The zero-speed side is the classical Lyons–Pemantle–Peres phase, not a continuation of (2) as the actual speed.

## 3. Initial monotonicity of harmonic dimension

For a leafless law take \(K=\nu\), \(S=\sum_{i=1}^K B_i\) and use Lin's dimension formula (8) and following display:
\[
d(\lambda)=\frac{\mathbb E[V\log(S+\lambda)]}{\mathbb E V},
\qquad V=\frac{B_0 S}{\lambda-1+B_0+S}.
\]
The same common complex neighborhood gives bounded \(V\) and an analytic logarithm of \(S+z\) bounded in modulus by \(C_a+\log(1+K)\). Finite mean suffices for dominated Morera; the normalization is positive on the real axis and is 1 at zero. At zero \(B_i=1\), \(B'_i=-1/K_i\) with independent copies \(K_i\) of \(K\), by differentiating \(B=S/(\lambda+S)\). Put \(h=\mathbb E(1/K)\). Then
\[
V(0)=1,\quad \mathbb E[V'(0)\mid K]=-h-\frac{1-h}{K},\quad
\mathbb E[(\log(S+\lambda))'|_{\lambda=0}\mid K]=\frac1K-h.
\]
The last derivative has mean zero. Differentiating the normalized expectation gives exactly (1); the covariance is strictly negative unless \(K\) is constant (use the independent-copy covariance identity). This shows strict local increase by continuity of the derivative. The same calculation gives initial derivative \((1-h)(m h-1)>0\) for the average progeny along the harmonic ray, Lin Question 2's first observable, since it is \(\mathbb E[KV]/\mathbb E V\). Neither result yields unrestricted monotonicity in \(\lambda\).
