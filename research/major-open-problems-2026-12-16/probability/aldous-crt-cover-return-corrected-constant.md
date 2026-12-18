# The Brownian CRT cover-and-return constant is four, not six, times root two pi

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

For a uniform random labelled tree \(T_n\) on \(n\) vertices, run discrete-time simple random walk from the labelled root, and let \(C_n^+\) be the time to cover and return to the root. The annealed expectation satisfies
\[
 \lim_{n\to\infty} n^{-3/2}\mathbb E C_n^+ =4\sqrt{2\pi}.
 \tag{1}
\]
Equivalently, for the Brownian continuum random tree and Brownian motion normalized as in [Andriopoulos–Croydon–Margarint–Ménard, arXiv:2410.03922v2](https://arxiv.org/pdf/2410.03922v2), \(\mathbb E^{\cal T}\tau^+_{\mathrm{cov}}({\cal T})=4\sqrt{2\pi}\). This is a negative resolution, with the corrected exact constant, of [Aldous 1991 Conjecture 14](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=12) and the corresponding [2026 Problem 4](https://arxiv.org/pdf/2410.03922v2#page=8), which give \(6\sqrt{2\pi}\). Corollary 1.5(c) of the latter paper proves moment convergence to the continuum quantity, but deliberately does not identify its value. We use that theorem and give the remaining exact calculation. No cover-without-return constant is claimed. Scoped searches of the literal 1991 conjecture and the later cover-and-return literature found no exact overlap.

The key calculation is an unconditioned critical-tree excursion tail, valid for every nondegenerate critical offspring law of finite variance \(\sigma^2\). For Aldous's fictitious-root excursion count \(R\) on the entire Galton–Watson family tree, and \(B=\Gamma(R)\) conditional on \(R\),
\[
 \mathbb P(R>x)\sim\mathbb P(B>x)\sim\frac{4}{\sigma^2 x}.
 \tag{2}
\]
This also refutes the coefficient in Aldous 1991 Conjecture 10: \(f(x)\sim6/(\sigma^2 x^2)\) for the density of \(B\) would imply a different tail constant. We do not need or claim a density equivalent.

## 1. Exact excursion recursion and its absorbed dual

Attach a new root with a single edge to the old root. Starting at this new root, \(R\ge1\) counts traversals from it into the old tree before covering. The original tree is finite almost surely. Write \(Q\) for the number of children of the old root and \(\phi\) for its probability generating function. By [Aldous Corollary 6 and equation (4)](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=6), and [Corollary 9](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=10), the gamma variable \(B\) satisfies
\[
 B\stackrel d=H\!\left(\max_{1\le i\le Q}B_i\right),\qquad
 H(t)\stackrel d=\Gamma(1+\operatorname{Pois}(t)),
 \tag{3}
\]
where the \(B_i\) are independent copies of \(B\), \(Q\) is independent of them, and the empty maximum is zero. The gamma distributions have unit-rate convention. In brief, independent unit-rate Poisson clocks on all branches of the old root produce the discrete uniform choice of excursion direction when their points are merged. For each child the required count of excursions has that child's fictitious-root law, and the time of its last required clock ringing is gamma with that count as shape. The old tree is covered within the last of these required excursions; the independent fictitious-root clock counts the returns before that time, to which one adds the original entry into the tree. Taking a gamma variable of shape equal to this count gives (3).

There is a particularly simple exact dual kernel. Let
\[
 Y_x=\sum_{i=1}^{N_x}E_i,\qquad
 N_x\sim\operatorname{Pois}(x),\quad E_i\sim\operatorname{Exp}(1)\ \text{i.i.d.},
\]
independent, and set an empty sum to zero. Comparing Poisson arrival counts with their waiting times gives
\[
 \mathbb P(H(t)\le x)=\mathbb P(\operatorname{Pois}(t)<\operatorname{Pois}(x))
                    =\mathbb P(Y_x>t),\qquad x,t\ge0.
 \tag{4}
\]
The Poisson variables in the middle are independent. This includes the endpoint \(t=0\), for which the right side is \(1-e^{-x}\).

Set \(F(x)=\mathbb P(B>x)\) and \(G(u)=1-\phi(1-u)\), \(u\in[0,1]\). The law of \(B\) has a density by (3), and \(B>0\) a.s. Applying (4) with two independent collections in (3) yields the tail equation
\[
 F(x)=(\mathscr T F)(x),\qquad
 (\mathscr T v)(x)=\mathbb P(Y_x=0)+\mathbb E[G(v(Y_x));Y_x>0].
 \tag{5}
\]
The empty maximum is allowed when \(Y_x>0\); at \(Y_x=0\) the strict inequality in (4) gives no contribution to \(1-F(x)\). In particular \(F(0)=1\).

Write \(\beta=\sigma^2/2\). We have \(G^m(1)\to0\) by critical extinction, \(G\) is increasing and concave with \(G(0)=0\), and
\[
 d(u):=u-G(u)=\beta u^2+o(u^2)\quad (u\downarrow0),\qquad
 0<c_\phi u^2\le d(u)\le\beta u^2\quad(0<u\le1).
 \tag{6}
\]
Indeed \(\phi'(1)=1\) and \(\phi''(1)=\sigma^2>0\); the integral Taylor remainder uses \(0\le\phi''(1-s)\le\sigma^2\). The lower constant comes from positivity of \(\phi''(s)\) for \(s>0\) and continuity of \(d(u)/u^2\) including at zero. Concavity also gives \(|G(u)-G(v)|\le G(|u-v|)\). Hence (5) is monotone, and for functions valued in \([0,1]\), the sup-norm separation of their \(m\)th iterates is at most \(G^m(1)\). This comparison also applies if at every iteration the values on a fixed bounded part of the state space are instead frozen at the actual \(F\). Consequently global supersolutions dominate \(F\), and a subsolution on an exterior interval with boundary values below \(F\) is dominated by \(F\).

An elementary lower bound gives \(L:=\liminf_{x\to\infty}xF(x)>0\). Interpret (5) as the chance that some vertex of a critical Galton–Watson tree, starting at label \(x\), hits zero at its dual transition: each vertex evolves by the kernel \(Y\), and if its new label is positive its \(Q\) children inherit this as their starting label, then evolve independently. The success probability solves (5) and uniqueness gives \(F\). The Laplace transform of \(Y_x\) is \(\exp(-x\lambda/(1+\lambda))\), so \(m\) successive transitions from \(x\) have atom \(e^{-x/m}\) at zero by composition. Independently of these transitions, the probability the tree has height at least \(m\) is \(G^m(1)\sim1/(\beta m)\): the recursion \(q_{m+1}=q_m-\beta q_m^2+o(q_m^2)\) gives this by differences of the reciprocals. Conditional on having height at least \(m\), pick a path of \(m\) transitions using only the genealogical tree (not the labels). Along that path the atom at zero gives success probability at least \(e^{-x/m}\). Choose \(m=\lceil x\rceil\).

## 2. Sharp tail comparison, without an assumed regular variation

The following elementary Taylor control drives the two barriers. For \(\Delta=Y_x-x\),
\[
 \mathbb E\Delta=0,\quad \mathbb E\Delta^2=2x,\quad
 \mathbb E|\Delta|^3=O(x^{3/2})\ (x\ge1),\qquad
 \mathbb P(|\Delta|>\eta x)\le C_\eta e^{-c_\eta x}.
 \tag{7}
\]
The first two statements are from the compound Poisson law, the third from its fourth central moment \(12x^2+24x\), and the last from \(\mathbb E e^{s\Delta}=\exp(xs^2/(1-s))\) for \(s<1\). Consider \(w(x)=A/x+K/x^p\), with \(p>1\) fixed and \(K\ge0\), at a point where \(w(x)<1\), and let \(v=\min(1,w)\), \(v(0)=1\). On \([x/2,2x]\), the absolute \(j\)th derivatives of \(w\) are bounded by \(C_j w(x)x^{-j}\). Since \(v\le w\) there, Taylor's formula to second order on this interval and (7) give
\[
 \mathbb E v(Y_x)\le w(x)+x w''(x)
                  +C\{w(x)x^{-3/2}+e^{-c x}\}.
 \tag{8}
\]
The Taylor remainder uses the third absolute moment; discarded first and second moments are exponentially small by Cauchy–Schwarz and (7). The contribution outside the interval is bounded using \(0\le v\le1\). The constants are independent of \(K\). The same estimate in both directions holds for \(w=v=A/(x+B_0)\), \(B_0\ge A\), at positive \(x\), by the same derivative bounds, with constants uniform in \(B_0\). For that second family, also
\[
 \mathbb E v(Y_x)^2 \le v(x)^2(1+C x^{-1/2})+C e^{-c x},
 \tag{9}
\]
using the first derivative of \(v^2\) on \([x/2,2x]\) and \(\mathbb E|\Delta|\le\sqrt{2x}\). These estimates do not replace the nonlocal kernel by a limiting differential equation.

**Supersolution.** Fix \(A>2/\beta\). Choose \(p>1\) so close to 1 that \(p(p+1)/A<\beta\). For \(w=A/x+K/x^p\) as above,
\[
 xw''(x)\le \frac{p(p+1)}x w(x)
          \le \frac{p(p+1)}A w(x)^2 .
 \tag{10}
\]
As \(v(0)=1\), (5) is exactly
\[
 \mathscr T v(x)=\mathbb E v(Y_x)-
      \mathbb E[d(v(Y_x));Y_x>0].
\]
Choose fixed \(\eta>0\) small and \(\beta_-<\beta\) so that
\(\beta_-(1+\eta)^{-2p}>p(p+1)/A\). When \(w(x)<1\) is sufficiently small, on \(|Y_x-x|\le\eta x\) we have no clipping, \(v(Y_x)\ge (1+\eta)^{-p}w(x)\), and \(d(v(Y_x))\ge\beta_- v(Y_x)^2\) by (6). Thus the reaction term dominates the quadratic in (10) by a fixed positive margin for large \(x\), using (7). The error in (8) is \(o(w(x)^2)\) uniformly in \(K\) because \(w(x)\ge A/x\). If \(w(x)<1\) is not small, the same local event yields \(v(Y_x)\ge(1+\eta)^{-p}w(x)\) even after clipping at 1, and (6) gives a positive constant lower bound on the reaction. Meanwhile \(xw''\le C/x\) and the error in (8) tends to zero. Therefore there exists \(X\) independent of \(K\) such that \(\mathscr T v\le v\) at all \(x\ge X\); where \(v=1\) this is automatic. Take \(K\) large enough that \(v=1\) on \([0,X]\) as well. Comparison gives \(\limsup xF(x)\le A\). Letting \(A\downarrow2/\beta\) gives the sharp upper constant.

**Subsolution bootstrap.** Suppose \(0<A<2/\beta\) and \(A^2<(2/\beta)L\). Pick \(0<c<L\) with \(A^2<(2/\beta)c\), and choose \(b>0\) satisfying
\[
 \max\{0,A/c-1\}<b<2/(\beta A)-1 .
\]
Fix large \(X\), let \(B_0=bX\), and use \(v(x)=A/(x+B_0)\), which takes values in \([0,1]\) for large \(X\). Then \(v(x)\le F(x)\) for \(0\le x\le X\): on the unbounded part of this interval \(xF(x)\ge c\) by the definition of \(L\), while \(xv(x)\le A/(1+b)<c\); on any initial fixed compact interval this follows for large \(X\) from \(F(x)\ge\mathbb P(Y_x=0)=e^{-x}\). For \(x\ge X\), (8)–(9) and (6) give
\[
 \mathscr T v(x)-v(x)
 \ge x v''(x)-\beta v(x)^2
      -C\{v(x)x^{-3/2}+v(x)^2 x^{-1/2}+e^{-cx}\}.
\]
The atom at zero is favorable for this lower bound, because \(\mathscr T\) weights it by one, not \(v(0)\le1\). Since \(B_0\le b x\), the first two terms are at least
\([\,2/(A(1+b))-\beta\,]v(x)^2\), with a positive coefficient. Also \(v(x)\ge A/((1+b)x)\), so the errors are \(o(v(x)^2)\) uniformly for \(x\ge X\) as \(X\to\infty\). Hence \(v\) is a subsolution on that exterior. Use the comparison with boundary frozen at \(F\) to get \(F\ge v\), so \(L\ge A\). If \(L<2/\beta\), some \(A\) strictly between \(L\) and \(\sqrt{(2/\beta)L}\) would satisfy these conditions, a contradiction. This proves \(\lim xF(x)=2/\beta=4/\sigma^2\).

The same tail holds for the count \(R\), by gamma concentration uniformly on either side of its running index. For \(0<\varepsilon<1\), conditional on \(R>r\), the chance that \(\Gamma(R)>(1-\varepsilon)r\) is at least \(1-e^{-c_\varepsilon r}\). Conditional on \(R\le r\), the chance that \(\Gamma(R)>(1+\varepsilon)r\) is at most \(e^{-c'_\varepsilon r}\). These estimates follow from stochastic monotonicity of the gamma sums and standard Chernoff bounds at integer shapes \(\lfloor r\rfloor\) or \(\lfloor r\rfloor+1\). Thus \(\liminf r\,\mathbb P(R>r)\) and \(\limsup r\,\mathbb P(R>r)\) are squeezed between \(4/(\sigma^2(1+\varepsilon))\) and \(4/(\sigma^2(1-\varepsilon))\). This proves (2).

## 3. Exact deconditioning to the uniform tree and the continuum

Take Poisson(1) offspring. The entire tree size \(N\) satisfies \(\mathbb P(N=n)\sim(2\pi)^{-1/2}n^{-3/2}\), and conditional on \(N=n\) the rooted tree is the uniform-labelled-tree model when labels and order irrelevant to the walk are forgotten ([Aldous Lemmas 12–13](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=12), or the Borel distribution and Stirling). Let \(R_n\) be the excursion count \(R\) under that conditioning. On each fixed tree, [Aldous Lemma 4](https://www.stat.berkeley.edu/~aldous/Papers/me51.pdf#page=4) gives
\[
 \mathbb E_T C^+=2(n-1)(\mathbb E_T R-1).
 \tag{11}
\]
This convention is for the walk on the original \(n\)-vertex tree rooted at the labelled vertex, not the tree with fictitious root. The 2026 convergence of moments in Corollary 1.5(c) gives a finite limit \( L_R:=\lim \mathbb E R_n/\sqrt n\) by (11), and \(\sup_n n^{-3}\mathbb E(C_n^+)^2<\infty\).

We also have \(\mathbb E R_n^2\le C n\). Indeed on each fixed tree the artificial-root excursions are i.i.d. by strong Markov. If the tree has not been covered in the first \(r+s\) excursions, neither the first \(r\) excursions nor the next \(s\) excursions alone cover it. Hence the conditional tail is submultiplicative, as in Aldous equation (7): \(\mathbb P_T(R>r+s)\le\mathbb P_T(R>r)\mathbb P_T(R>s)\). At \(r=\lceil 2\mathbb E_T R\rceil\), the tail is at most \(1/2\) by Markov's inequality, so summing the resulting geometric bound yields \(\mathbb E_T R^2\le C(\mathbb E_T R)^2\). Use (11), Jensen's inequality on the conditional expectation of \(C^+\), and the annealed second moment. The \(n=1\) case is harmless.

Now (2) gives
\[
 \lim_{r\to\infty}\frac{\mathbb E(R\wedge r)}{\log r}=4 .
\]
On the other hand the conditioned second moment and \(n^{-3/2}\) size probabilities give the exact same truncated moment up to a bounded error:
\[
 \mathbb E(R\wedge r)
   =\sum_{n\le r^2}\mathbb P(N=n)\,\mathbb E R_n+O(1).
\]
The contribution from \(n>r^2\) is at most \(r\,\mathbb P(N>r^2)=O(1)\). For \(n\le r^2\), the loss from truncation is at most \(r^{-1}\sum_{n\le r^2}\mathbb P(N=n)\mathbb E R_n^2=O(1)\). The sum divided by \(\log r\) tends to \(2 L_R/\sqrt{2\pi}\) by the harmonic sum and the existence of \(L_R\). Thus \(L_R=2\sqrt{2\pi}\). Applying (11) gives exactly (1). This truncated-moment calculation requires no distributional limit for \(R_n/\sqrt n\).

For any nondegenerate critical offspring law with an exponential moment, the same argument gives the normalized conditioned-tree limit \(\sigma n^{-3/2}\mathbb E C_n^+\to4\sqrt{2\pi}\) along the admissible sizes. To check the normalization, let \(d\) be the integer span of the offspring law. Since \(p_0>0\), possible large sizes are \(n\equiv1\bmod d\); Dwass's formula and the lattice local central limit theorem give \(\mathbb P(N=n)\sim d/(\sigma\sqrt{2\pi})\,n^{-3/2}\) along them. Corollary 1.5(c) gives the same existence and second-moment inputs along that support, and \(\sum_{n\le r^2,n\equiv1\bmod d}1/n\sim (2/d)\log r\). The coefficient \(4/\sigma^2\) in (2) then forces \(L_R=2\sqrt{2\pi}/\sigma\). This is consistent with the exact continuum normalization of the Poisson case.

**Where the old number changes.** The original heuristic used the symmetric kernel \(h(t,x)=e^{-t-x}\sum_{j\ge0}(tx)^j/(j!)^2\). As a probability measure in \(t\) at fixed \(x\), its mean is \(x+1\) and variance \(2x+1\). A local Taylor expansion of \((t/x)^{-\alpha}\) near \(t=x\) therefore has leading correction \(-\alpha/x+\alpha(\alpha+1)/x=\alpha^2/x\); at \(\alpha=2\) this is \(4/x\), not \(6/x\). This observation identifies the missing centering effect but is not a proof of the tail or its density, because a pure reciprocal power is singular at zero and a priori regular variation is not available. The exact dual and global comparison above avoid both issues.
