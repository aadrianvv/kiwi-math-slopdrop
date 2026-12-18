# The first finite-size correction for the random assignment problem

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

For an \(n\times n\) array of independent costs with a common law \(F\), let \(C_n(F)\) be the minimum total cost over perfect assignments. Let \(X\sim{\rm Exp}(1)\) and suppose \(F\) is the law of \(Y=g(X)\), where \(g\) is nonnegative and nondecreasing, \(\mathbb E Y^2<\infty\), and
\[
g(x)=a x+b x^2+o(x^2)\qquad (x\downarrow0),\qquad a>0,\ b\in\mathbb R.
\]
Then
\[
\boxed{\quad\mathbb E C_n(F)=a\zeta(2)+\frac{-a+4b\zeta(3)}n+o(n^{-1}).\quad}
\]
In particular,
\[
\mathbb E C_n({\rm Uniform}[0,1])
  = \zeta(2)-\frac{1+2\zeta(3)}n+o(n^{-1}).
\]
For a nonnegative law of finite second moment with \(F(y)=\lambda y+\tfrac12 \mu y^2+o(y^2)\) at zero and \(\lambda>0\), take \(g=F^{-1}(1-e^{-x})\), giving \(a=1/\lambda\) and \(b=-(\lambda^2+\mu)/(2\lambda^3)\). Thus the correction depends only on the first two Taylor coefficients of the cumulative law at zero. The same inversion follows by monotone upper/lower bracketing if the law is not assumed to have a density away from zero.

**Prior and scope.** [Parisi–Ratiéville (2002), Eq. (6)](https://arxiv.org/pdf/cond-mat/0204595#page=2) corrected the earlier replica prediction for the flat-law \(1/n\) coefficient, obtaining the value above by the replica computation; see also their Section 3 and conclusion. The density-derivative dependence is consistent with the replica analysis reported there and in [Caracciolo–D’Achille–Malatesta–Sicuro, *The random fractional matching problem*, §1.1](https://doi.org/10.1088/1742-5468/aabbc8). [Caracciolo–D’Achille–Malatesta–Sicuro, *Finite size corrections in the random assignment problem* (2017)](https://matteodachille.github.io/assets/FSC.pdf) gives the broader replica predictions. These computations are not used in the proof. We use the exact mean in the exponential model from [Linusson–Wästlund](https://doi.org/10.1007/s00440-003-0306-3) and [Nair–Prabhakar–Sharma](https://web.stanford.edu/~balaji/papers/parisi.pdf), and [Aldous (2001), Theorems 2 and 4](https://arxiv.org/pdf/math/0010063#page=4) for the single-edge limit distribution and asymptotic essential uniqueness in that same exponential model. The new step is a uniform upper bound on all selected cost order statistics permitting a comparison of two coupled optima at order \(1/n\). No Gaussian fluctuation, higher-order finite-size term, or nonbipartite mean formula is claimed.

## 1. Deterministic repair in simultaneous cheap subgraphs

Write \(\ell_j=1+\log(n/j)\) for \(1\le j\le n\). On one \(K_{n,n}\), let \(X_e\) be the independent \({\rm Exp}(1)\) costs, and at level \(j\) declare an edge cheap if \(X_e\le A\ell_j/n\). For each prescribed \(D>0\), choose a fixed \(A=A(D)\) large enough. With probability \(1-O_D(n^{-D})\), the following properties hold simultaneously, where \(q=\lfloor n/4\rfloor\):
* For every \(j\) and every set \(U\) on one side with \(j\le |U|\le q\), at level \(j\) its neighbor set has size at least \(2|U|\).
* At level \(n\), every pair of opposite \(q\)-sets has a cheap edge between them; the same then holds at all levels since \(\ell_j\ge1\).

For the first property, for fixed \(j,u\) bound failure by
\[
2\binom nu\binom n{2u} e^{-(A\ell_j/n)u(n-2u)}
\le 2\exp\big[-(A/2-3)u\log(en/u)\big].
\]
Use \(u\ge j\), \(n-2u\ge n/2\), and the exact absent-edge probability \(e^{-A\ell_j/n}\). The function \(u\log(en/u)\) is increasing on \([1,n]\), and summing over \(j,u\) pays at most \(n^2\). The second property fails with probability at most \(4^n e^{-Aq^2/n}\), exponentially small for a large fixed \(A\). Denote the simultaneous good event by \(E_n\).

Consider **any** current matching of size \(n-j\) on \(E_n\), even one chosen using all the edges. Direct each level-\(j\) cheap edge from left to right (including a matching edge if cheap), and direct each current matching edge from right to left. Start left-side reachability from all \(j\) unmatched left vertices. If the cheap neighbors hit an unmatched right vertex, there is an augmenting walk. Otherwise every neighbor is matched, and the inverse partners can be added to the next left level, doubling the left reached set as long as its size is at most \(q\). Run the analogous backwards reachability from all unmatched right vertices, unless an augmenting walk already found. Each saturation to size at least \(q\) costs at most \(O(\ell_j)\) arcs, even when \(j\ge q\) (then no doubling is needed). Join the two reached sets by the second property, giving a directed walk from an unmatched left vertex to an unmatched right vertex with \(O(\ell_j)\) arcs. Removing repetitions gives a simple directed path. An apparent forward arc along a current matching edge would have to be immediately followed by its reverse (since its right endpoint is matched and has only its matching edge as an outgoing arc), and so does not occur in the simple path. Hence the path is a genuine augmentation and all added edges are cheap at level \(j\).

Apply this argument to either cost model \(H_e=X_e\) or \(H_e=g(X_e)\). The cheap edges at level \(j\) have \(H\)-cost at most \(C_g A\ell_j/n\) for all large \(n\), because the largest threshold tends to zero and \(g(x)\le 2a x\) near zero. Starting with any matching of size \(n-s\), augment at \(j=s,s-1,\ldots,1\). At each stage a deleted edge only decreases the cost because the weights are nonnegative. Thus the final cost is at most the partial cost plus
\[
\frac{C}{n}\sum_{j=1}^s \ell_j^2
   \ \le\frac{C's}{n}\ell_s^2 .
\]
The sum bound follows by writing \(\ell_j=\ell_s+\log(s/j)\) and integrating the decreasing summand on \(0<j/s\le1\); the first two moments of \(-\log v\) on \((0,1)\) are \(1,2\).

Now delete the \(s\) largest edges of an optimal \(H\)-matching and repair. Optimality implies that the sum of their costs is at most the repair upper bound. In particular, on \(E_n\) the \(s\)-th largest selected \(H\)-cost is at most \(C'\ell_s^2/n\), for every \(s\). For the \(g(X)\)-optimal matching this also bounds the \(s\)-th largest selected \(X\)-cost by \(C''\ell_s^2/n\): the order statistics commute with the nondecreasing \(g\), their maximum transformed value is \(O(\log^2 n/n)\), and \(g(x)\ge ax/2\) on a fixed small interval and is bounded below by a positive constant beyond it. The matching used for the comparison therefore enjoys the same tail bound in the common exponential coordinates.

## 2. Moment control and asymptotic essential uniqueness

Denote the two coupled optima by \(M_X,M_g\), using any measurable rule to resolve ties. For either matching and \(r\ge1\), put
\[
T_r(M)=n^{-1}\sum_{e\in M}(nX_e)^r.
\]
For each fixed \(r\), the good-event bound just proved gives \(T_r(M)\le C_r\), since \(n^{-1}\sum_{s=1}^n \ell_s^{2r}\le\int_0^1(1-\log v)^{2r}\,dv\). Also \(T_r(M)\le n^{r-1}\sum_{e\in K_{n,n}}X_e^r\) always, whose \(L^2\) norm is \(O_r(n^{r+1})\) by the triangle inequality and exponential moments. Choose \(D=40\), say, throughout, so for \(r=1,2,4\), \(\mathbb E[T_r(M);E_n^c]=o(1)\). In particular the uniformly rooted squared selected exponential cost for \(M_X\) is uniformly integrable, since its fourth moment is bounded. By exchangeability (or an independent uniform root) and Aldous’s Theorem 2, \(\mathbb E T_2(M_X)\to\mathbb EW^2\), where \(W\) has Aldous’s limit density
\[
h(t)=\frac{t e^t}{(e^t-1)^2}-\frac1{e^t-1}
=-\frac{d}{dt}\frac{t}{e^t-1},\qquad t>0 .
\]
Thus
\[
\mathbb E W^2=2\int_0^\infty\frac{t^2}{e^t-1}\,dt=4\zeta(3)
\]
by expansion of the positive exponential series.

For a matching \(M\) write \(X(M)=\sum_{e\in M}X_e\), \(g(M)=\sum_{e\in M}g(X_e)\). On \(E_n\), the order-statistic bound and the hypothesis on \(g\) ensure \(|g(M)-aX(M)|=O(n^{-1})\) for both \(M_X,M_g\). Since \(g(M_g)\le g(M_X)\), it follows that \(0\le X(M_g)-X(M_X)=O(n^{-1})\) there. On \(E_n^c\), the difference is bounded by \(\sum_e X_e\), with \(L^2\) norm \(O(n^2)\). Consequently \(\mathbb EX(M_g)-\mathbb EX(M_X)=O(n^{-1})\). Aldous’s asymptotic essential uniqueness (Theorem 4, also along subsequences) now applies to the random permutation \(M_g\) as a measurable function of the very same exponential matrix: its expected exponential cost tends to \(\zeta(2)\), so its expected disagreement fraction \(K_n/n\) with \(M_X\) tends to zero. Aldous scales the individual exponential variables by \(n\) and takes the average over rows, exactly our total \(X(M)\).

By rowwise cancellation and Cauchy–Schwarz,
\[
|T_2(M_g)-T_2(M_X)|
\le (K_n/n)^{1/2}\big(T_4(M_g)^{1/2}+T_4(M_X)^{1/2}\big).
\]
The bounded fourth-moment averages and the expected disagreement estimate make the expectation of this difference tend to zero. Hence both \(\mathbb E T_2(M_X)\) and \(\mathbb E T_2(M_g)\) converge to \(4\zeta(3)\).

## 3. First-order comparison

Pointwise, the two optimality inequalities give
\[
g(M_g)-aX(M_g)
\ \le C_n(F)-a C_n({\rm Exp}(1))
\ \le g(M_X)-aX(M_X).
\]
On \(E_n\), both margins multiplied by \(n\) are \(bT_2(M)+o(1)\) uniformly: use the common \(O(\log^2 n/n)\) maximum and the bounded \(T_2\) to control the Taylor remainder. On \(E_n^c\) the middle difference multiplied by \(n\) is integrable and has vanishing contribution to its expectation, since its absolute value is bounded by \(n\sum_e(g(X_e)+aX_e)\), with \(L^2\) norm \(O(n^3)\), and \(\mathbb P(E_n^c)=O(n^{-40})\). Thus the sandwich on the good event and the two matching moment limits yield
\[
n\big[\mathbb E C_n(F)-a\mathbb E C_n({\rm Exp}(1))\big]\longrightarrow4b\zeta(3).
\]
Finally the exact exponential mean is \(\sum_{k=1}^n k^{-2}=\zeta(2)-1/n+O(n^{-2})\). In the uniform example \(g(x)=1-e^{-x}=x-x^2/2+O(x^3)\). This proves both assertions.
