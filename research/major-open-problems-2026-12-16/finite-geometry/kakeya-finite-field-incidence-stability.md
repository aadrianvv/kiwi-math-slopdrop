# Incidence rigidity and near-unique lines in small finite-field Kakeya sets

**Theorem.** Fix \(n\ge2\) and \(M=2^{n-1}\). There are \(q_0(n)\) and \(C_n\) such that the following hold for every prime power \(q\ge q_0(n)\). Suppose \(K\subseteq\mathbb F_q^n\) contains a line in every nonhorizontal direction, and arbitrarily choose one such line in each of these \(q^{n-1}\) directions. If \(m(p)\) is the number of selected lines through \(p\), then
\[
\begin{aligned}
\sum_{p\in K}(m(p)-M)_+
 &\le C_n\left(|K|-\frac{q^n}{(2-1/q)^{n-1}}\right),\\
\sum_{p\in K}|m(p)-M|
 &\le C_n\left(|K|-\frac{q^n}{M}\right).                           \tag{1}
\end{aligned}
\]
In particular every such witness arrangement for an asymptotically smallest Kakeya set uses exactly \(M\) selected lines at all but \(o(q^n)\) points of the set. For a full Kakeya set the same conclusion holds with all projective directions selected, adding \(O_n(q^{n-1})\) to the second bound. Furthermore, in either setting the number of directions (respectively nonhorizontal or all) for which \(K\) contains **two or more** distinct lines is at most
\[
\frac{C_n}{q}\left(|K|-\frac{q^n}{M}\right).                       \tag{2}
\]
Thus for \(K\) within \(O(q^{n-1})\) of the leading bound, the full set of exceptional multiplicities has size \(O(q^{n-1})\), and only \(O(q^{n-2})\) directions can fail uniqueness. This does not determine the optimum coefficient of \(q^{n-1}\) or classify the extremal shapes.

The load-bearing input is the polynomial method of [Bukh–Chao, *Sharp density bounds on the finite field Kakeya problem*, Theorem 1 and §§2–4](https://arxiv.org/pdf/2108.00074). It gives size \(q^n/(2-1/q)^{n-1}\) already for the almost Kakeya hypothesis above, and the Dvir and Kopparty–Saraf–Sudan constructions show the leading density \(1/M\) is correct. Here we retain the deficit in the homogeneous jet dimension count. Earlier planar stability, e.g. [Weiner–Szőnyi](https://real.mtak.hu/21824/1/stabeven_final.pdf), addresses the near-minimum planar incidence spectrum; the argument here is a uniform all-dimensional line-multiplicity statement applying in either characteristic and to every selected arrangement.

## 1. The Bukh–Chao polynomial setup

Set \(s=2-1/q\) and let \(r\) tend to infinity through positive multiples of \(q\), with \(q,n\) fixed. Use their polynomial space \(V\) of total degree \(<srq\) and total degree \(<rq\) in the first \(n-1\) variables. For \(p\in K\), impose their Hasse-derivative line conditions \(W_p\) in each chosen line through \(p\). Write \(i\in\mathbb Z_{\ge0}^{n-1}\) for the Hasse derivative multi-index in the first \(n-1\) variables. Then for each \(i\) with \(|i|<r\), require that the \(j\)-th univariate Hasse derivative at \(p\) along the line of this derivative vanish for every integer \(j\ge0\) satisfying \(j<sr-|i|/q\). These are exactly the conditions from their equation (2). On translating \(p\) to the origin, each such condition is homogeneous on the Taylor coefficients of degree \(k=|i|+j\). Bukh–Chao's Lemma 9 gives \(V\cap\bigcap_{p\in K} W_p=\{0\}\). Their equation (8) gives
\[
\dim V=\bigl(n(1-1/q)+1\bigr) q^n r^n/n!+O_{n,q}(r^{n-1}).
\]
Their Lemma 10 bounds \(\operatorname{codim} W_p\) by
\[
\bigl(s^n+(n-1)(1-1/q)m(p)\bigr)r^n/n!+O_{n,q}(r^{n-1}).
\]
In high homogeneous degrees \(k\ge sr\), the latter estimate counts all the written conditions on every line through \(p\), irrespective of overlap. We improve this exact step.

## 2. A uniform loss from overcrowding

Put \(d=n-1\), so \(M=2^d\). Take \(\delta>0\) depending only on \(n\), small enough that \((2+\delta)^d\le M+1/8\) and \((3\delta)^d\le1/[8(M+1)]\). Take \(q\) sufficiently large in terms of \(n\) that \(1/q\le\delta/2\) and \(1-1/q\ge1/2\). Use integer homogeneous degrees \(2r\le k\le(2+\delta)r\), all of which are high degrees. In each, the number \(J_k(r)\) of written conditions per line is the number of \(i\) with
\[
\frac{k-sr}{1-1/q}<|i|<r .
\]
Indeed here \(j=k-|i|\) is automatically nonnegative. The lower endpoint divided by \(r\) is at most \(3\delta\), so by the simplex count
\[
J_k(r)\ge \left(1-\frac1{8(M+1)}\right)\frac{r^d}{d!}-O_n(r^{d-1}).
\]
The dimension of this homogeneous layer is \(\binom{k+n-1}{n-1}\le (M+1/8)r^d/d!+O_n(r^{d-1})\), uniformly in this range. Consequently, for integer \(m\ge M+1\), the count \(mJ_k(r)\) used in the old bound exceeds the rank of the constraints by at least
\[
\left(m-M-\frac{m}{8(M+1)}-\frac18\right)\frac{r^d}{d!}
-O_{n,q}(r^{d-1})
\ \ge\ \frac34(m-M)\frac{r^d}{d!}-O_{n,q}(r^{d-1}),
\]
since \(m/(M+1)\le m-M\) and \(1\le m-M\). No independence of any derivative conditions is claimed. For \(m\le M\) retain the old bound. Summing over the \(\delta r+O(1)\) degrees and retaining the unchanged low-degree bound gives
\[
\operatorname{codim} W_p
\ \le\
\left(s^n+(n-1)(1-1/q)m(p)-\kappa_n(m(p)-M)_+\right)r^n/n!
+O_{n,q}(r^{n-1})
\]
with, for instance, \(\kappa_n=n\delta/2>0\). The layer argument takes place in the full polynomial space, where the space of a fixed Taylor homogeneous degree really has the displayed ambient dimension, whether or not restricted to \(V\).

Sum over \(p\), compare to \(\dim V\) using injectivity, divide by \(r^n/n!\), and let \(r\to\infty\) at fixed \(q,n\). Since \(\sum m(p)=q^n\), this gives the explicit occupancy inequality
\[
s^n |K|\ge s\,q^n+\kappa_n\sum_{p\in K}(m(p)-M)_+.
\]
This is the first bound of (1). Set \(\Delta=|K|-q^n/M\), nonnegative because \(s^{n-1}<M\). The second bound follows from \(s^n\le2^n\) and
\[
\sum_p|m(p)-M|=2\sum_p(m(p)-M)_++M|K|-q^n .
\]
Adding one line in each horizontal direction changes the incidence sum by exactly \(q(1+q+\cdots+q^{n-2})=O_n(q^{n-1})\), proving the full-direction assertion for every arbitrary selection.

## 3. Nearly all directions admit only a single line

For every nonhorizontal direction with at least two distinct contained lines, choose two and independently select one of the two with equal probabilities. In the other directions select the unique line. Parallel distinct lines in one direction are disjoint. Hence at \(p\), the random incidence count has the law \(m(p)=b_p+\mathrm{Bin}(k_p,1/2)\), where \(k_p\) counts those two-line choices whose union passes through \(p\), and \(b_p\ge0\) is deterministic. For \(k_p\ge4M\), Jensen gives \(\mathbb E|m(p)-M|\ge k_p/2-M\ge k_p/4\). For \(1\le k_p<4M\), the largest atom of the binomial is at most \(1/2\) (by convolving the first fair coin with the remainder), hence \(\mathbb E|m(p)-M|\ge1/2\ge k_p/(8M)\). This bound also holds at \(k_p=0\). Taking the expectation of the second inequality of (1) therefore gives \(\sum_p k_p=O_n(\Delta)\). Each ambiguous direction contributes exactly \(2q\) to that sum, proving (2) for nonhorizontal directions. For a full Kakeya set, choose a linear hyperplane of horizontal directions so that at least half of all ambiguous directions are nonhorizontal; this exists since a uniform random hyperplane has the same probability, strictly above \(1/2\), to omit any fixed direction when \(q\ge2\). The already proved bound in that chart gives (2) for all directions.
