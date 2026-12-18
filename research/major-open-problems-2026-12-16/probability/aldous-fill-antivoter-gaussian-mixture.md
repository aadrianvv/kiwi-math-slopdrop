# A Gaussian-mixture limit in Aldous–Fill’s almost-bipartite antivoter example

Research draft, 18 December 2026. This is a stationary joint limit and an exact threshold within one graph family, not a general anticoncentration or process-level theorem.

Start with \(K_{m,m}\) on two classes of \(m\) vertices and add an arbitrary simple \(k\)-regular graph in each class, where the two graphs need not be isomorphic. The result is \((m+k)\)-regular. For fixed \(k\ge1\), consider stationary antivoter spins \(\eta_v\in\{-1,1\}\), and let \(S_m=\sum_v\eta_v\). Reverse the spins in the second class and let \(A_m,B_m\) be the respective counts of plus spins in the resulting two classes. Put
\[
 U_m=\frac{A_m+B_m}{2m},\qquad D_m=\frac{A_m-B_m}{\sqrt m}.
\]

**Theorem.** For every fixed \(k\ge1\) along admissible \(m\to\infty\),
\[
 (U_m,D_m)\ \Longrightarrow\
 \bigl(U,\sqrt{U(1-U)}Z\bigr),\qquad
 U\sim{\rm Beta}(2k,2k),\quad Z\sim\mathcal N(0,1),\quad U\perp Z.
 \tag{1}
\]
Since \(S_m=2\sqrt m D_m\) and \(\mathbb E S_m=0\), moreover
\[
 \frac{\operatorname{Var}S_m}{2m}\longrightarrow\frac{2k}{4k+1}.
 \tag{2}
\]
In particular the variance is linear but the standardized limit is not normal. The graph in Aldous–Fill Example 14.27 uses \(k=2\) and two cycles, so the mixing law is \({\rm Beta}(4,4)\), and (2) gives \(4/9\).

More generally let \(1\le k=k_m\le m-1\) vary, respecting existence of the two regular graphs. Within this family the standardized sum converges to the standard normal **if and only if** \(k_m\to\infty\). In that case \(\operatorname{Var}S_m/(2m)\to1/2\). Statements are valid for every stationary spin law.

## 1. Exact one-step moments

After reversing the spins in the second class, an across-class update copies its neighbor and an internal update takes the opposite of its neighbor. Write \(A,B\) for the two counts in a configuration, \(a=A/m,\ b=B/m,\ u=(a+b)/2,\ d=(A-B)/\sqrt m\). Denote \(T=A+B,\ J=A-B\), and set
\[
 p=m/(m+k),\qquad q=k/(m+k).
\]
One update first chooses the updated vertex uniformly, then a uniform neighbor. The probability of a cross update is \(p\). In class one the cross-update probabilities of a plus and minus unit increment are \((p/2)(1-a)b\) and \((p/2)a(1-b)\). In class two they are the same pair in reverse order. The cross contribution to the first moment of \(\Delta T\) is thus zero and to that of \(\Delta J\) is \(p(b-a)\).

For internal updates in class one, conditional on selecting that class and an internal edge, each endpoint is uniform there by \(k\)-regularity. In plus-indicator notation the increment equals \(1-X_{\rm neighbor}-X_{\rm source}\), so its mean is \(1-2a\); its contribution to \(\mathbb E\Delta A\) is \((q/2)(1-2a)\). Similarly the internal contribution to \(\mathbb E\Delta B\) is \((q/2)(1-2b)\). Hence, conditional on the configuration,
\[
 \mathbb E\Delta T=q(1-2u),\qquad
 \mathbb E\Delta J=-J/m.                                       \tag{3}
\]
Each nonzero update changes just one count, by one, so \((\Delta T)^2=(\Delta J)^2\le1\). The cross-update calculation gives
\[
 s_m:=\mathbb E(\Delta J)^2
   =p\left(2u(1-u)+\frac{(a-b)^2}{2}\right)+e_m,\qquad 0\le e_m\le q.
 \tag{4}
\]
All moments in (3)–(4) are conditional on the full spin configuration; no Markov property of the pair of counts is assumed.

Stationarity and (3) give \(\mathbb E J=0\) and
\[
 2\mathbb E D_m^2=\mathbb E s_m\le1,\qquad
 \mathbb E(a-b)^2\le 1/(2m).                                   \tag{5}
\]
In particular the joint laws are tight. Stationarity also gives the useful uniform bound
\[
 \mathbb E(U_m-1/2)^2
   =\frac{m}{2q}\mathbb E(\Delta U_m)^2
   \le \frac{1}{8mq}.                                         \tag{6}
\]
Indeed \(\Delta U_m=\Delta T/(2m)\) and its drift is \(-q(U_m-1/2)/m\).

## 2. The slow Beta coordinate

For a polynomial \(h\) on \([0,1]\), apply stationarity to \(h(U_m)\), Taylor expand in \(\Delta U_m=\Delta T/(2m)\), and multiply by \(m^2\). The cubic remainder is \(O_h(1/m)\). For fixed \(k\), \(mq\to k\) and \(p\to1\); (4)–(5) turn the second moment into \(2u(1-u)\) in \(L^1\). Every subsequential \(U\)-limit satisfies
\[
 \mathbb E\left[\frac{k}{2}(1-2U)h'(U)
              +\frac14 U(1-U)h''(U)\right]=0 .
\]
Taking \(h(u)=u^j\) for \(j\ge1\) gives the moment ratio
\(\mathbb E U^j/\mathbb E U^{j-1}=(2k+j-1)/(4k+j-1)\), with initial moment 1. These are the \({\rm Beta}(2k,2k)\) moments, and polynomial density on the compact interval proves uniqueness.

## 3. The fast coordinate conditionally on the slow one

The following argument needs only \(q\to0\) and existence of a marginal limit for \(U_m\). Let \((U,D)\) be a joint subsequential limit. Test stationarity against \(h(U_m)f(D_m)\), \(h\) any polynomial on \([0,1]\), \(f(x)=e^{itx}\) for any fixed real \(t\), and multiply by \(m\). The first-order \(U_m\) term is \(O_h(q)\) by (3). Its second-order remainder is \(O_h(m^{-1})\). The change of both factors has expectation in absolute value \(O_{h,t}(m^{-1/2})\) after scaling, by the deterministic bounds on both increments. The cubic remainder in the \(D_m\) expansion is likewise \(O_t(m^{-1/2})\). Its first-order term uses \(m\mathbb E\Delta D_m=-D_m\), and the quadratic term uses \(m\mathbb E(\Delta D_m)^2=s_m\). By (4)–(5), \(s_m-2U_m(1-U_m)\to0\) in \(L^1\). The linear-growth term with \(D_m\) passes to the limit by the uniform second moment (5). Consequently
\[
 \mathbb E\!\left[h(U)\bigl(-D f'(D)+U(1-U)f''(D)\bigr)\right]=0.
 \tag{7}
\]
For each rational \(t\), polynomial density identifies the conditional expectation given \(U\) in (7) as zero almost surely. Choose a common full-measure set for all rational \(t\) on which \(\mathbb E(|D|\mid U)<\infty\); the latter follows from (5) and Fatou for the limit. Dominated convergence then extends the identity to every real \(t\) for each such conditional law. If \(\phi_u(t)=\mathbb E(e^{itD}\mid U=u)\), (7) is
\[
 -t\phi_u'(t)-u(1-u)t^2\phi_u(t)=0.
\]
On both sides of zero this determines \(\phi_u(t)=\exp[-u(1-u)t^2/2]\) by the continuous normalization \(\phi_u(0)=1\), including the degenerate endpoint interpretation. Thus the conditional law of \(D\) is the asserted centered Gaussian. With §2 this identifies every subsequential limit and proves (1), without a claim about temporal processes.

## 4. The nonnormal limit and the fourth-moment obstruction

Since \(\operatorname{Var}S_m/(2m)=2\mathbb ED_m^2=\mathbb E s_m\), (4), (5) and the marginal limit give (2) directly, without needing convergence of unbounded second moments from weak convergence. The standardized limit is
\[
 Z\sqrt{\frac{U(1-U)}{\mathbb E[U(1-U)]}},
\]
whose fourth moment is strictly greater than \(3\), by nonconstancy of \(U(1-U)\).

In the notation of [Rinott–Rotar §2.4](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/antivoter.pdf#page=18), the normalized oriented-edge noise \(Q/(2m(m+k))\) differs from \(-p(2a-1)(2b-1)\) by at most \(q\): on each crossing pair the sign gauge changes the product by a minus. For fixed \(k\) this noise converges in distribution to \(-(2U-1)^2\); all its moments converge because it is bounded. Its limiting variance is strictly positive. Thus the conditional-variance obstruction in their normal comparison genuinely occurs even with \(\operatorname{Var}S_m\asymp m\). These examples are also ordinary spectral expanders: the normalized walk eigenvalues besides its two constant-on-class modes are at most \(k/(m+k)\), and its class-difference eigenvalue is \((k-m)/(m+k)\). Therefore the usual one-sided spectral gap stays bounded below while the bottom gap tends to zero.

## 5. Exact threshold for varying internal degree

If \(k_m\to\infty\) and \(k_m/m\to0\), then \(mq\to\infty\) so (6) gives \(U_m\to1/2\) in probability. The same proof of (7) with \(q\to0\) gives \(D_m\Rightarrow\mathcal N(0,1/4)\), and (4)–(5) give the variance limit \(1/2\).

If \(k_m/m\) stays bounded below by a positive constant, the normalized walk has bottom gap
\[
 \epsilon=1+\lambda_{\min}(P)\ge
 \frac{\min(m,2k_m)}{m+k_m}.
\]
Indeed, the two constant-on-class vectors give eigenvalues \(1,(k_m-m)/(m+k_m)\); the complementary subspace has adjacency equal to the two separate regular adjacencies, with operator norm at most \(k_m\) before normalization. The [bottom-spectral-gap antivoter CLT](aldous-fill-antivoter-spectral-central-limit.md) now gives normality of the standardized sum. For the variance limit, the two-coordinate killed walk on distinct pairs has \((I+R_2)C=-g_2\) for stationary spin correlations, as in the pair recurrence, with \(g_2(x,y)=P(x,y)\) the one-step diagonal-entry probability. Its inverse has norm at most \(1/\epsilon\) in uniform product measure by the same compression argument. For a uniform oriented edge the density norm in that space is \(\sqrt{2m/(m+k_m)}\le\sqrt2\), so its mean correlation has absolute value at most \(\sqrt2/(\epsilon(m+k_m))=o(1)\). The one-step variance identity for the spin sum then gives \(\operatorname{Var}S_m/(2m)=(1+\text{mean edge correlation})/2\to1/2\).

Every subsequence with \(k_m\to\infty\) has a further subsequence with \(k_m/m\) converging to some point of \([0,1]\); the two cases just proved give the same standardized limit and variance limit. Conversely, if \(k_m\) does not tend to infinity, there is a fixed positive \(k\) along a subsequence, and (1)–(2) give a non-Gaussian standardized limit there. This proves the claimed exact threshold. The excluded \(k=0\) case is the exactly bipartite graph with a degenerate stationary sum.

## Sources and scope

[Aldous–Fill, §14.4.2, Example 14.27](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html), dated March 1994, gives the graph for two cycles and the limiting pair correlations \(\pm1/9\) there; it does not state the mixture law. For the relation with their immediately preceding sufficient-conditions question, [Rinott–Rotar (1997), Theorem 1.3 and §2.4](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/antivoter.pdf#page=18) already give the conditional-variance criterion, with their separate examples. The search for this specific mixture and sharp family threshold did not find a matching statement in those primary sources, targeted follow-up searches, or exact GitHub code searches in the two comparison repositories. The [Huber–Reinert approximation chapter (2004)](https://doi.org/10.1214/lnms/1196283801) was identified but its full text was unavailable to this check. No claim of exhaustive priority.
