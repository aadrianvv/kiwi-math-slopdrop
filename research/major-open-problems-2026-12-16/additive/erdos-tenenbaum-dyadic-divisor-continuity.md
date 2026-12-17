# The limiting dyadic divisor ratio is continuous and strictly increasing

Research manuscript, 17 December 2026. Independent proof audit passed, including the exact smooth-part approximation in the cited formal source. Final priority checking remains separate.

## Statement and exact earlier question

For a positive integer \(n\), let \(\tau(n)\) be its number of divisors, and let \(\tau^+(n)\) be the number of bins \([2^j,2^{j+1})\), \(j\in\mathbb Z\), containing a divisor of \(n\). Let \(F\) be the limiting distribution function of \(\tau^+(n)/\tau(n)\) for uniform \(n\le x\), as \(x\to\infty\).

**Theorem.** \(F\) has no discontinuities. Its support is exactly \([0,1]\), and \(F\) is strictly increasing on \([0,1]\).

In particular, the natural density of \(\{n:\tau^+(n)/\tau(n)\le z\}\) exists at every \(z\). This is the continuity conjecture posed explicitly by Erdős on [p. 72 of his 1981 survey](https://www.renyi.hu/~p_erdos/1981-13.pdf#page=2); [Erdős–Tenenbaum, Ann. Inst. Fourier 31 (1981), 17–37, doi:10.5802/aif.815](https://www.numdam.org/article/AIF_1981__31_1_17_0.pdf#page=6), also anticipated a continuous increasing distribution there. Hall and Tenenbaum proved existence and the lower-tail estimate in *Divisors* (Cambridge Tracts 90, 1988, §4.6). [Tenenbaum, Erdős Centennial (2013), p. 7, eq. (15) and Theorem 1](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=7) records continuity at \(0\) and proves it at \(1\), leaving the general discontinuity question. This is not a new solution to the original (already negatively answered) Erdős problem #448, nor an assertion of a density with respect to Lebesgue measure. Its endpoint convention is immaterial: only the \(v_2(n)+1\) exact power-of-two divisors can change occupancies, and the difference in bin counts is at most \(2(v_2(n)+1)\). This is bounded in probability under uniform sampling, whereas \(\tau(n)\to\infty\) in density (use the asymptotically independent divisibility by any fixed finite set of primes, then let that set grow).

## 1. Product-law representation and gap estimates

Write \(a=\log 2\). For any finite integer \(m\) and \(w>0\), put
\[
U_w(m)=\bigcup_{d\mid m}[\log d,\log d+w],
\qquad Z_w(m)=\frac{|U_w(m)|}{w\tau(m)}.
\]
Let \((V_p)_p\) be independent with \(\mathbb P(V_p\ge k)=p^{-k}\) for \(k=0,1,\dots\), and write \(M_Y=\prod_{p\le Y}p^{V_p}\). For coprime \(A,B\), \(U_w(AB)\) is the union of the \(\tau(B)\) translates of \(U_w(A)\) by the logs of divisors of \(B\). Thus \(0<Z_w(AB)\le Z_w(A)\le1\), and \(Z_w^\infty=\lim_Y Z_w(M_Y)\) exists for every fixed \(w\).

We use exactly the smooth-part approximation in the existing distribution proof, not just its qualitative conclusion. In the notation of [Ali Uyar, *The Hall–Tenenbaum Upper Bound and Distribution Theorems for Dyadic Divisor Occupancy in Lean 4*, §2.2](https://aliuyar.dev/papers/math/hall-tenenbaum-erdos-448-lean4.pdf?v=bb3fc10e#page=4), and the accompanying [Lean proof, PR #70194](https://github.com/lefttosolve2/open-math-agents/blob/2eefaff2d7d5b6f94cfb45cd7b00525ccbf8adcb/proofs/Erdos448.erdos_448.variants.hall_tenenbaum_distribution.lean), the ordinary ratio is approximated in density by \(\operatorname{phaseMean}(\operatorname{smoothPart}_Y(n))\). More precisely, for each \(\epsilon,\delta>0\), one may choose arbitrarily large cutoffs \(Y\) on the scale sequence so that the limsup as \(x\to\infty\) of the probability of an error \(>\epsilon\) is \(\le\delta\). This is the combination of \(\texttt{all_collision_count}\), \(\texttt{collision_transfer}\), and \(\texttt{splitAverage_mixing}\): the first two compare the total count to the average smooth occupancy over rough-divisor phases, and the third replaces that average by the circle mean for each chosen fixed \(Y\).

That circle mean, normalized by \(\tau(m)\), is exactly \(Z_a(m)\). Indeed integrate the occupied-bin indicators for \(L+s\), where \(L=\{\log d:d\mid m\}\) and \(s\) is uniform on \([0,a)\). Bin \(j\) is occupied precisely when \(ja-s\in\bigcup_{\ell\in L}(\ell-a,\ell]\), up to a finite set of endpoints. The translated integration periods partition \(\mathbb R\), so the expected raw count is \(|U_a(m)|/a\). For fixed \(Y\), the valuations of uniform \(n\le x\) at \(p\le Y\) tend to the independent \(V_p\), by CRT after truncating at finitely many prime powers and then removing the truncation. For a test function bounded by \(1\) and \(1\)-Lipschitz, the approximation error in expectations has limsup at most \(\epsilon+2\delta\). Taking the chosen \(Y\to\infty\), dominated convergence of \(Z_a(M_Y)\) then identifies \(F\) as the law of \(Z_a^\infty\). Hall–Tenenbaum's lower-tail bound \(F(z)\ll z\log(2/z)\) at its continuity points implies
\[
\mathbb P(Z_a^\infty=0)=0. \tag{1}
\]

Here are two useful exact geometric bounds. If \(S=\{s_1<\cdots<s_m\}\), then
\[
\left|S+[0,w]\right|=w+\sum_{i=2}^{m}\min(w,s_i-s_{i-1}).
\]
Consequently if \(0<\delta\le w\),
\[
|S+[0,\delta]|\ \ge\ (\delta/w)|S+[0,w]|. \tag{2}
\]
Further, the normalized union length is **submultiplicative** on coprime inputs:
\[
Z_w(AB)\le Z_w(A)Z_w(B). \tag{3}
\]
To see this, order the logs \(s_i\) of divisors of \(B\) and put \(g_i=s_i-s_{i-1}\). When the \(i\)-th copy of \(U=U_w(A)\) is added, it overlaps the preceding copy by at least the length of the common intervals of width \((w-g_i)_+\) at matching log-divisor centers of \(A\). By (2) this is at least \((1-g_i/w)_+|U|\). Thus the additional length is at most \(\min(1,g_i/w)|U|\); summing gives \(|U_w(AB)|\le |U_w(A)||U_w(B)|/w\), proving (3).

## 2. A fixed-shift Maier–Tenenbaum lemma in the product model

**Lemma.** With probability one, for every \(t\in\mathbb R\), every \(\eta>0\), and every \(H\), there are two squarefree products \(u,v\) of primes \(p>H\) with \(V_p\ge1\) such that \(|\log(u/v)-t|<\eta\).

This is a fixed-width, arbitrary-center product-model version of the argument of [Maier–Tenenbaum, *On the set of divisors of an integer*, Invent. Math. 76 (1984), 121–128, Lemmas 3–5 and the following two-prime step](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/46612/222_2005_Article_BF01388495.pdf#page=4). We give the proof because the usual unshifted near-coincidence statement alone does not give the needed lemma.

Fix \(H,t,\eta\) and reduce to \(0<\eta\le1\). Write \(X_p=\mathbf1_{V_p\ge1}\), \(r_k=\exp(e^k)\), \(Q_k=\prod_{H<p\le r_k}p^{X_p}\), and \(J=\omega(Q_k)\). Let \(\mu_k\) be the uniform measure on the \(3^J\) distinct sums \(\sum_{p\mid Q_k}\epsilon_p\log p\), where \(\epsilon_p=-1,0,1\); these are exactly its log-divisor ratios. Its characteristic function is
\[
P_k(\theta)=\prod_{p\mid Q_k}(1+2\cos(\theta\log p))/3.
\]
Put \(L_k=|\operatorname{supp}(\mu_k)+(-\eta/2,\eta/2)|\).

Choose constants \(1/\log3<\alpha<\beta<1\). For a large fixed \(W>1\), put \(m_0=\lfloor\log W\rfloor\) and let \(G_k\) be the event that for every integer \(m_0\le m\le k\), at least \(\alpha m\) selected primes lie in \((\max(H,r_{k-m}),r_k]\). The mean of their number is
\[
k-\max(k-m,\log\log H,0)+O(1)
\]
(with \(\log\log H\) omitted for \(H<2\)); this follows from Mertens for primes, uniformly in the endpoints. Once \(m_0\) is sufficiently large, and \(k\) is sufficiently large in terms of the fixed \(H\), the mean is \(\ge\beta m\): if the lower endpoint is \(r_{k-m}\) it is \(m+O(1)\), and otherwise it is \(k-\log\log H+O(1)\ge\beta k\). Independent Bernoulli lower-tail bounds therefore yield
\[
\mathbb P(G_k^c)\ \le\ \sum_{m\ge m_0} e^{-c_\alpha m}=o_W(1), \tag{4}
\]
uniformly for sufficiently large \(k\) for each \(H\).

For a fixed \(T\ge1\) and \(e^{-k}W\le\theta\le T\), ignore the prime factors with \(\theta\log p\le1\), as their normalized squares are at most \(1\). For \(0<\theta\le1\), put \(m=\lfloor k+\log\theta\rfloor\); the counted interval of \(G_k\) lies inside the retained fast range, since \(e^{k-m}\ge1/\theta\). For \(\theta\ge1\) use \(m=k\) since \(r_0=e\). The fast factors on \(G_k\) contribute a deterministic factor \(\le 3^{-\alpha m}\) on writing each squared term as \(3^{-1}(1+2\cos)^2/3\). The expectation of the remaining product over all selected fast primes, without the \(G_k\) restriction, is
\[
\prod_{\substack{H<p\le r_k\\ \theta\log p>1}}
 \left(1+\frac{\frac43\cos(\theta\log p)+\frac23\cos(2\theta\log p)}p\right)\ \ll_T\ 1. \tag{5}
\]
To justify the bound, take logs using \(\log(1+y)\le y\); for \(j=1,2\), the corresponding prime sum differs by \(O_T(1)\) from \(\int_\ell^{r_k}\cos(j\theta\log u)\,du/(u\log u)\), where \(\ell=\max(2,H,e^{1/\theta})\). By partial summation, the prime number theorem with error \(O(u/\log^2 u)\) contributes \(O_T(1)\) because the derivative of \(\cos(j\theta\log u)/u\) is \(O_T(u^{-2})\). After changing variable \(v=\theta\log u\), the integral is uniformly bounded since \(v\ge1\). If the range is empty, both estimates are immediate.

As \(\alpha\log3>1\), integrating the resulting bound gives
\[
\mathbb E\!\left[\mathbf1_{G_k}\int_{e^{-k}W\le|\theta|\le T}|P_k(\theta)|^2\,d\theta\right]\ll_T e^{-k}. \tag{6}
\]
On \(0<\theta\le1\) this uses \((e^k\theta)^{-\alpha\log3}\), with the harmless factor from taking a floor; on \(1\le\theta\le T\) it uses \(3^{-\alpha k}\). On \(|\theta|<e^{-k}W\) the integral is always \(\le2We^{-k}\).

For completeness, smooth the interval indicator in the lower-bound step: let \(f=\mu_k*\mathbf1_{(-\eta/2,\eta/2)}\). Its integral is \(\eta\). Majorize the indicator by a constant times \((\sin(x/\eta)/(x/\eta))^2\). Its squared \(L^2\) norm is then at most \(C_\eta\int_{|\theta|\le T}|P_k(\theta)|^2\,d\theta\), by Plancherel, with \(T=\max(1,2/\eta)\); the majorant has bounded Fourier transform supported there. Cauchy–Schwarz on the support of \(f\) bounds \(L_k\) below by \(\eta^2/\|f\|_2^2\). Markov's inequality in (6) and (4) yield \(L_k\gg_\eta e^k/W\) with probability tending to \(1\) as \(W\to\infty\), uniformly for sufficiently large \(k\) for each \(H\). Also
\[
\mathbb E\log Q_k=\sum_{H<p\le r_k}\frac{\log p}{p}=O(e^k),
\qquad \mathbb E J\le k+O(1),\quad\operatorname{Var}J\le k+O(1).
\]
Hence for \(W=W(\eta)\) sufficiently large and all sufficiently large \(k\) for each \(H\), with probability at least \(1/2\) all of
\[
 L_k\ge c_\eta e^k/W,\qquad \log Q_k\le We^k,\qquad J\le2k \tag{7}
\]
hold. The bounds and \(W\) do not depend on \(H\) or \(t\).

Assume (7) and expose the fresh primes with \(2We^k<\log p<5We^k\). Let
\[
B_k=\big(t+\operatorname{supp}(\mu_k)+(-\eta/2,\eta/2)\big)\cap(0,2We^k).
\]
Before translation the set is symmetric and lies in \([-We^k-\eta/2,We^k+\eta/2]\); thus \(|B_k|\ge L_k/2-|t|\) for all sufficiently large \(k\). There are at most \(3^{2k}\) interval components. For each prime \(p\) with \(2We^k<\log p<3We^k\), impose \(\log q\in\log p+B_k\); then \(p<q\), and both primes are fresh. The weighted prime sum over such \(q\) is bounded below by \(c'_\eta/W^2\) uniformly in all preceding data satisfying (7). Indeed the main term is \(\int_{B_k}(\log p+s)^{-1}\,ds\ge |B_k|/(5We^k)\). Mertens for primes with error \(O_A((\log u)^{-A})\), a direct consequence of the prime number theorem with its classical error term, bounds the total error by \(O(3^{2k}e^{-4k})=o(1)\) (use \(A=4\), and endpoints cost negligibly). The sum of \(1/p\) in its prescribed band tends to \(\log(3/2)\).

Require that exactly these two fresh primes are selected. For distinct candidate pairs these events are disjoint, since they are indexed by \(p<q\). The probability for one pair is
\(\prod_{\mathrm{band}\ r}(1-1/r)\, (p-1)^{-1}(q-1)^{-1}\).
The common product is bounded below by a positive constant by Mertens, since the total harmonic prime weight in the broad band is bounded. Summing therefore gives a conditional success probability \(\ge b_\eta>0\), independent of \(H,t\) once \(k\) is large enough. A successful pair gives a log-ratio within \(\eta/2\) of \(t\): subtract the corresponding old log-ratio from \(\log q-\log p\). Its numerator and denominator are squarefree products of selected primes \(>H\).

It follows that for each fixed \(H\), the event \(E_H(t,\eta)\) of success using only primes \(>H\) has probability at least \(b_\eta/2\). The events decrease in \(H\); their intersection has positive probability and belongs to the tail sigma-algebra of the independent \(X_p\), so has probability one. Intersect over rational \(t\) and positive rational \(\eta\); density then gives the simultaneous real assertion. In particular this probability-one event is invariant under **every** finite reconfiguration of the \(V_p\).

## 3. Strict decrease after all exterior primes, and the antichain bound

Fix a realization with (1) and the event of Lemma 2. Positivity of \(Z_a^\infty\) is also invariant under all finite reconfigurations. Indeed, deleting the finitely many modified primes cannot decrease the limit, and then adding a finite product \(D\) retains at least one translate of the background union, giving a new limit at least the positive background limit divided by \(\tau(D)\). We may therefore apply the next argument to every such reconfiguration, simultaneously.

Fix \(p\). In the \(p\)-deleted environment there are two divisor logs whose difference is within \(a/2\) of \(\log p\) by Lemma 2, using primes strictly larger than \(p\). Let \(D\) be the product with the actual exponents of all other selected primes up to a cutoff including this finite witness. Then \(U_a(D)\) and \(U_a(D)+\log p\) share a fixed interval \(I\) of length \(0<\delta\le a\). If \(B\) denotes the product of any subsequent primes up to a moving cutoff in the same environment, these two translates for \(DB\) intersect in the set containing \(I+\{\log e:e\mid B\}\). By (2), its length is at least \(\delta\,\tau(B) Z_a(B)\). When changing the exponent at \(p\) from \(0\) to \(h\ge1\), the union of the \(h+1\) copies is thus bounded by their summed lengths minus this intersection (only the first two copies are used for that bound). Dividing by \(a(h+1)\tau(DB)\) gives
\[
 Z_a(p^h DB)\le Z_a(DB)
    -\frac{\delta}{a(h+1)\tau(D)}Z_a(B). \tag{8}
\]
As the moving cutoff increases, \(\lim Z_a(B)>0\) by the deletion comparison to (1). Thus (8) gives a **strict inequality of the infinite limit**. We do not merely infer it from finite strict inequalities, nor do we need strict comparisons between two positive exponents.

For \(p\ge2\) represent \(V_p=A_p B_p K_p\), with all draws independent: \(A_p\) is Bernoulli of bias \(2/p\), \(B_p\) is a fair bit, and \(K_p\) has the distribution of \(V_p\) conditioned on \(V_p>0\). This gives the prescribed product law. In a finite initial segment of the primes condition on all \(A_p,K_p\) there, and on all exterior valuations. The remaining active \(B_p\) with \(A_p=1\) are independent fair bits. For almost every such conditioning, there is a good realized pattern (by Fubini, almost every drawn pattern is good); the finite-reconfiguration invariance just proved then makes *every* bit pattern good. For every fixed \(z\), the level set \(\{Z_a^\infty=z\}\) in these active bits is an antichain: moving upward along any one active edge changes a zero exponent to a positive one and decreases the value strictly; iterate along a chain to compare any two comparable patterns. If \(N_Y=\sum_{p\le Y}A_p\), Sperner's theorem bounds its conditional probability by \(2^{-N_Y}\binom{N_Y}{\lfloor N_Y/2\rfloor}\). The independent selectors give \(N_Y\to\infty\) almost surely because \(\sum_p 2/p=\infty\), by Borel–Cantelli. Dominated convergence gives \(\mathbb P(Z_a^\infty=z)=0\), as required.

## 4. Full support (separate from the atomlessness argument)

This section uses §1, especially (1) and (3), but not the fixed-shift lemma or Sperner's theorem.

For each fixed width \(w>0\), \(Z_w^\infty>0\) almost surely: if \(w\ge a\), it is at least \((a/w)Z_a^\infty\) by containment of the unions, and if \(w\le a\), use (2). Write \(Z_w^{>Y}\) for the limit obtained using only the primes above \(Y\). By (3),
\[
1\ge Z_w^{>Y}\ge Z_w^\infty/Z_w(M_Y)\longrightarrow 1
\quad\text{almost surely}. \tag{9}
\]
Fix a finite integer \(D\). Put \(R=\log D+a\), the span of \(U_a(D)\). For a product \(B\) with only primes above \(Y\) (where \(Y\) includes all primes of \(D\)), order the logs of its divisors. Discard each log not first whose immediately preceding gap is \(<R\). Each such gap produces a loss \(\ge R\) in the \(2R\)-width gap formula relative to the sum of all separate intervals. The discarded fraction is \(\le2(1-Z_{2R}(B))\). The remaining logs are pairwise \(R\)-separated: for each retained log other than the first, any earlier retained log is at least as far below it as its immediately preceding log in the full order. The corresponding translates of \(U_a(D)\) have disjoint interiors. Thus for all such finite \(B\),
\[
Z_a(D)\big(1-2(1-Z_{2R}(B))\big)\ \le Z_a(DB)\le Z_a(D).
\]
Pass to the limits adding all primes above \(Y\) and then \(Y\to\infty\), using (9) at width \(2R\). The resulting limit for a forced prefix \(D\) tends to \(Z_a(D)\) in probability with respect to the independent exterior environment. For each \(Y\) the event \(M_Y=D\) has positive probability and is independent of that exterior. Consequently \(Z_a(D)\) is a point in the support of \(F\) for every finite \(D\).

These finite values are dense in \([0,1]\). Given the current \(D\), put \(U=U_a(D)\) and take distinct new primes \(p<q\) with \(\log p>\log D+a\). The copies of \(U\) at the outer shifts \(0,\log p+\log q\) are disjoint from the other copies, so, writing \(s=\log(q/p)\),
\[
\frac{Z_a(Dpq)}{Z_a(D)}
   =1-\frac{|U\cap(U+s)|}{4|U|}.
\]
The overlap is continuous in \(s\), equals \(|U|\) at \(s=0\), and vanishes at \(s=R\). The PNT gives arbitrarily large prime pairs with \(\log(q/p)\) arbitrarily close to any prescribed \(s\ge0\), using a short but fixed multiplicative interval around \(p e^s\) (to the right of \(p\) when \(s=0\)). Therefore any multiplier in \([3/4,1]\) can be approximated as closely as desired at each step. For \(u\in(0,1)\), choose a finite \(m\) with \(u^{1/m}>3/4\) and apply \(m\) such steps, starting from \(D=1\), to approximate \(u\). This proves density and hence full support. In combination with atomlessness, it gives strict increase on the closed interval.

## Priority boundary

A targeted check against the two 1981 passages, Hall–Tenenbaum's distribution theorem, Tenenbaum's 2013 survey and endpoint theorem, the November/December 2026 version of Uyar's formalization (which explicitly says continuity/discontinuity was not addressed), and recent divisor-propinquity literature found no proof of the interior statement. The fixed-shift estimate is explicitly a product-model adaptation of Maier–Tenenbaum's original technique; the distribution and lower-tail inputs are credited, not rediscovered. The main new steps are the propagated strict loss and active fair-bit antichain, and independently the normalized submultiplicativity and support argument. No estimate for a modulus of continuity, improved asymptotic at zero, or absolute continuity is asserted.
