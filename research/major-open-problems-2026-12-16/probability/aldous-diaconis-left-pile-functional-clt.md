# Joint functional CLT for the first fixed patience piles

Research manuscript, 18 December 2026. Exact scope: fixed number of leftmost piles, logarithmic time. The old stationary marginal representation and the scalar CLT prediction are credited below. This is not a new closed-form description of the full stationary law in Aldous's later posted problem.

## 1. Statement

Feed i.i.d. continuous uniform cards on (0,1) into ordinary patience sorting: each card is added to the first pile whose top exceeds the card, and starts a new rightmost pile if none exists. Let \(S_m(i)\) count cards in pile \(i\) after \(m\) cards (zero before that pile is created), \(S_m=(S_m(1),\ldots,S_m(k))\), and \(L_\ell\) be the LIS length of a uniform \(\ell\)-permutation, with \(L_0=0\). Put
\[
 c_i=\sum_{\ell\ge0}\Pr(L_\ell=i-1).
\]

**Theorem.** For each fixed \(k\ge1\) there is a strictly positive-definite \(k\times k\) matrix \(\Sigma\) such that
\[
 \left(\frac{S_{\lfloor n^u\rfloor}-c\,u\log n}{\sqrt{\log n}}\right)_{0\le u\le1}
 \ \Longrightarrow\ (B_\Sigma(u))_{0\le u\le1}
\tag{1}
\]
in the Skorohod \(J_1\) topology, where \(B_\Sigma\) is centered Brownian motion with cross-time covariance \(\min(u,v)\Sigma\). The covariance series (3) below converges exponentially. In particular
\[
 (\log n)^{-1}\operatorname{Cov}(S_n)\ \longrightarrow\ \Sigma .
\tag{2}
\]
The prefix process is also the process obtained by feeding the ranks of a uniform \(n\)-permutation; no independent sampling for different prefix lengths is implicit.

**Exact source scope.** Aldous and Diaconis, *Longest increasing subsequences: from patience sorting to the Baik–Deift–Johansson theorem* (1999), [printed p. 427, §5.2, Proposition 9](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf#page=15), give the same \(c_i\) and mean asymptotic, credit the first-pile record CLT, and state the scalar CLT and positive finite scalar variance asymptotic at every fixed \(i\) in Proposition 10, with the Harris-recurrence proof outlined. Their [unfinished 1993 notes, §4.1, printed pp. 36–38, (42), (44), Proposition 34](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=36) already contain the drift-jump transformation, Poisson/Gamma stationary marginal description, and scalar CLT claim, with explicit placeholders concerning the variance. Borodin–Olshanski's [space-like Poissonized Plancherel process](https://arxiv.org/abs/math-ph/0402064) is a more general diagram-valued framework for these rectangle shapes. Aldous's [February 2018 drift-jump problem](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html) asks for a fairly explicit stationary law, not a CLT. We use its known stationary process and prove an exponentially mixing joint invariance principle, with an explicit Green–Kubo description and no degenerate linear combination. Searches under fixed-pile sizes, patience-sorting pile fluctuations, and left Hammersley/drift-jump dynamics did not find this joint functional and full-rank conclusion. This is a provisional priority check, not a claim that the known scalar or stationary theory was open.

## 2. The stationary process and exponential memory loss

Let \(\mathcal N\) be a unit planar Poisson process on \(y,s>0\). At an original time \(s\), read its points in \(0<s'\le s\) in increasing time order and run patience sorting on the \(y\)-coordinates, using a finite cutoff in \(y\) at first. Low pile tops agree for all larger cutoffs: cards above a cutoff never destroy or change a top below the cutoff, and the rank of a card below the cutoff is computed by exactly the tops below it. Write \(Y_i(s)\) for the resulting \(i\)-th top without a cutoff. For every fixed \(s>0\) the first \(k\) tops exist almost surely, since \(k\) successive diagonal boxes in \([0,M]\times[0,s]\) each of area \(Ms/k^2\) give an increasing chain if all are occupied. This works simultaneously at all positive rational \(s\), hence at all \(s>0\) by persistence of existence. In unscaled \(y\)-coordinates each of the first \(k\) tops never increases once created. On compact positive time intervals only finitely many points can change the first \(k\) tops, by comparison with a finite cutoff at the start of the interval.

Set \(t=\log s\) and \(X_i(t)=e^tY_i(e^t)\). The points transformed by \((y,s)\mapsto(x,t)=(sy,\log s)\) form a unit-intensity Poisson rain \(\Pi\) on \(x>0,t\in\mathbb R\), by the Jacobian. A point \(x<X_k(t-)\) moves the first particle to its right to \(x\), and between such events \(\dot X_i=X_i\). Scaling \((y,s)\mapsto(e^{-h}y,e^h s)\) preserves \(\mathcal N\)'s law, so both the configuration and its jump process are stationary in \(t\).

Write \(\xi_j\) for the \(k\)-vector of indexed jump counts during \([j,j+1)\), \(j\in\mathbb Z\). At clock time zero, \(X_{i-1}\le x<X_i\) (with \(X_0=0\)) is equivalent, up to endpoints, to having LIS length \(i-1\) in the rectangle of area \(x\): patience sorting finds the minimal last card for each possible increasing length. Conditional on rectangle count \(\ell\), its induced permutation is uniform. Thus the stationary Poisson compensator and Tonelli's theorem give
\[
 \mathbb E\xi_{j,i}=\mathbb E(X_i-X_{i-1})
 =\int_0^\infty\sum_{\ell\ge0}e^{-x}\frac{x^\ell}{\ell!}\Pr(L_\ell=i-1)\,dx=c_i .
\]
In particular the mean is finite: the diagonal-box argument shows \(\Pr(X_k(0)>M)\le k e^{-M/k^2}\). In each unit block the top \(X_k\) stays below \(eX_k(j)\), since jumps decrease it. Conditional on its value at the start, the total count in the block is bounded by the number in a future deterministic-size rectangle of conditional Poisson mean \(eX_k(j)\). Consequently \(\|\xi_j\|_1\) has a positive exponential moment uniform in \(j\).

For \(L\ge1\), truncate the original rain by deleting points at physical times \(t\le j-L\), then perform the same construction for the \(j\)-th unit count \(\xi_j^{[L]}\). It is well-defined, since its pre-\(j\) interval has positive original time length and unbounded available \(y\). For any \(M>0\), compare the two restrictions of \(\mathcal N\) at time \(e^j\) to \(y\le Me^{-j}\). The probability of any deleted point there is at most \(Me^{-L}\). The retained rectangle has area \(M(1-e^{-L})\) and has a \(k\)-chain except on an event of probability \(\le k\exp[-M(1-e^{-L})/k^2]\). On their joint good event both first \(k\) states at \(j\) agree and hence have the same future evolution under the common rain. With \(M=L\) this proves
\[
  \Pr(\xi_j\ne \xi_j^{[L]})\le C_k e^{-c_k L}.
\]
All count blocks \(j\le-1\) are measurable from the rain before physical time 0. The coupled future \((\xi_j^{[j]})_{j\ge m}\) uses only rain after 0, and disagrees with the actual future on a set of probability at most \(C'_k e^{-c_k m}\). Replacing any future event by its coupled event in the joint probability and its marginal bounds the strong mixing coefficient by twice this error. Stationarity gives exponential strong mixing at every separation (an index offset of one is immaterial).

Take the Green–Kubo matrix
\[
 \Sigma=\sum_{j\in\mathbb Z}\mathbb E[(\xi_0-c)(\xi_j-c)^{\mathsf T}] .
\tag{3}
\]
Its entries decay exponentially. For instance \(\xi_j^{[j-1]}\) for \(j\ge2\) is independent of \(\xi_0\), and its fourth moment is bounded uniformly by the same top estimate with retained area \(\ge M(1-e^{-1})\). Hölder's inequality on the mismatch event bounds \(\|\xi_j-\xi_j^{[j-1]}\|_2\) exponentially, hence so does Cauchy–Schwarz for the covariance. Negative lags follow by transpose. In particular \(\operatorname{Cov}(\sum_{j=0}^{m-1}\xi_j)=m\Sigma+O_k(1)\). By [Doukhan–Massart–Rio 1994, Theorem 1 and its vector-valued remark](https://www.numdam.org/item/AIHPB_1994__30_1_63_0.pdf#page=6), these centered block sums have the functional Brownian limit with matrix (3): their tail quantile and inverse mixing coefficient are each \(O(1+\log(1/v))\), so the stated integral criterion is finite. For real-time counts \(J(t)\) on \((0,t]\), the intervening parts of blocks change the scaled process by at most the maximum of the \(O(m)\) unit counts divided by \(\sqrt m\), and the corresponding centering error is bounded. The maximum is \(O_P(\log(m+2))\) by the exponential moment, which proves the same functional limit for \(J(uT)\) as real \(T\to\infty\).

## 3. Why the covariance is strictly positive definite

Fix a nonzero \(a\in\mathbb R^k\) and an index \(i\) with \(a_i\ne0\). Choose separated open intervals \(I_1<\cdots<I_k\) strictly between \(b>0\) and \(M<\infty\). The stationary event \(X_\ell(j)\in I_\ell\) for every \(\ell\) has positive probability: at time zero, prescribe one point in each of \(k\) temporally ordered boxes with those spatial intervals and no other points in \([0,M]\times[0,1]\). This prescribes the first \(k\) tops independently of large-coordinate points.

In a unit block beginning at integer \(j\), use the local coordinate \(z=e^{-(t-j)}x\), so the tops do not move between jumps and the intensity is \(e^{t-j}\,dz\,dt\). In an early subinterval choose a small optional box with \(z\) strictly between \(I_{i-1}\) and \(I_i\) (between \(b\) and \(I_1\) if \(i=1\)). Later in the block choose \(k\) reset boxes, temporally ordered, in strictly increasing disjoint \(z\)-intervals below \(b\). The **reset event** is that there is one point per reset box and no other points below \(z=M\) outside the optional box. All these prescriptions have positive probabilities independent of the earlier rain. If the starting tops lie in the prescribed intervals and the optional box contains zero or one point, that point, if present, changes only pile \(i\), remains above \(b\), and is followed by exactly one jump of each pile \(1,\ldots,k\) in order. Ends of the first \(k\) trajectories are determined by the reset points, independent of both the optional flag and its location. Points above \(M\) are irrelevant on such a block, since \(z\) never increases.

Observe a sequence of \(m\) blocks. Initially reveal the first \(k\) tops. In each block reveal the rain outside the optional box and the event that its Poisson count is at most one. If the starting condition, reset event, and this count condition all hold, call the block successful and leave its optional flag and location unrevealed; otherwise reveal them fully. The starting state for the next block is always determined by this transcript, from all points on a failure and just the reset points on a success. Given the transcript, the unrevealed flags at successes are independent Bernoulli variables of parameter \(q=\mu/(1+\mu)\), where \(\mu>0\) is the optional box intensity. Indeed one may pre-generate independent exterior rains, optional categories (at most one or larger), and conditional Poisson contents per block; each decision whether to reveal the latter uses only previous transcripts and current exterior/category. Not revealing the value on a success cannot affect any later revealed item, because the state at that block's end is a function of the revealed reset points.

Thus conditional on the transcript \(a\cdot\sum_{j=0}^{m-1}\xi_j\) has variance \(a_i^2 q(1-q)\) times the number of successful blocks. Each block has the same strictly positive probability \(p\) of success by stationarity and independence of its rain from its starting state. Taking expectations yields \(\operatorname{Var}(a\cdot\sum\xi_j)\ge m p q(1-q)a_i^2\). Dividing by \(m\) and applying (3) proves \(a^{\mathsf T}\Sigma a>0\).

## 4. Uniform de-Poissonization and actual covariance asymptotics

Restrict \(\mathcal N\) to \(0<y<1\), with successive times \(T_m\). The corresponding patience piles have the law \(S_m\) simultaneously for all \(m\): the arrivals have rate one and independent uniform marks. In successive unit intervals of original time, a fixed collection of \(k\) increasing boxes in this strip has all boxes occupied with a fixed positive probability, independently across those intervals. Hence there is an integer time \(s_*\ge1\) with an exponentially decaying tail by which the strip has produced a \(k\)-chain. From then on, the two processes have identical first \(k\) tops and jump indices, by cutoff consistency. The comparison
\[
 \sup_{m\ge1}\big\|S_m-J((\log T_m)_+)\big\|_1 \le D
\tag{4}
\]
holds with a random \(D\) of every finite moment. To see the moment assertion, the strip count up to \(s_*\) has exponential tails by bounding \(\Pr(N(s_*)>x)\) by \(\Pr(s_*>x/2)+\Pr(N(x/2)>x)\); no independence is needed. The full count up to clock time \(\log s_*\) has every finite moment by Minkowski and \(\|\|\xi_j\|_1 1_{\{s_*\ge e^j\}}\|_p\le \|\|\xi_j\|_1\|_{2p}\Pr(s_*\ge e^j)^{1/(2p)}\) for \(j\ge0\). Any endpoint convention adds at most one count. These bounds prove (4), including original arrivals with \(T_m<1\).

Also \(K=\sup_{m\ge1}|\log T_m-\log m|\) has exponential tails. For \(r>2\), gamma/exponential Chernoff estimates give, respectively, \(\Pr(T_m<m e^{-r})\le e^{m(1-r)}\) and \(\Pr(T_m>m e^r)\le (2e^{-e^r/2})^m\); sum over \(m\). In particular randomized and deterministic clocks differ by at most \(K+\log 2\) uniformly at \(m=\lfloor n^u\rfloor\), because \(|\log\lfloor n^u\rfloor-u\log n|\le\log 2\). On \(K\le K_0\), all clock errors in counts are bounded by \(K_0+O(1)\) multiples of the largest unit count among \(O(\log n+K_0)\) consecutive blocks. That maximum is \(O_P(\log(2+\log n))\). Letting \(K_0\to\infty\) after \(n\) shows that (4) and this clock change are jointly negligible in the uniform norm after dividing by \(\sqrt{\log n}\). This proves (1).

At a single deterministic \(m\), the stronger \(\|S_m-J(\log m)\|_{L^2}=O_k(1)\) follows from the same estimates without taking a global block maximum. On \(\ell\le K<\ell+1\), cover \([(\log m-\ell-1)_+,\log m+\ell+1]\) by \(O(\ell+1)\) deterministic unit blocks. Their total has \(L^4\)-norm \(O_k(\ell+1)\); restricting to \(K\ge\ell\) multiplies the \(L^2\) bound by \(\Pr(K\ge\ell)^{1/4}\). The sum over \(\ell\ge0\) is finite, uniformly in \(m\), and (4) contributes \(O_k(1)\). The remainder between \(J(\log m)\) and its complete unit-block sum is likewise \(O_k(1)\) in \(L^2\). The covariance of that block sum is \((\log m)\Sigma+O_k(1)\), and changing by a vector of bounded \(L^2\) changes each covariance entry by \(O_k(\sqrt{1+\log m})\). This proves (2) without deducing moment convergence from the functional limit.
