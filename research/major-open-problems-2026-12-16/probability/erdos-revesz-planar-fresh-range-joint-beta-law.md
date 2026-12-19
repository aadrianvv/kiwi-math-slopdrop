# Erdős–Révész Q19: joint planar fresh-range laws and the past local-time profile

Research manuscript, 19 December 2026. The proof was independently checked within this campaign. This is the increment-count question, distinct from Question 20 (the next-new-site waiting time).

[Erdős and Révész, *Problems and results on random walks*, 1987, printed p. 64, Question 19](https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6) ask for the number of new points between times \(n\) and \(n+t_n\), \(t_n\to\infty\), distinguishing points new to the entire walk from those merely new within the window. We give the joint distributional profile for planar global novelty at all fixed logarithmic window exponents \(0<\theta<1\), and classify the scalar limit under actual expectation normalization at both endpoint regimes. We recall the classical mean as calibration. For subpolynomial windows we do not claim a finer nondegenerate count law when the expectation-normalized count collapses.

The range laws of [Dvoretzky–Erdős (1951)](https://digicoll.lib.berkeley.edu/record/112766/files/math_s2_article-25.pdf) give the within-window count. The same one-exponent beta marginal was already known for vacancy of deterministic origin-centered disks, by Auer–Révész (1990), stated as [Theorem A in Révész (1993)](https://acta.hu/download.phtml?id=2185#page=2). Here the test set is the actual future range of the same walk, independent of the reversed past but random and sparse, and we identify the joint exponent law, past local-time profiles and the coupling to the next-site wait. A second close analogue is [Gantert–Popov–Vachkovskaia, 2019, Theorem 1.2](https://arxiv.org/pdf/1804.00291#page=4), which gives a uniform limiting proportion of visited or vacant sites in suitable typical sets for the **infinite Doob-conditioned walk avoiding the origin**. Its uniform marginal happens to match our special exponent \(1/2\), but the walk, observation horizon, exponent dependence and joint law differ. The standard potential-kernel/Feynman–Kac and Gaussian determinant formulas below are not claimed new.

## 1. Result

Let \(S\) be the simple symmetric nearest-neighbor walk. For now \(d=2\). Put \(R_j=|\{S_0,\ldots,S_j\}|\) and
\[
 F_n(m)=R_{n+m}-R_n,\qquad
 Y_i=S_{n+i}-S_n,\qquad
 \mathcal Y_m=\{Y_0,\ldots,Y_m\}.
\]
Thus \(F_n(m)\) is count (i) in Q19. Count (ii) is \(|\mathcal Y_m|-1\); including the common initial vertex in the denominator below has no asymptotic effect. Set
\[
 L_n(x)=\sum_{i=0}^n\mathbf1_{\{S_{n-i}-S_n=x\}},
 \qquad
 \mu_{n,m}=\frac1{|\mathcal Y_m|}
       \sum_{x\in\mathcal Y_m}\delta_{\pi L_n(x)/\log n}.
\]
In particular \(\mu_{n,m}(\{0\})=F_n(m)/|\mathcal Y_m|\) exactly.

For any finite list of window sequences \(m_j=m_j(n)\) with \(\log m_j/\log n\to\theta_j\in(0,1)\), the random empirical measures and their vacancy atoms converge jointly in distribution. Let \(Z_s=(B_s+iB_s')/\sqrt 2\), with independent standard real Brownian motions. Conditional on \(Z\), the limiting measure for index \(j\) is the law of a compound Poisson variable with rate \(|Z_{1-\theta_j}|^2/\theta_j\) and exponential jumps of mean \(\theta_j\). Hence their vacancy atoms are exactly
\[
 U_{\theta_j}=\exp(-|Z_{1-\theta_j}|^2/\theta_j).
\tag{1}
\]
The full statement is valid also for the local-time measures at \(\theta_j=0\) when \(m_j\to\infty\): the measure is then \(\delta_{|Z_1|^2}\), and its finite-\(n\) vacancy atom tends to zero. At \(\theta_j=1\) the measure is \(\delta_0\) and the vacancy atom tends to one. The measure limit and the atom limit are asserted separately, not interchanged by a weak-continuity argument. Jointly with all these variables,
\[
 \left(\frac{\pi L_n(0)}{\log n},\frac{\log W_n}{\sqrt{\log n}}\right)
 \Longrightarrow (|Z_1|^2,|Z_1|),
 \qquad W_n=\inf\{m\ge1:F_n(m)>0\}.
\tag{1a}
\]
Here the same complex Brownian motion occurs in (1). The marginal waiting-time limit is from the existing Q20 package; the assertion here couples it with the Q19 counts.

For \(\theta\in(0,1)\), \(U_\theta\sim\operatorname{Beta}(\theta/(1-\theta),1)\). Jointly for any finite list of such exponents, the fixed-multiple window processes satisfy, after interpolation on every compact \(t\)-interval,
\[
 \left(\frac{\log m_j}{\pi m_j}\,F_n(\lfloor t m_j\rfloor)\right)_{j}
       \Longrightarrow (t U_{\theta_j})_{j}.
\tag{2}
\]
All positive moments at fixed times, including mixed moments, converge. The classical expectation calibration, valid in every relative growth regime \(m,n\to\infty\), is
\[
 \mathbb E F_n(m)\sim \frac{\pi m}{\log\max(m,n)}.
\tag{3}
\]
Consequently for \(\log m/\log n\to\theta\in(0,1)\), \(F_n(m)/\mathbb E F_n(m)\Rightarrow U_\theta/\theta\). At \(\theta\in[1,\infty]\) this ratio tends to one in probability. At \(\theta=0\) it instead tends to zero in probability, despite its mean being one. For \(d\ge3\), both Q19 counts, divided by \(m\), instead tend to the escape probability \(\gamma_d=P_0(T_0^+=\infty)\) in mean and probability, for every \(m\to\infty\), uniformly in \(n\).

## 2. Finite-site past local times

The reversed walk \(X_i=S_{n-i}-S_n\), \(0\le i\le n\), is an ordinary simple symmetric walk started at zero, independent of the entire future increment path \(Y\). It may be extended in law by independent steps. Kill it when it first leaves \(B(0,R)\), at \(\tau_R\), and count local time at indices strictly before killing. The standard planar potential kernel \(a\), \(a(0)=0\), satisfies \(a(x)=(2/\pi)\log|x|+O(1)\) for \(x\ne0\) and
\[
 G_R(x,y)=\mathbb E_x a(X_{\tau_R}-y)-a(x-y).
\tag{4}
\]
See [Lawler–Limic, *Random Walk: A Modern Introduction*, §§4.4 and 4.6](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=89). Uniformly for \(y=o(R)\), the boundary expectation in (4) is \((2/\pi)\log R+O(1)\), irrespective of \(x\in B(0,R)\).

We permit different tests on distinct deterministic sites \(y_1,\ldots,y_k\); test \(q_i\in(0,\infty)\) denotes the factor \(\exp(-q_i L(y_i)/\ell_n)\), where \(\ell_n=\log n/\pi\); \(q_i=\infty\) denotes the indicator of zero local time. Sites with \(q_i=0\) can be dropped. Let \(u(x)\) be the expected product for the killed walk from \(x\), equal to 1 outside the killing ball and 0 on the sites with hard vacancy tests. The one-step identity at soft sites is \(Pu-u=(e^{q_i/\ell_n}-1)u\); elsewhere off the tested sites it is harmonic. Thus \(1-u=\sum_i G_R(\,\cdot\,,y_i)w_i\), with \(w_i=(e^{q_i/\ell_n}-1)u(y_i)\) at soft sites and \(w_i=Pu(y_i)\) at hard sites. This follows by applying the killed Green inverse to \(1-u\), which is zero outside with finite support. With \(\widetilde w_i=\ell_n w_i\), \(M_{ij}=G_R(y_i,y_j)/\ell_n\), \(g_i=G_R(0,y_i)/\ell_n\), the hard and soft equations combine to give
\[
 u(0)=1-g^\mathsf{T}(M+Q_n)^{-1}\mathbf1,\qquad
 (Q_n)_{ii}=
 \begin{cases}
  [\,\ell_n(e^{q_i/\ell_n}-1)\,]^{-1},&q_i<\infty,\\
  0,&q_i=\infty.
 \end{cases}
\tag{5}
\]
The inverse in the regimes used below exists for all sufficiently large \(n\) by its positive-definite limit.

Suppose along a deterministic array of distinct sites that
\[
 \frac{\log (1\vee|y_i|)}{\log n}\to\theta_i/2,\qquad
 \frac{\log |y_i-y_j|}{\log n}\to\max(\theta_i,\theta_j)/2
 \quad(i\ne j),
 \qquad 0\le\theta_i<1
\tag{6}
\]
and disallow hard tests at zero exponents for the moment. The site \(y_i=0\) is explicitly allowed with \(\theta_i=0\) and a soft test. For \(R=n^{h/2}\) with \(h>\max\theta_i\), the limiting matrix and vector in (5) are \(D+C_h\) and \(r\), where
\[
 D_{ii}=\theta_i+q_i^{-1},\quad
 r_i=h-\theta_i,\quad (C_h)_{ij}=\min(r_i,r_j),
\tag{7}
\]
including the diagonal. All entries of \(D\) are positive. Formula (4) gives the diagonal \(h\) before \(Q_n\) is added and the off-diagonal \(h-\max(\theta_i,\theta_j)\); the vector is \(h-\theta_i\) since the starting point is zero. In order of increasing \(\theta_i\), the matrix \(C_h-\mathbf1 r^\mathsf{T}\) is strictly lower triangular (ties have zero differences). By the determinant lemma,
\[
 1-r^\mathsf{T}(D+C_h)^{-1}\mathbf1
   = \frac{\det D}{\det(D+C_h)}
   = \mathbb E\exp\!\left(-\sum_i
             \frac{|Z_{h-\theta_i}|^2}{\theta_i+q_i^{-1}}\right).
\tag{8}
\]
The last equality is the Gaussian integral for the covariance matrix \(C_h\) of each underlying real Brownian vector, with two real copies scaled by \(1/\sqrt2\); it is valid for repeated times by continuity, or by factoring \(C_h^{1/2}\).

To replace killing by deterministic time \(n\), sandwich using \(R_\pm=n^{1/2\pm\varepsilon}\) with \(1-2\varepsilon>\max\theta_i\). Products of all the tests decrease with the observation time. The outer killing product is a lower bound except on \(\{\tau_{R_+}\le n\}\); the inner killing product is an upper bound except on \(\{\tau_{R_-}>n\}\). The first error tends to zero by maximal Azuma, the second is \(O(R_-^2/n)\) by optional stopping of \(|X_i|^2-i\) at \(\tau_{R_-}\wedge t\), then monotone convergence. Let \(\varepsilon\downarrow0\) in (8). This proves the joint Laplace/vacancy limit for (6) at \(h=1\). The conclusion applies also if (6) holds in probability for a random array independent of \(X\): entry errors in (4) then converge in probability, the killing errors are independent of the array, and boundedness of the product permits taking expectations. Equivalently one may apply the deterministic argument along a further almost-sure convergent subsequence of the distance exponents.

## 3. Uniformly sampled future sites and identification of the random measures

For each factor in a mixed moment, sample independently and uniformly from its future range, conditional on the entire future path. This includes sampling with replacement if several factors use the same range. The sampled sites satisfy (6) in probability. Indeed the range law gives \(|\mathcal Y_{m_j}|\sim\pi m_j/\log m_j\) in probability, and maximal Azuma bounds the entire range by a ball of radius \(n^{\theta_j/2+\eta}\) with probability tending to one for any \(\eta>0\). For any pair, condition also on the sample from the smaller exponent. The chance a uniform sample from the larger exponent's range is inside distance \(n^{\max(\theta_i,\theta_j)/2-\eta}\) of it is at most \(C n^{\max(\theta_i,\theta_j)-2\eta}/|\mathcal Y_{m_j}|\) when \(j\) has the larger exponent. This tends to zero in probability, and the same count around zero gives the one-site exponent. At zero exponents use the deterministic upper bound \(m_j=n^{o(1)}\); repeated sites or the origin are negligible since \(|\mathcal Y_{m_j}|\to\infty\) in probability. This argument covers nested windows, repeated θ, and all fixed positive time multiples without claiming their ranges independent.

The left-hand side of (8) at \(h=1\) is therefore the limit of every mixed moment of the empirical tests \(\int e^{-q x}\,\mu_{n,m_j}(dx)\) and the vacancy atoms for positive exponents. The compound Poisson law with rate \(|Z_{1-\theta}|^2/\theta\) and jump mean \(\theta>0\) has conditional transform
\(\exp[-|Z_{1-\theta}|^2 q/(1+\theta q)]\); its conditional vacancy atom is \(e^{-|Z_{1-\theta}|^2/\theta}\). At \(\theta=0\) the transform is that of \(\delta_{|Z_1|^2}\). These are exactly the factors in (8). Polynomial density on the compact cube determines the joint laws of any finite list of tests. For the probability measures themselves, tightness follows from their uniformly bounded expected first moments: for each independent sampled point \(y\),
\[
 \mathbb E [ L_n(y)/\ell_n\mid y]
    \le \frac{1}{\ell_n}\sum_{i=0}^n\sup_xP(X_i=x)\le C
\]
by the ordinary lattice heat-kernel upper bound. For instance Markov's inequality places their random first moments in a bounded interval with arbitrarily high probability, and the set of laws with bounded first moment is tight and weakly closed. A countable dense family of positive Laplace tests separates the tight subsequential measures, proving the joint measure-and-atom assertion. The same proof gives convergence of these conditional mixed expectations in \(L^1\) given the entire future: the conditional bad-array probabilities vanish in \(L^1\), and the capacity error on good arrays tends uniformly to zero as the error tolerance and \(\varepsilon\) tend to zero. Thus the limiting random measure mechanism is asymptotically independent of any jointly convergent future-path observables in this precise conditional-test sense.

Include the deterministic site 0 with a finite Laplace parameter. Its row in \(C_h\) is \((h-\theta_i)_i\) and its diagonal entry in \(D\) is just \(q_0^{-1}\), so (8) identifies the additional coordinate \(|Z_1|^2\) jointly with the full empirical laws and vacancy marks. By the [Q20 wait/local-time equivalence, equation (3)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/erdos-revesz-next-new-site-ultrametric-joint-law.md), \(\log W_n/\sqrt{\log n}-\sqrt{\pi L_n(0)/\log n}\to0\) in probability. Equivalently its proof applies with the initial time included in the past; the printed Q20 convention omits \(S_0\) and its reverse has one fewer local-time index. This proves (1a), without requiring the actual wait to be independent of the window path.

For \(\theta>0\), (1) follows by the hard test. The square modulus of \(Z_s\) is exponential of mean \(s\), yielding the stated beta marginal. The ordinary range law at every fixed positive time multiple gives the finite-dimensional form of (2). The joint limit at fixed \(\theta_j\) is linear in \(t\) because all those tests use the same value of \(Z_{1-\theta_j}\). Monotonicity then gives uniform-process convergence after interpolation: the maximum oscillation across any small fixed mesh is bounded by the maximum change across neighboring mesh intervals; their joint limits are bounded by twice the mesh width. The interpolation jumps in scaled units are at most \(\log m_j/(\pi m_j)\to0\). To check moment convergence, \(F_n(m)\le|\mathcal Y_m|\). For the ordinary planar range, uniform moments of \(|\mathcal Y_m|\log(m)/m\) follow directly from the last-exit expansion: for \(k\) distinct ordered last exit times, enforce no return through the next listed time for each, or through \(m\) for the final one; conditioning backwards bounds the probability by the product of \(C/\log(\text{gap}+2)\). The gap bound is the one-site last-return decomposition and planar \(G(m)\asymp\log(m+2)\); summing each gap gives \(O(m/\log m)\). Higher integer factorial moments hence bound every fixed positive mixed moment at a higher order, giving uniform integrability.

## 4. Remaining logarithmic regimes and the exact mean

By reversing each first-visit prefix separately,
\[
 \mathbb E F_n(m)=\sum_{j=n+1}^{n+m}P_0(T_0^+>j).
\]
The classical tail \(P_0(T_0^+>j)\sim\pi/\log j\) follows for example from the one-site renewal identity and the planar local CLT. For \(H=n+m\), the upper end sets the lower bound \((1-o(1))\pi m/\log H\). For the upper bound delete terms with \(j<H^{1-\varepsilon}\); if there are any then \(n<H^{1-\varepsilon}\), so \(m\sim H\) and the total deleted portion, bounded trivially by \(H^{1-\varepsilon}\), is negligible. The remaining terms are each at most \((1+o(1))\pi/[(1-\varepsilon)\log H]\). Let \(\varepsilon\downarrow0\). Since \(\log(n+m)\sim\log\max(n,m)\), this proves (3). These are classical first-moment inputs, not novelty claims.

If \(\log m/\log n\to1\), a uniform sample \(y\) from \(\mathcal Y_m\) satisfies \(\log|y|/\log n\to1/2\) by the same count. Kill at \(R=n^{1/2+\varepsilon}\). On the good radius event the hit-before-exit probability is \(G_R(0,y)/G_R(y,y)\), at most \(2\varepsilon/(1+2\varepsilon)+o(1)\) in probability for the sampled \(y\). Further, the probability of exit before \(n\) is \(o(1)\). Letting \(\varepsilon\downarrow0\) proves the vacancy tends to one in mean and probability, so the measure tends weakly to \(\delta_0\). If the logarithmic ratio is \(>1\) (including infinity), eventually \(m\ge n^{1+\delta}\) for some \(\delta>0\), and the old range removes at most \(n+1=o(m/\log m)\) points. These regimes give the asserted ratio-to-mean limit by (3) and the ordinary range law. At a fixed \(\theta\in(0,1)\), that law similarly gives the ratio \(U_\theta/\theta\), since (3) corresponds to \(\mathbb E U_\theta=\theta\).

It remains to show collapse relative to the **actual expectation** when \(\theta_n=\log m/\log n\to0\). For any fixed \(\beta>0\), let \(k=\lfloor\beta\log n\rfloor\) and \(E_n=\{L_n(0)\ge k+1\}\), so the reversed walk has completed its first \(k\) independent ordinary origin excursions on \(E_n\). The complement has limiting probability \(P(|Z_1|^2\le\pi\beta)\), tending to zero as \(\beta\downarrow0\), by the one-site case of (1a). The exact one-excursion probability to visit \(y\ne0\) before returning to zero is \(1/(2a(y))\): the expected number of visits to \(y\) in the origin excursion is 1, by the symmetric killed Green identity \(G_{\{0\}^c}(x,y)=a(x)+a(y)-a(x-y)\) and averaging \(x\) over the first step; after the first visit it is \(G_{\{0\}^c}(y,y)=2a(y)\). These potential identities are also standard in [Lawler–Limic, §4.4](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=89). Uniformly for \(0<|y|\le m^{0.6}\), the chance of avoiding \(y\) in all first \(k\) excursions is at most \(\exp(-c\beta/\theta_n)\) for large \(m,n\). This is an **unconditional** excursion bound: if \(L_n(y)=0\) and \(E_n\) occurs, those first \(k\) excursions all missed \(y\). Independently sample \(y\) from the future range. With the probability tending to one event \(J_n=\{\max_{i\le m}|Y_i|\le m^{0.6}\}\), the preceding bound gives
\[
 \mathbb E[\mu_{n,m}(\{0\})\,\mathbf1_{E_n\cap J_n}]
 \le \exp(-c\beta/\theta_n).
\]
The site zero is never vacant. Markov's inequality after division by \(\theta_n\), followed by \(n\to\infty\) and \(\beta\downarrow0\), shows \(\mu_{n,m}(\{0\})/\theta_n\to0\) in probability. By the within-window range law and (3), this equals the claimed collapse for \(F_n(m)/\mathbb E F_n(m)\) up to a factor tending to one. The soft-test empirical-measure result at ratio zero was proved separately in §2–3, not inferred from this vacancy limit.

Finally, in \(d\ge3\), the future range intersects the reversed past in at most its intersection with an independent infinite range. The expected intersection is bounded by
\[
 C\sum_{i=0}^m \mathbb E(1+|Y_i|)^{2-d},
\]
using the standard point hitting estimate and summing over future visits instead of distinct sites. The lattice heat kernel gives \(\mathbb E(1+|Y_i|)^{2-d}\le C(i+1)^{-(d-2)/2}\): split at \(\sqrt{i+1}\) and use the uniform \(C(i+1)^{-d/2}\) kernel bound inside. Thus the loss is \(O(\sqrt m)\) for \(d=3\), \(O(\log m)\) for \(d=4\), \(O(1)\) for \(d\ge5\), uniformly in \(n\). The classical transient range law, with bounded ratio \(|\mathcal Y_m|/(m+1)\le1\), gives the stated leading coefficients.