# Zero time constant arbitrarily far below the Poisson–Boolean percolation threshold

[Gouéré–Marchand, *Continuous first-passage percolation and continuous greedy paths model: linear growth* (2008), §1.1, p. 5 of the PDF](https://arxiv.org/pdf/0707.1395#page=5) ask whether the \(d+1\) moment of the original radius law forces a positive fraction of the length of long paths to remain outside their static speedup field; its radius measure is \(\alpha r\,\mu(dr)\). [Gouéré's 2015 survey §2.1.4, printed p. 178](https://doi.org/10.1051/proc/201551010), [direct PDF p. 4](https://pdfs.semanticscholar.org/8f7a/d0848d797ba208d5a261b5285570e7edf6bd.pdf#page=4), explicitly asks whether the static first-passage threshold \(\lambda_\mu\) equals the geometric percolation threshold \(\lambda_c\) assuming the ordinary finite \(d\)-th moment of the Boolean radii. The answer to both static questions is negative, even with arbitrarily small occupied density. This applies to every dimension \(d\ge2\).

[Gouéré–Théret (2017), Theorem 2](https://arxiv.org/pdf/1610.05901#page=5) proves positivity below the annular threshold under the stronger greedy-tail hypothesis \(\int_0^\infty \nu([r,\infty))^{1/d}dr<\infty\). Our example shows that a mere \(d\)-th moment cannot replace it, even in the strongly subcritical phase. [Basdevant–Gouéré–Théret (2025), Theorem 2 for the Euclidean norm](https://arxiv.org/pdf/2402.07509#page=3) identifies the exponent \(2/(d+1)\) of the gain for a single monodisperse layer at small volume fraction. Our argument uses an elementary one-ball construction giving that exponent and transfers the saving *multiplicatively over an arbitrary independent isotropic background*. Summable volume fractions with a divergent sum of the fractional-power gains give the counterexample. No assertion is made for the dynamic infection speed of Deijfen's model; the static speedup comparison does not imply the corresponding dynamic counterexample.

## 1. Statement

Let \(\xi\) be a Poisson process on \(\mathbb R^d\times(0,\infty)\) of intensity \(dc\,\nu(dr)\), where \(\nu\) is a finite measure. Its Boolean union is \(\Sigma_\nu=\bigcup_{(c,r)\in\xi} B(c,r)\). A polygonal path is charged its Euclidean length outside \(\Sigma_\nu\), counted along its segments, and no length inside. Write \(T_\nu(x,y)\) for the infimum charge (it suffices to approximate intermediate vertices by rational points, since the cost for an open Boolean union is upper semicontinuous in the vertices by reverse Fatou). Write \(m(\nu)\in[0,1]\) for its isotropic time constant, so by the standard subadditive theorem
\[
  \frac{T_\nu(0,t e_1)}{t}\longrightarrow m(\nu)\quad\text{a.s. and in }L^1,
  \qquad
  m(\nu)=\inf_{L>0}\frac{\mathbb E T_\nu(0,L e_1)}{L}.                   \tag{1}
\]
The shape theorem in [Gouéré–Théret, Theorem 1](https://arxiv.org/pdf/1610.05901#page=4) is more than needed. Stationarity gives the expectation subadditivity at any fixed real step \(L\), and \(0\le T_\nu(x,y)\le |x-y|\), so the real-scale and uniform-in-direction statement for expectations also follows from subadditivity and isotropy. We allow \(\nu=0\) with \(m(0)=1\).

For every \(\eta>0\) there is a nonzero, countably supported measure \(\nu_*\) on \([1,\infty)\) with
\[
                \int r^d\,\nu_*(dr)<\eta,\qquad
                m(t\nu_*)=0\quad\text{for every }t>0.                  \tag{2}
\]
The size of \(\eta\) can be chosen so that for \(0<t\le1\) the covered set is strongly subcritical:
\[
    \mathbb P\{S(0,r)\text{ is connected to }S(0,2r)
                   \text{ by a path in }\Sigma_{t\nu_*}\}
                   \longrightarrow0.                                \tag{3}
\]
In particular the radius probability law \(F=\nu_*/\nu_*((0,\infty))\) has finite \(d\)-th moment but
\[
              \lambda_\mu(F)=0<\widehat\lambda_c(F)\le \lambda_c(F),
\]
where \(\widehat\lambda_c\) is the annular threshold of Gouéré–Théret and \(\lambda_c\) is the usual percolation threshold. The occupied fraction at \(t=1\) is \(1-\exp(-v_d\int r^d\nu_*(dr))\), as small as desired.

## 2. A separated layer decreases the old time constant multiplicatively

Let \(\nu\) be the old measure and take an independent Poisson layer of balls with common radius \(R\) and center intensity \(\epsilon R^{-d}\), where \(0<\epsilon\le \epsilon_0(d)\). Set
\[
 \beta=\frac{2}{d+1},\qquad L=R\epsilon^{-\beta},\qquad W=\frac14\sqrt{RL}.
\]
Assume \(\epsilon_0\) small enough that \(L\ge6R\). In the block from \(0\) to \(Le_1\) look for a new-ball center \(z=(x,z_\perp)\) in the cylinder \(L/3\le x\le2L/3,\ |z_\perp|\le W\). Its expected center count is
\[
      \epsilon R^{-d}\,(L/3)v_{d-1}W^{d-1}
            =v_{d-1}4^{-(d-1)}/3 .
\]
Thus the success probability \(p_d\in(0,1)\) depends only on dimension. On success choose, for instance, the lexicographically first center in its finite cylinder. Define \(z_-=z-(R/2)e_1,z_+=z+(R/2)e_1\). These lie in the open new ball and the segment between them is free. Both longitudinal connector lengths \(a=x-R/2\) and \(b=L-x-R/2\) are at least \(L/4\). The combined Euclidean length of the connectors satisfies
\[
 \begin{split}
 |z_-|+|Le_1-z_+|
 &\le a+b+|z_\perp|^2\!\left(\frac1{2a}+\frac1{2b}\right)\\
 &\le L-R+4W^2/L\ \le L-3R/4.                                        \tag{4}
 \end{split}
\]

If \(m(\nu)=0\), the new time constant is already zero by monotonicity. Otherwise, fix \(\epsilon\), take \(\theta=p_d R/(4L)=p_d\epsilon^\beta/4\), and choose \(R\) large enough, depending on \(\nu,\epsilon\), that for every pair of endpoints with separation at least \(L/4\) the old expected passage cost is at most \((1+\theta)m(\nu)\) times its separation. This is exactly (1) and the isotropic stationarity of the old field; \(\theta\) is fixed during this choice of \(R\). Conditional on the entire new layer, the endpoints are fixed and the old field has its original law. Hence on success the old connector expected costs are bounded by \((1+\theta)m(\nu)(L-3R/4)\). The combined metric admits the concatenation of the two old connector infima and the free segment: choose approximating finite polygons and let their extra cost tend to zero; if repetition of vertices is disallowed, erasing a repeated-vertex segment cannot increase the cost. On failure use the old expected cost at most \((1+\theta)m(\nu)L\). We do not require the two old connector costs to be independent. Averaging and using the single-block upper bound of (1) gives
\[
 \begin{split}
 m(\nu+\epsilon R^{-d}\delta_R)
 &\le m(\nu)(1+\theta)(1-3p_d R/(4L))\\
 &\le m(\nu)\big(1-(p_d/2)\epsilon^\beta\big).                        \tag{5}
 \end{split}
\]

## 3. Summable volumes, nonsummable improvement, and precise source scope

Choose \(\epsilon_j=c\,j^{-(d+1)/2}\) with \(c>0\) so small that \(\sum_j\epsilon_j<\eta\) and all are below \(\epsilon_0\). Thus \(\sum_j\epsilon_j<\infty\) but \(\sum_j\epsilon_j^\beta=\infty\). Choose \(R_j\ge1\) recursively, each larger than twice the previous one, and use
\[
       \nu_j=\sum_{i\le j}\epsilon_i R_i^{-d}\delta_{R_i},
       \qquad \nu_*=\sum_{j\ge1}\epsilon_j R_j^{-d}\delta_{R_j}.
\]
At step \(j\), choose \(R_j\) large enough that (5) holds for each of the finitely many old measures \(k^{-1}\nu_{j-1}\), with new activity \(k^{-1}\epsilon_j\), \(1\le k\le j\). For any fixed integer \(k\), for all \(j\ge k\),
\[
 m(k^{-1}\nu_j)\le m(k^{-1}\nu_{j-1})
       \big(1-(p_d/2)k^{-\beta}\epsilon_j^\beta\big).
\]
The product tends to zero, so by comparison \(m(k^{-1}\nu_*)=0\); monotonicity in intensity proves all of (2). The measure and its \(d\)-th moment are finite by \(R_j\ge1\) and the exact sum of the activities.

For (3), use the primary [Gouéré–Théret 2017 Appendix A, Proposition 12 and Lemma 13](https://arxiv.org/pdf/1610.05901#page=19), based on [Gouéré 2008, Proposition 3.1 and Lemma 3.8](https://arxiv.org/pdf/math/0611369#page=4). For driving measure \(\nu\), their local annulus probability \(\Pi\) obeys \(\Pi(10a)\le C\Pi(a)^2+C\int_a^\infty r^d\nu(dr)\) and \(\Pi(a)\le C\nu((0,\infty))a^d\), and the actual annulus probability at scale \(a\) is bounded by \(C\Pi(a/10)+C\int_{a/10}^\infty r^d\nu(dr)\). Normalize the mark measure to a probability and multiply intensity if using their notation. Since the marks here are at least one, both \(\nu((0,\infty))\) and \(\int r^d\nu(dr)\) are small when \(\eta\) is small. Start the recursion uniformly on \([1,10]\) with \(C\Pi\le1/2\) and the tail error after multiplication by \(C\) at most \(1/4\). Then \(C\Pi\le1/2\) at all larger scales and the limsup satisfies \(L_*\le L_*^2\) because the tail integral vanishes, giving \(L_*=0\). This yields strong subcriticality, not only absence of an unbounded cluster.

To match the 2008 question's radius law precisely, put \(q=\int r^{-1}\nu_*(dr)>0\) and \(\mu(dr)=q^{-1}r^{-1}\nu_*(dr)\). This is a probability law with \(\int r^{d+1}\mu(dr)=q^{-1}\int r^d\nu_*(dr)<\infty\), and \(\alpha r\mu(dr)=\alpha q^{-1}\nu_*(dr)\), zero time constant for every \(\alpha>0\). Since paths from \(0\) to \(Le_1\) have length at least \(L\), the a.s. limit \(T(0,Le_1)/L=0\) implies that paths to arbitrarily distant points can have vanishing proportion of length outside. Multiplication of the outside cost by \(\alpha\), as in that source, changes nothing. This settles its exact static geometric question and also the exact 2015 question \(\lambda_\mu=\lambda_c\). It does not settle the earlier paper's different moment problem for its time-dependent growth process.

## 4. A discontinuity consequence at every positive time constant

Fix a center intensity \(\lambda>0\) and allow probability radius laws on \((0,\infty)\) with finite \(d\)-th moment. Given any such law \(F_0\), let \(F_*=\nu_*/\nu_*((0,\infty))\) and \(F_\delta=(1-\delta)F_0+\delta F_*\). The Poisson field with law \(F_\delta\) is the union of an independent \(F_*\)-field of intensity \(\lambda\delta\) with another permissible field. Hence \(m(\lambda F_\delta)=0\) for every \(\delta>0\). Yet \(F_\delta\to F_0\) in \(d\)-Wasserstein distance: couple the two radii identically except with probability \(\delta\), when independent samples from the two fixed moment-finite laws incur finite expected \(d\)-th power of the difference. Thus *every* law with positive time constant is a discontinuity point for the finite-moment topology, strengthening the failure of extending the sufficient continuity regime in [Gouéré–Théret 2022 Theorem 5 and Corollary 6](https://arxiv.org/pdf/2011.13595#page=5) by merely requiring a finite \(d\)-th moment. In this example even a common finite-\(d\)-moment stochastic dominating radius is available: the maximum of independent \(F_0,F_*\) radii dominates all the mixtures.

In fact the laws with time constant zero at all positive intensities form a dense \(G_\delta\) in this topology. Upper semicontinuity at each fixed \(\lambda\) follows directly: use the same centers and iid uniform quantile marks to couple weakly converging radius laws. After restricting centers to any fixed compact box, all finitely many radii converge almost surely, and the cost of each fixed nondegenerate polygonal segment converges by dominated convergence (its intersection with the limiting spherical boundaries is finite). Taking the infimum over polygonal paths gives the needed limsup bound for the restricted passage time. Increasing the center box then decreases this infimum to the unrestricted one: each fixed path cost decreases to its true cost and infima over box and path commute. Since every passage time is bounded by the endpoint separation, reverse Fatou and (1) show upper semicontinuity of \(m\). Consequently the zero set is \(\bigcap_{k,\ell\ge1}\{F:m(k^{-1}F)<1/\ell\}\), an intersection of open sets; density follows from the same mixtures. The threshold-zero property here uses only the countable test intensities \(1/k\) and monotonicity.