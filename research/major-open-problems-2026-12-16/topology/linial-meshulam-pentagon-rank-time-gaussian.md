# Gaussian time process for the late pentagon torsion population

Use the independent uniform-clock model and \(\rho>(d-2)/6\), \(d\ge3\), of the [widened rank identification](linial-meshulam-pentagon-rank-growing-mean-widened.md). Choose deterministic \(b=b_n\ge\rho\log n\) with \(\mu_n=\lambda_n(b/n)\to\infty\), where \(\lambda_n(p)\) is the exact finite mean of the protected pentagon count. Fix \(T<\infty\). For \(0\le t\le T\) write \(R_n(t)\) for the actual two-rank of integral torsion at \(p=(b+t)/n\), defined as the dimension of torsion modulo its double. Then in \(D[0,T]\) with \(J_1\) topology,
\[
 \left(\frac{R_n(t)-\lambda_n((b+t)/n)}{\sqrt{\mu_n}}\right)_{0\le t\le T}
             \ \Longrightarrow\ \big(B(e^{-5t})\big)_{0\le t\le T} ,
 \tag{1}
\]
where \(B\) is standard Brownian motion on \([0,1]\). Equivalently, if each time has its own normalization \(\sqrt{\lambda_n((b+t)/n)}\), the limit is the stationary centered unit-variance Ornstein–Uhlenbeck law on this interval, with covariance \(e^{-(5/2)|s-t|}\). This is a carrier-dominated late regime, not the top-homology onset window.

## 1. Poisson approximation of whole marked episodes locally in time

Each site has one potential protected episode \([S,D)\) in the scaled density coordinate, where \(S\) is the maximum of its five required marks scaled by \(n\), and \(D\) the minimum of its prohibited marks scaled by \(n\). There is no episode if \(S\ge D\). Retain sites whose episode meets \([b,b+T]\), and record the restricted birth/death mark in that window (use a sentinel beyond \(T\) if still alive at the end). For one site, the episode probability is \(O_T(q_b)\), where \(q_b=(b/n)^5(1-b/n)^E\) and \(E=5(n-d)-10\): the elementary upper bound is to require all five by \((b+T)/n\) and the prohibited faces absent at \(b/n\). Here \(\mu_n\to\infty\) implies \(b=O_d(\log n)\) as in the count theorem, and \(b\to\infty\).

The marked family is approximated in total variation by a Poisson point measure with its exact finite mean measure. To see it, first discretize the mark coordinates by finite partitions. Treat each site-and-cell indicator as an index, with all cells of sites sharing at least \(d-1\) old labels in its neighborhood. The outside-neighborhood term in [Arratia–Goldstein–Gordon, Theorem 2](https://doi.org/10.1214/aop/1176991491) is zero because determining top stars are disjoint outside that neighborhood. Summing the first term over cells gives \(b_1=O_d(\mu_n n^4q_b)\), and hence \(b_1=O_d(n^{d-3}b^{10}e^{-10b})=o(1)\). Distinct cells of the same site never co-occur.

For the second term we must allow **different protection times** of the two sites. A shared private row still forces equality of the two sites' required pairs on that row: at both times the same row has degree exactly two, and its coface set can only increase. This is the only compatibility restriction needed for the sharp relationship between shared private rows and shared required faces. Denote their respective numbers by \(r,t\), and the number of shared old labels by \(k\ge d-1\). As in the widened theorem, distinct sites have \(t\le3\), \(r=0\) for \(t=0\), \(r\le t-1\) otherwise, and \(k\ge d+t\) for \(1\le t\le3\). A required face of one site can be prohibited by the other at a different time. For an upper bound simply impose all distinct requirements by \((b+T)/n\) and impose vacancy at \(b/n\) on the combined prohibited set **minus** any required faces (at most ten deletions). These are independent constraints; their joint probability is at most
\[
  \left(\frac{b+T}{n}\right)^{10-t}
      (1-b/n)^{(10-r)n-O_d(1)} .
\]
The same overlap enumeration as in §4 of the widened theorem therefore gives
\[
        b_2=O_d\big(\mu_n[n^{-1}b^5e^{-5b}+n^{-2}b^2e^{-3b}]\big)=o(1).
\]
Indeed the two powers are at most \(n^{d-3-10\rho+o(1)}\) and \(n^{d-4-8\rho+o(1)}\). These bounds are uniform over the discretization. The resulting Poisson process on site-and-cell indices projects to a Poisson measure on mark cells with the exact single-site intensity summed over sites. Refining a countable generating sequence of finite partitions passes the bound to the full marked measures: the increasing sigma fields of the cell counts generate the sigma field of finite counting measures on the mark coordinates, so every event can be approximated there in probability under the average of the two laws. Thus the episode law and its Poisson marked approximation differ in TV by \(o(1)\). This argument does not condition on asynchronous sites having mutually compatible entire stars.

## 2. Initial survivors and later arrivals

The Poisson marked measure splits into its initially present population and new births, independently as restrictions to disjoint mark sets. The former has mean \(\mu_n\) at \(t=0\), and conditional death survival
\[
               s_n(t)=\frac{(1-(b+t)/n)^E}{(1-b/n)^E}
                       \longrightarrow e^{-5t}
\]
uniformly on \([0,T]\) (by independence of the required and forbidden clocks). Its survivor-count path therefore has the law of a unit-rate Poisson counting process evaluated at decreasing times \(\mu_n s_n(t)\): map the continuous lifetime distribution to uniform marks and count its upper tail. Choose the half-open convention that gives the càdlàg survivor path; it differs at individual simple jump times by at most one from the reverse composition with the other convention. The Poisson functional CLT, continuity of the Brownian limit, and uniform convergence \(s_n\to e^{-5t}\) give (1) for the initially present population centered at \(\mu_n s_n(t)\).

For late births, the exact total intensity by \(T\) is the number of sites times
\[
       \int_b^{b+T} (5u^4/n^5)(1-u/n)^E\,du
                      =O_{d,T}(\mu_n/b)
\]
after multiplication by that site count, by comparison at the left endpoint. The survivor path from these atoms is the cumulative number of their births minus the cumulative number of their deaths within the window. Each one separately is an inhomogeneous Poisson counting process under the corresponding projection of the Poisson episode measure. The two need not be independent. Their centered versions each have expected squared supremum at most four times the terminal intensity by the martingale maximal inequality. Thus the late population centered at its own exact mean is \(o_{\mathbb P}(\sqrt{\mu_n})\) uniformly on the compact window. Its deterministic mean is **not** dropped: together the two exact Poisson population means give \(\lambda_n((b+t)/n)\) by the construction of the intensity. That centering need not be replaceable by the initial survivor mean at the fluctuation scale.

The marked TV approximation transfers the functional limit to the true protected count. The widened theorem gives equality of the actual rank and that count simultaneously throughout the window with probability \(1-o(1)\), yielding (1). Finally \(\lambda_n((b+t)/n)/\mu_n=(1+t/b)^5s_n(t)\to e^{-5t}\) uniformly, so the instantaneous normalization multiplies the limit in (1) by \(e^{5t/2}\), yielding the stated stationary covariance. \(\square\)

**Scope.** Quantitative evaluation-independence and nonpentagonal exclusion come from the widened logarithmic regime. The argument does not extend the growing-mean approximation to lower densities where the actual carrier population is unknown.