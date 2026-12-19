# Quantitative adaptive transience from finite second moments alone

Research manuscript for independent checking. This supplies a second-moment proof of the quantitative conclusion stated by Eldan–Nazarov–Peres, where the 2016 preprint proof invokes a higher-moment lemma, and proves it for any finite possibly singular menu satisfying the strict covariance trace criterion. It is not a new solution of the original full-rank Peres–Popov–Sousi conjecture.

## 1. Statement

Let \(\mu_1,\ldots,\mu_\ell\) be a finite menu of centered laws with finite second moments, all with nonzero covariance matrices \(C_i\succeq0\). Suppose
\[
\Delta=\min_i\frac{\operatorname{tr}C_i}{\lambda_{\max}(C_i)}>2.
\]
At step \(n+1\) select a law by any rule adapted to the past and then use a fresh increment of that law. For every \(0<a<\Delta-2\) there is a constant \(C\) such that, uniformly over starting point \(x\), all adaptive rules and target centers \(y\),
\[
\mathbb P_x(|X_n-y|\le r)\le C(r/\sqrt n)^a\qquad (n\ge1,\ r\ge1). \tag{1}
\]
For every fixed \(R<\infty\) the corresponding late-return bound is
\[
\mathbb P_x\big(\exists k\ge n:\ |X_k-y|\le R\big)\le C_R n^{-a/2}. \tag{2}
\]
Both hold after any fixed invertible change of coordinates realizing the displayed trace condition, with the original Euclidean norms at the cost of constants.

[Eldan–Nazarov–Peres, arXiv:1606.01680 (2016), Theorem 4](https://arxiv.org/pdf/1606.01680#page=2), [journal 2018](https://doi.org/10.1007/s11856-018-1652-x), states a bound \(O(T^{-(k-2)/2-\epsilon})\) for full-rank menus in its balancing range, under finite second moments. [Its arXiv proof, PDF pp. 14 and 16](https://arxiv.org/pdf/1606.01680#page=14), explicitly invokes Lemma 15, which assumes a \(2+\beta\) moment. The proof here uses neither that assumption nor a fixed negative radial power claimed to be superharmonic. After their Theorem 1 supplies \(\Delta>k\), (2) gives their quantitative conclusion. The [sharp singular rank-profile companion](eldan-nazarov-peres-sharp-singular-rank-balanced-walks.md) is a different extension in the same project. No claim is made about a change, if any, to the publisher's final proof; the issue referenced here is in the public author preprint.

## 2. A one-block small-ball bound via continuous martingales

Fix \(2<\delta<\Delta\). Let \(Q(n,r)=\sup_{x,\text{rule}}\mathbb P_x(|X_n|\le r)\). There is \(C_0<\infty\) such that for each fixed \(0<\epsilon<1\), for all sufficiently large \(m\) (depending on \(\epsilon\)),
\[
 Q(m,\epsilon\sqrt m)\le C_0\epsilon^{\delta-2}. \tag{3}
\]
To see this, take arbitrary policies along a sequence \(m\to\infty\), and normalize space by \(\sqrt m\) and time by \(m\). If the normalized starts diverge, the probability of the indicated event tends to zero by the martingale second-moment bound. Otherwise pass to a subsequence of convergent starts. On each fixed compact time interval, the normalized martingales and their predictable matrix brackets are tight. Indeed the bracket paths, interpolated, are uniformly Lipschitz, with increments that are convex averages of the finite menu covariance matrices. For the martingales, the conditional second moment over at most \(\eta m+1\) steps after any stopping index is \(O(\eta+m^{-1})\) in normalized units, giving the Aldous tightness criterion. The largest jump on such an interval tends to zero in probability, since \(m\max_i\mathbb P_{\mu_i}(|Z|>\kappa\sqrt m)\to0\) for every fixed \(\kappa>0\). The limit \(M\) is a continuous martingale (including its initial point) whose bracket \(A\) is absolutely continuous, with derivative in the convex hull of \(C_1,\ldots,C_\ell\) a.e. To justify passage of the martingale and product-minus-bracket identities, their fixed-time squares are uniformly integrable: truncating each step at a fixed large \(B\) and centering that truncation under its chosen law leaves, by the martingale \(L^2\) maximal inequality, a normalized remainder with squared maximal expectation \(O(\max_i\mathbb E_{\mu_i}[|Z|^2 1_{\{|Z|>B\}}])\). The bounded parts have uniformly bounded fourth moments on each fixed time interval by the martingale fourth-moment inequality. Then let \(B\to\infty\). Passing the identities against bounded continuous tests of the joint past identifies the bracket; membership of its derivative in the convex hull follows by passing the bracket increments on rational intervals. No full-rank assumption is used.

For any such limit, change time by \(\theta(t)=\operatorname{tr}(A(t))/\delta\). This is continuous, strictly increasing and has derivative between two fixed positive constants, because every matrix has positive trace. In this clock \(S_s=|M_{\theta^{-1}(s)}|^2\) is a nonnegative continuous semimartingale with drift \(\delta\,ds\) and martingale quadratic variation \(4S_s b_s\,ds\), for some \(0\le b_s\le1\), by Itô's formula and the ratio condition. Define \(b_s\) arbitrarily in this interval when \(S_s=0\). The time \(\theta(1)\) lies between fixed constants \(0<t_0\le t_1<\infty\); one can work with the limit on a sufficiently large deterministic physical time interval to define the changed process through \(t_1\).

For every \(\lambda>0\), the function
\[
U(s,z)=(1+2\lambda(t_0-s))^{-\delta/2}
 \exp\!\left(-\frac{\lambda z}{1+2\lambda(t_0-s)}\right),\qquad 0\le s\le t_0,
\]
solves the backward equation for the generator \(\delta\partial_z+2z\partial_{zz}\) and is convex in \(z\). Thus along \(S\) it has nonpositive drift by \(b_s\le1\); boundedness and localization give \(\mathbb E e^{-\lambda S_{t_0}}\le (1+2\lambda t_0)^{-\delta/2}\), uniformly in the initial point. In particular \(S_{t_0}>0\) almost surely and \(\mathbb E S_{t_0}^{-(\delta-2)/2}\le C\) by integrating the Laplace transform. On \(z>\epsilon^2\), the function \(z^{-(\delta-2)/2}\) has nonpositive drift under every generator \(\delta\partial_z+2z b_s\partial_{zz}\). Stopping at \(\epsilon^2\) gives
\[
\mathbb P\big(\inf_{t_0\le s\le t_1} S_s\le\epsilon^2\big)
  \le \epsilon^{\delta-2}\mathbb E S_{t_0}^{-(\delta-2)/2}
  \le C\epsilon^{\delta-2}.
\]
This covers \(|M_1|\le\epsilon\). Portmanteau for that closed ball and the arbitrary-policy subsequence argument prove (3), enlarging the constant by a fixed factor.

## 3. Multiscale compression with rare unbounded steps

Fix \(a<\delta-2\). We bootstrap (3) to (1). For a terminal block of \(m\) steps realize its increments by pre-sampling one independent candidate from every menu law at every step, choosing the prescribed index before reading its value. This entails no restriction on adapted policies: sequentially sample the chosen index from its conditional law given the retained past and then read the selected independent candidate. Randomized policies can use extra independent uniforms. Reveal the array of all candidate flags for exceeding \(\sqrt m\) in norm, and the values of those flagged candidates. This array is independent of the block's initial history. The number \(J\) of times with at least one flag is binomial with parameter at most \(\sum_i\mathbb P_{\mu_i}(|Z|>\sqrt m)=o(m^{-1})\); hence
\[
\kappa_m:=\mathbb E[(\ell+1)^J 1_{\{J>0\}}]\longrightarrow0. \tag{4}
\]
For each revealed array, the sum of actually used flagged increments belongs to a deterministic list of at most \((\ell+1)^J\) shifts (select no flagged increment, or one of its possible values at each flagged time).

Conditional on the revealed array and an initial history, all unflagged candidates retain independent laws truncated at \(\sqrt m\). The sum \(L_m\) of used unflagged increments has predictable drift bounded in total norm by \(o(\sqrt m)\), uniformly: each conditional truncated mean is bounded by \(2\max_i\mathbb E_{\mu_i}[|Z|1_{\{|Z|>\sqrt m\}}]=o(m^{-1/2})\); put increment zero in this sum whenever a flagged value is used. Choices remain predictable with respect to the revealed array and the past unflagged values. Its centered differences have coordinatewise size at most \(2\sqrt m\), and total conditional variance at most \(C m\). Bernstein's martingale inequality and the union bound over coordinates therefore give, uniformly in the revealed array, the initial history and the policy,
\[
\mathbb P(|L_m|\ge K\sqrt m\mid\text{array and initial history})\le C e^{-cK}\quad(K\ge2,\ m\text{ large}). \tag{5}
\]
This is also valid on the all-unflagged array. Conditioning on the full array is only a way to bound the process, not a step taken by the original decision rule.

Take \(m=\lceil(r/\epsilon)^2\rceil\), \(r'=K\sqrt m\), and \(n\ge2m\), with \(r\) large enough for (3)–(5). When the rare array is empty, the contribution from \(|X_{n-m}|\le r'\) to the target probability is at most \(C_0\epsilon^{\delta-2} Q(n-m,r')\) by the unconditional one-block bound (3), which is already uniform over the conditioned initial history; requiring no flags only reduces it. On each farther shell \(2^j r'<|X_{n-m}|\le2^{j+1}r'\), the required unflagged displacement has norm at least \(2^{j-1}r'\), so (5) applies. For a nonempty array, repeat the shell decomposition around the negative of each possible flagged sum: in its near ball bound the terminal probability by one, and in farther shells use (5). The centers of all those balls, once the array is fixed, are independent of \(X_{n-m}\). Consequently the unconditional probability is bounded by
\[
Q(n,r)\le
 (C_0\epsilon^{\delta-2}+\kappa_m)Q(n-m,r')
  +C(1+\kappa_m)\sum_{j\ge0}e^{-c2^jK}Q(n-m,2^{j+1}r'). \tag{6}
\]
The bounds apply to every start and rule, so also to the supremum. This estimate avoids treating the rare displacements as bounded or as independent of which increment was chosen.

Choose \(\epsilon\) small and \(K=L_0\log(1/\epsilon)\) with a large fixed \(L_0\). Since \(a<\delta-2\), the quantity
\[
(CK/\epsilon)^a\left[C_0\epsilon^{\delta-2}
          +2C\sum_{j\ge0}2^{a(j+1)}e^{-c2^j K}\right]
\]
can be made less than \(1/2\). Increase \(R_0\) so that for all \(r\ge R_0\) the remaining \((CK/\epsilon)^a\kappa_m\) is less than \(1/2\) and all the block estimates apply. Induct on \(n\), simultaneously for \(r\ge R_0\), with proposed upper bound \(C_*(r/\sqrt n)^a\). If \(n<2m\) it follows from the trivial bound one for \(C_*\) sufficiently large depending on \(\epsilon\). Otherwise \(r'/\sqrt{n-m}\le (CK/\epsilon)r/\sqrt n\) and (6) with the induction bound gives the claimed inequality. This proves it for \(r\ge R_0\). For \(1\le r<R_0\) use the bound at \(R_0\), changing the constant. Translation gives (1). Given any \(a<\Delta-2\), choose the intermediate \(\delta\) large enough that \(a<\delta-2\).

## 4. A nonradial convolution correction and late returns

Fix \(a<b<\Delta-2\). For large \(L\) define the smooth power \(F(x)=(L^2+|x|^2)^{-b/2}\) and \(G(x)=(L+|x|)^{-b-2}\). Write \(P_i f(x)=\int f(x+z)d\mu_i(z)\). For some \(c_0>0\) independent of large \(L\) we have
\[
 (P_i-I)F(x)\le -c_0 G(x)+\int G(x+z)\,d\nu(z), \qquad
 \nu(dz)=C\sum_i |z|^2 1_{\{|z|>L/2\}}\mu_i(dz), \tag{7}
\]
with \(\nu(\mathbb R^d)<c_0/2\) if \(L\) is large. Indeed the exact Hessian is
\[
 D^2F(x)=b(L^2+|x|^2)^{-b/2-1}
 \left[(b+2)\frac{xx^{\mathsf T}}{L^2+|x|^2}-I\right],
\]
so the averaged second term has a strict negative margin of order \(G(x)\). Write \(s=L+|x|\). On \(|z|\le s/2\), third derivatives on the segment are \(O(s^{-b-3})\). Thus the averaged remainder is \(o(G(x))\) uniformly as \(L\to\infty\), since \(s^{-1}\mathbb E[|Z|^3 1_{\{|Z|\le s/2\}}]=o(1)\). Restoring the linear and quadratic terms on the remaining event also costs \(o(G(x))\), by the second-moment tail bound; the full linear term has mean zero. The only remaining positive term is \(F(x+z)\), and on \(|z|>s/2\) we have \(L+|x+z|\le3|z|\), so \(F(x+z)\le C|z|^2G(x+z)\). This yields (7), with small mass by finite second moments.

Let \(Wf(x)=c_0^{-1}\int f(x+z)d\nu(z)\) and set \(V=\sum_{j\ge0}W^j F\) with uniform convergence. The positive convolution \(W\) commutes with each \(P_i\); summing (7) for the translated powers gives
\[
(P_i-I)V\le c_0\lim_{N\to\infty}\sum_{j=0}^N W^j(W-I)G=-c_0G .
\]
This yields a genuine global bounded nonnegative supermartingale, with no undominated large inward jump. It may have localized bumps, which we can average uniformly using (1). Indeed for every shift \(z\), with \(L\ge1\),
\[
\mathbb E F(X_n+z)\le C b\int_L^\infty r^{-b-1}
      \mathbb P(|X_n+z|\le r)\,dr\le C' n^{-a/2},
\]
since \(b>a\); the bound is uniform over \(z\). Integrating it against the finite convolution resolvent gives \(\mathbb E V(X_n-y)\le C'' n^{-a/2}\). On the target ball \(V(\cdot-y)\ge F(R e_1)>0\). Optional stopping at the first target visit after time \(n\), first bounded in time and then by monotone convergence of the hitting event, proves (2). In particular all bounded target balls are eventually left forever. The argument allows an arbitrary finite menu meeting the trace margin and gives the announced application after linear conjugacy.