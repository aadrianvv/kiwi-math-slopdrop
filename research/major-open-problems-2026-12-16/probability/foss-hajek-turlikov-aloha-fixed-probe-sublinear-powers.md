# The fixed-probe ALOHA threshold for every fixed sublinear power

Consider the protocol \(A_2(C,h,\beta)\) of [Foss–Hajek–Turlikov, 2016, §4, pp. 158–159](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=9), with \(C>0\), \(0<\beta<1\), and admissible \(h\in\mathcal H\). The iid arrivals are nonnegative integers with finite mean \(\lambda>0\). Let \(z_\beta=\log(1/\beta)/(1-\beta)\) and \(\lambda_\beta=z_\beta e^{-z_\beta}\). 

**Theorem.** The strict threshold of the companion *The strict load threshold for the slow-step success-only ALOHA protocol* still holds for every \(h\in\mathcal H\) with \(h(s)=O(s^\rho)\) for **some fixed** \(0<\rho<1\). If \(\lambda<\lambda_\beta\), the chain satisfies the paper's compact-set positive recurrence criterion from every initial state; the same explicit reset example in the companion gives an accessible aperiodic positive recurrent class and total-variation convergence. If \(\lambda>\lambda_\beta\), \(N_t+S_t\to\infty\) almost surely from every state. There is no assertion at equality or for arbitrary \(h=o(s)\).

The change is to replace the quadratic error bound on estimator jumps by a signed-drift-relative bound, then use the success probability-weighted second moment in the inverse Lyapunov estimate. We use the same angular profiles as in the companion, with a specified order of vanishing at the shoulders.

## 1. Split the two coordinates, and flatten the shoulders

Write \(j_+,j_-\) for the unconditional two success probabilities under probes \(\beta/s,1/s\), \(j=j_++j_-\), and \(d=j_+-j_-\). Put \(z=n/s\), \(a=\lambda-j\). As in the companion,
\[
 \mathbb E[\Delta N]=a,\qquad
 \mathbb E[\Delta S]=C(1-j)+h(s)d,\qquad \Delta N=A-J,\quad
 \Delta S\in\{C,h(s),-h(s)\}.
\]
Here \(A\) is the arrival count and \(J\in\{0,1\}\) indicates success. On compact \(z\)-ranges as \(s\to\infty\) the rates converge uniformly to their Poisson versions. The sign of the limiting \(d(z)\) is negative for \(0<z<z_\beta\) and positive for \(z>z_\beta\). In particular exact \(d\) is bounded away from zero, with its prescribed sign, on a sufficiently small closed neighborhood of each nonzero shoulder endpoint used below when \(n+s\) is large. The high-axis estimates also sharpen to
\[
 \sup_{n/s\ge R}j(n,s)\longrightarrow0,\qquad
 d(n,s)\ge j(n,s)/3\quad(n/s\ge R)
\tag{1}
\]
for sufficiently large \(R\). Indeed \(j_+/j_-=\beta[(s-\beta)/(s-1)]^{n-1}\ge\beta e^{(1-\beta)(n-1)/s}\) for \(s>1,n\ge1\), so the ratio is at least 2 there; at \(s=1,n\ge2\) the larger-probe success rate is 0.

Use \(F(n,s)=s\phi(z)\) for either homogeneous function in the companion, with \(F_s=H(z)\) and \(F_n=r(z)-H(z)/z\), where \(r'=-H/z^2\). Choose an integer \(k\ge2\) satisfying \(\rho-k(1-\rho)<0\). At any transition from an identically zero part of \(H\) to its nonzero part, arrange \(H\) to be a signed constant times \(D^k\) throughout a fixed small interval on the nonzero side, with \(D\) the distance from the transition angle. Glue on the nonzero side while keeping the prescribed sign and bounds. This is \(C^1\) across the join, which suffices for the bounded-gradient and \(O((n+s)^{-1})\) Hessian estimates for \(F\). There are two such angles in the inward function and three in the outward function. All are in the interior of one of the bands with a strict favorable backlog drift, and all stay a fixed distance from \(0,z_\beta,\infty\).

Change \(s\) first at fixed \(n\), then change \(n\) at the resulting \(s'=s+\Delta S\). Let \(M_0=n+s\). Uniformly as \(M_0\to\infty\), \(|\Delta S|\le C+h(s)=o(M_0)\), so \(n+s'\) is comparable to \(M_0\). The second change equals \(F_n(n,s)\Delta N\) up to an error with conditional absolute mean \(o(1)\). In fact replacing \(F_n(n,s')\) by \(F_n(n,s)\) costs \(O((C+h(s))/M_0)\mathbb E(1+A)\); the residual Taylor bound is \(O(\mathbb E[(1+A)^2;A\le\sqrt{M_0}]/M_0+\mathbb E[1+A;A>\sqrt{M_0}])=o(1)\). Positive large jumps use the bounded gradient, and any negative backlog jump is at most one.

For the first change write \(J_S=F(n,s+\Delta S)-F(n,s)\). The failure jump \(C\) has error \(J_S-H(z)C=O(1/M_0)\). Consider successful jumps. On any fixed compact range of positive \(z\), \(s\to\infty\), and the new \(z\) and every intermediate \(z\) differ by at most \(C_0\delta\), where \(\delta=h(s)/s\). Fix disjoint small neighborhoods of the shoulder angles, with the polynomial formula valid also in slightly larger neighborhoods. If the old angular distance \(D\) to a shoulder is at most \(B_0\delta\), the step **may** cross the shoulder, but along the entire segment \(|H|\le C(B_0+C_0)^k\delta^k\). Thus both \(|J_S|\) and \(|H(z)\Delta S|\) are \(O(h(s)\delta^k)=o(1)\) for each fixed \(B_0\). If \(D>B_0\delta\) and \(B_0>C_0\), a step cannot cross. On the zero side both terms vanish; on the nonzero side,
\[
 \frac{|J_S-H(z)\Delta S|}{h(s)|H(z)|}
 \le C\,\frac{\delta(D+C_0\delta)^{k-1}}{D^k}
 \le \frac{C'}{B_0}.
\tag{2}
\]
On the remaining compact portions away from switches the ratio is \(o(1)\) wherever \(H\ne0\), by its positive absolute minimum there and its bounded derivative; in a flat interval there is no error. At either affine axis, choose the outer cutoffs within its linear region with a fixed buffer to the end of that region. All estimator steps at those cutoffs stay in the affine region for large state: \((C+h(s))/s\to0\) at large \(s\); for bounded \(s\) on the high axis the shifted \(s\) stays bounded while \(n\to\infty\). Thus the first change at those axes is exact.

In each compact neighborhood containing active values of \(H\), \(|d|\) is bounded below for large state, by taking the finitely many angular neighborhoods and compact active portions not to meet \(z_\beta\). Choose \(B_0\) sufficiently large in (2). The net conditional error in the first change can then consume at most half of \(h|Hd|\) and an additive \(o(1)\). In particular
\[
 \mathbb E[\Delta F]
   =F_n a+H C(1-j)+Hh\,d+E,\qquad
 |E|\le \tfrac12 h|Hd|+o(1).
\tag{3}
\]
At an affine axis the estimator contribution in (3) is exact; all uniform small errors there are from the backlog change. The estimates for successful estimator jumps also give the deterministic bound
\[
 |J_S|\le C'(1+h(s)|H(z)|)
\tag{4}
\]
on compact ranges, since near switches the very small layer contributes \(o(1)\) and otherwise the estimate is relative. This does not presume that a jump leaves its shoulder band invariant.

## 2. Inward drift and outward drift with variance credit

For the inward choices from the companion, \(Hd\le0\) for all large states. On the service band the favorable backlog contribution gives a strict negative margin after the possible failure term; outside that band, on compact angles separated from the axes, the favorable term has order \(h(s)\to\infty\). The two affine axes already have the strict directional margin proved there, using the exact estimator contribution. Consequently (3) gives \(\mathbb E\Delta F\le-c\) for large state and proves the same compact hitting-and-return bound. The reset example and its atom proof are unchanged.

For the outward choice write \(V=F\), \(v=V(n,s)\asymp n\) and recall \(0<c_0\le V_n\le C_0'\). Choose the compact angular range to include all shoulders, with endpoints in the affine parts. On the low affine part \(V=\mathrm{const}\cdot n\), define \(B(n,s)=0\); on that compact range put \(B=h(s)|H(z)|\); on the high affine part put \(B=h(s)j(n,s)\). The high affine part uses (1). For constants \(c,c_1>0\), uniformly for large \(v\),
\[
 \mathbb E\Delta V\ge c+c_1 B(n,s).
\tag{5}
\]
Indeed the good backlog bands and the small bound on \(|H|\) give a fixed positive margin for \(V_n a+H C(1-j)\). On their compact active parts retain a fixed fraction of the favorable term \(h|Hd|\) after (3); \(B=0\) where \(H=0\). On the remaining compact bands \(B\to\infty\) uniformly, so that term still pays both the bounded adverse backlog term and the claimed fraction. The low affine part has uniformly favorable backlog drift and exact \(J_S=0\). On the high affine part \(a\ge\lambda/2\), \(H\) is a fixed positive constant, and \(d\ge j/3\), proving (5).

On the compact angular range (4) and the bounded failure jump give
\[
 \mathbb E[J_S^2]\le C'(1+h(s)^2|H(z)|^2j)\le C''(1+h(s)B).
\]
The same last bound on the high affine range follows by exact linearity and (1)'s definition of \(B\); the low affine contribution is zero. Let \(h_*=h(s)\) off the low affine part and \(h_*=0\) on it. Then \(|J_S|=O(1+h_*)=o(v)\) uniformly: off the low affine part \(s=O(v)\), and nowhere is a large \(s/v\) used while charging estimator variation. We have \(\mathbb E[J_S^2]\le O(1+h_*B)\) and \(h_*=o(v)\).

The backlog change has absolute value at most \(C_0'(1+A)\), negative part at most \(C_0'\), and is at least \(c_0(A-1)\) when \(A\ge1\). Thus \(\Delta V\ge-o(v)\) deterministically. On \(\{\Delta V\le v/2\}\) we have \(A\le C_1'v\) for large \(v\); on \(\{\Delta V>v/2\}\) we have \(A\ge c_1'v\). Finite first moment implies
\[
 \mathbb E[(\Delta V)^2;\Delta V\le v/2]=o(v)+O(h_*B)=o\big(v(1+B)\big),
 \qquad
 \mathbb E[|\Delta V|;\Delta V>v/2]=o(1).
\tag{6}
\]
The first uses \(v^{-1}\mathbb E[A^2;A\le C_1'v]\to0\); the second uses the tail first moment of \(A\) and \((1+h_*)\mathbb P(A\ge c_1'v)=o(1)\). Both bounds are conditional on the initial state and uniform there.

Apply \(f(v)=(1+v)^{-1/2}\). On moderate jumps, the Taylor error is \(O(|f'(v)|/v)\) times their second moment, hence \(o(|f'(v)|(1+B))\). Larger positive jumps can only decrease \(f\), and their omitted linear expectation costs \(o(|f'(v)|)\) by (6). Now (5) gives strictly negative drift for \(f(V)\) for all sufficiently large \(V\). The stopped hitting bound and uniformly positive probability escape trials from any rectangle in the companion apply without change: they use only \(h\in\mathcal H\), the positive arrival mean, and this inverse supermartingale. This proves the claimed almost-sure escape. In particular the variance has not been bounded by an unweighted \(O(h(s)^2)\) relative to a constant drift: the very estimator activity giving this variance also pays for it in (5).
