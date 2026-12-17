# Fixed-bias speed is strictly increasing with the leafless Galton–Watson progeny law

**Priority note.** This is an application of ingredients already proved by Heng Ma and GPT-6 Astra in their November 2026 paper on a *different* speed comparison (changing the bias at fixed law). Their equation (1.2) already symmetrizes Aïdékon's formula; §4.2 proves the outward escape-law comparison; §6.2 proves the inward escape-law derivative positivity via Lemmas 6.2–6.3 of the full version, and proves stronger moment ratios than the envelope reproduced below. Their Lemma 2.3 already proves uniqueness of the nonzero escape-law fixed point for \(\lambda>1\), which also implies the interpolation continuity used here. The present fixed-bias two-law conclusion is a short corollary of those results and the ordered progeny interpolation; a self-contained elementary continuity and telescoping proof of the necessary analytic ingredient is included. Do not claim the existing fixed-bias derivative estimates as new.

**Theorem.** Let distinct probability laws \(P_-\le_{\mathrm{st}}P_+\) on the positive integers have finite means \(m_-,m_+\). For the leafless Galton–Watson random walks with parent edge weight \(\lambda>0\) and each child edge weight 1,
\[
 v(\lambda,P_-)\le v(\lambda,P_+),
\]
strictly when at least the bigger walk is transient, i.e. \(\lambda<m_+\). In particular the comparison is strict throughout the common transient range \(0<\lambda<m_-\). At \(\lambda=0\) both speeds are 1. This answers exactly the 2014 fixed-bias progeny-law question of Ben Arous–Fribergh–Sidoravicius in their leafless setting (their bias parameter is \(\beta=1/\lambda\)). Their separate question regarding the effect of varying the bias for one law is not the subject here.

## 1. Symmetric speed quotient and ordered escape laws

Given a leafless law \(P\) in its transient regime, let \(X\) be the quenched probability, starting at its root, of never visiting the artificial parent. Conditional on the progeny \(Z\), write \(S=\sum_{i=1}^{Z}X_i\), with independent child escapes \(X_i\), so \(X=S/(\lambda+S)\) in this joint realization. Write \(Y\) for an independent copy of \(X\), also independent of the child escapes and \(Z\). By [Aïdékon 2014, Theorem 1.1](https://arxiv.org/pdf/1111.4313), exchangeability of \(Y,X_1,\ldots,X_Z\) conditional on \(Z\) replaces \(ZY\) by \(S\) in the expectation with denominator \(\lambda-1+S+Y\). Multiplying by \(1-X=\lambda/(\lambda+S)\) turns this denominator into \(L_x(y)=\lambda-(1-x)(1-y)\). Symmetry in \(X,Y\) gives the equivalent formula of [Ma–Astra 2026, Eq. (1.2)](https://hexagonmath.org/pdf/2611.00735v1):
\[
 v=\frac{q_\mu}{2-q_\mu},\qquad q_\mu=\frac{\mathbb E A(X,Y)}{\mathbb E B(X,Y)},\qquad
 A(x,y)=\frac{xy}{L_x(y)},\quad B(x,y)=\frac{x+y}{2L_x(y)},
 \tag{1}
\]
where \(\mu\) is the common escape law. For \(\lambda>1\) every kernel is bounded on \([0,1]^2\); for \(0<\lambda<1\), both escape variables are in \([1-\lambda,1]\) by induction on the finite-depth recursion starting from terminal value 1, hence \(L\ge\lambda-\lambda^2>0\). The deterministic one-child ray case follows directly from the usual one-dimensional speed (and also satisfies (1) for \(\lambda<1\)).

For stochastically ordered offspring laws, use independent uniform random variables at potential Ulam–Harris vertices and inverse cdf couplings for all progeny. Ordered finite-depth escape probabilities are monotone in that same coupling; their limits are the true escapes because a walk cannot remain forever in a fixed finite set. If both laws are transient, their escapes are strictly ordered with positive probability: the strictly larger law gives additional children at the root on a positive probability event, and each extra subtree has positive escape almost surely by transience. The same strictness applies to any distinct pair along the stochastic interpolation
\(P_\theta=(1-\theta)P_-+\theta P_+\), \(0\le \theta\le1\).

## 2. The outward comparison and the open condition for the inward comparison

For \(\mu\ne\delta_0\) with positive denominator define
\[
 G_\mu(x)=\mathbb E[(A-q_\mu B)(x,Y)],\qquad 0<q_\mu\le1 .
\]
For \(0<\lambda<1\), \(a=1-\lambda\), differentiation gives
\[
 2G'_\mu(x) =\mathbb E\frac{2Y(Y-a)-q_\mu(Y^2-a)}{L_x(Y)^2}>0
\]
for all laws supported on \([a,1]\). If \(y^2\le a\), the numerator's two terms are nonnegative and not both zero there; if \(y^2>a\), it is at least \((y-a)^2+a(1-a)>0\). This is the stochastic quotient argument already implicit in [Ma–Astra §4.2](https://hexagonmath.org/pdf/2611.00735v1#page=15).

For \(\lambda>1\) put \(c=\lambda-1>0\). Now
\[
 2G'_\mu(x)=\mathbb E\frac{H_\mu(Y)}{L_x(Y)^2},\qquad
 H_\mu(y)=2y(c+y)-q_\mu(c+y^2).
 \tag{2}
\]
The polynomial \(H_\mu\) increases on \([0,1]\). Under the law tilted by \(L_0(y)^{-2}=(c+y)^{-2}\), the weight ratio \([L_0(y)/L_x(y)]^2\) is increasing in \(y\) for each \(x\ge0\). Therefore the elementary covariance inequality implies that \(G'_\mu(0)>0\) entails \(G'_\mu(x)>0\) for every \(0\le x\le1\). This condition at zero is open in the weak topology among laws other than \(\delta_0\). The derivative in (2) is the same sign as the Ma–Astra \(\Psi\) in Eq. (2.14), since \(A-q_\mu B=(A-v(2B-A))/(1+v)\). Their §6.2 proves this positivity for the actual inward escape law. For clarity, the following section gives a short, elementary proof of just the positivity needed here.

## 3. Telescoping the first-child moment envelope

Throughout this section \(\lambda>1\), \(t=1/\lambda\), \(c=\lambda-1\), \(V=\lambda X/(c+X)\), \(s=\mathbb EV\), and \(m_k=\mathbb EV^k\) with \(m_0=1\). Then \(0<s<1\). In terms of the transformed independent child variables \(V_i\), the recursion is
\[
 \frac V{1-V}=\sum_{i=1}^{Z}\frac{V_i}{\lambda-V_i}.
\]
Separate the first child \(B_0=tV_1\) from all remaining children, whose total odds we denote by \(C_0/(1-C_0)\), \(0\le C_0<1\). The first child exists almost surely and \(B_0,C_0\) are independent. Adding the two odds gives
\[
 V=\frac{B_0+C_0-2B_0C_0}{1-B_0C_0},\qquad
 V-B_0=(1-B_0)\,g(B_0,C_0),\qquad
 g(b,z)=\frac{z(1-b)}{1-bz}.
\]
For fixed \(z\), \(g(b,z)\) decreases in \(b\). Since \(B_0\le V\le1\),
\[
 V^k-B_0^k\le (V-B_0) F_k(B_0),\qquad F_k(b)=\sum_{j=0}^{k-1}b^j .
\]
Under the law of \(B_0\) tilted by \(1-B_0\), \(F_k\) is increasing and \(g(\cdot,z)\) is decreasing. Applying the covariance inequality for each fixed \(z=C_0\), and then averaging independently over \(C_0\), yields
\[
 m_k(1-t^k)\le s(1-t)\frac{1-t^k m_k}{1-ts}.
\]
Rearranging gives the envelope
\[
 r_k=\frac{m_k}{s}\le R_k=\left(1+(1-s)\sum_{j=1}^{k-1}t^j\right)^{-1}
 \quad(k\ge1).
 \tag{3}
\]
This is the (weaker) upper envelope form of Ma–Astra Eq. (6.3) after scaling their variable by \(\lambda\).

For independent transformed variables \(V,W\), 
\[
 L_X(Y)=c\,\frac{1-tVW}{(1-tV)(1-tW)} .
\]
Consequently \(A=c t^2 VW/(1-tVW)\) and \(X/L_X(Y)=t V(1-tW)/(1-tVW)\). Set
\[
 D=\sum_{k\ge1}t^{k-1}m_km_{k-1},\qquad N=\sum_{k\ge1}t^{k-1}m_k^2,\qquad
 q_\mu=\frac{c t N}{D-tN}.
\]
All sums are absolutely convergent since \(t<1\). Because \(Y/(c+Y)=tW\) and \((c+Y^2)/(c+Y)^2=(1-2tW+tW^2)/c\), the sign \(G_\mu'(0)>0\) from (2) is equivalent by cancellation to
\[
 2sD>(1+tm_2)N .
 \tag{4}
\]
Put \(u=1-s>0\) and \(M=ts/(1+ut)\), an upper bound on \(tm_2\) by (3). Since \(m_{k-1}\ge m_k\) for \(k\ge2\), the left side minus the right side of (4), divided by \(s^2\), is at least
\[
 1-M-\max(0,1+M-2s)\sum_{k\ge2}t^{k-1}R_k^2.
\]
Write \(b_k=R_k^{-1}\). Since \(b_k-b_{k-1}=ut^{k-1}\), we have \(ut^{k-1}/b_k^2\le b_{k-1}^{-1}-b_k^{-1}\), and thus
\(\sum_{k\ge2}t^{k-1}R_k^2\le t/(1-t+ut)\).
When \(1+M-2s\le0\), the lower bound is \(1-M>0\). Otherwise
\[
 1-M-(1+M-2s)\frac{t}{1-t+ut}
 =\frac{1-t}{1-t+ut}>0 .
\]
This proves (4), and hence the open condition from Section 2 for every actual common-transient inward escape law.

## 4. Continuity along the ordered offspring interpolation

One can deduce weak continuity of \(\mu_\theta\) from [Ma–Astra Lemma 2.3](https://hexagonmath.org/pdf/2611.00735v1#page=6): any limit along a converging sequence of parameters satisfies the limiting fixed-point equation by bounded test functions, independence, and the total variation continuity of \(P_\theta\). It is nonzero by stochastic domination of the escape at \(P_-\), since we are in the common transient regime. Uniqueness identifies the limit.

Here is also a self-contained direct proof for this monotone interpolation. Under the uniform inverse-cdf coupling, along any parameters tending to \(\theta_0\), every fixed potential root's offspring count eventually equals that at \(\theta_0\), almost surely. Indeed the count is between the neighboring cdf values, which are continuous in \(\theta\), except at their countably many boundary values of the uniform variable. Monotone limit escapes from either side therefore satisfy the first-step recursion at \(\theta_0\). The right limit (on a decreasing sequence of \(\theta\)) is the true escape by comparison with every finite-depth truncation at \(\theta_0\), which eventually agrees. To control the left limit \(U_v\) from increasing \(\theta\), let \(X_v\ge U_v>0\) be the true escape at a potential root \(v\). The latter positivity holds simultaneously at all potential roots by the common transient lower law. Put \(r_v=1-U_v/X_v\). By the two recursions,
\[
 r_v=(1-U_v)\sum_{i=1}^{Z(v)}\frac{X_{vi}}{\sum_j X_{vj}}r_{vi}.
\]
Thus \(r_v\) is at most the conditional expected product of \((1-U_w)\) along the first \(n\) vertices of the random infinite ray that chooses each next child with the indicated probabilities.

For sufficiently small \(\epsilon>0\), put \(q=\mathbb P(U\le\lambda\epsilon/(1-\epsilon))\). Each \(U_w\le\epsilon\) implies every child escape of \(w\) for the limit law is at most \(\lambda\epsilon/(1-\epsilon)\). Counting potential paths of length \(n\) with every ancestor \(U_w\le\epsilon\), it suffices to impose just these sibling bounds off the path. Conditional on the on-path offspring counts, all off-path subtrees are disjoint, independent, and have the common law of \(U\); the bound on the expected number of these paths is \((\mathbb E[Zq^{Z-1}])^n\). The base is less than one for sufficiently small \(\epsilon\), since \(q\to0\) and dominated convergence gives \(\lim_{q\downarrow0}\mathbb E[Zq^{Z-1}]=\mathbb P(Z=1)<1\). There is therefore almost surely no infinite ray staying entirely in \(\{U_w\le\epsilon\}\), from any potential root by countability. Every infinite ray visits \(\{U_w>\epsilon\}\) infinitely many times. Its product tends to zero, so bounded convergence in the ray law gives \(r_v=0\), as desired. This proves weak continuity, in fact almost-sure convergence along the monotone sequence in the common coupling.

## 5. Finish the stochastic comparison

If two ordered escape laws \(\mu_0,\mu_1\) are distinct and all their linear interpolants \(\nu_a=(1-a)\mu_0+a\mu_1\) have increasing \(G_{\nu_a}\), strict stochastic order yields
\[
 \frac{d}{da}q_{\nu_a}
 =\frac{2\int G_{\nu_a}(x)\,d(\mu_1-\mu_0)(x)}
 {\mathbb E_{\nu_a\otimes\nu_a}B}>0.
\]
For \(0<\lambda<1\) the needed property holds on the entire convex support class in Section 2. At \(\lambda=1\), the exact [Lyons–Pemantle–Peres formula quoted by Aïdékon](https://arxiv.org/pdf/1111.4313#page=2) is \(v(1,P)=\mathbb E[(Z-1)/(Z+1)]\), a strictly increasing offspring expectation under distinct stochastic order.

For \(\lambda>1\) in the common transient range, each point \(\mu_\theta\) of the continuous actual escape path lies in the weak-open set \(G'_\mu(0)>0\). Each such point has a convex weak neighborhood contained in that open set, since a local weak basis consists of finitely many inequalities on bounded continuous test integrals. Pull these neighborhoods back to an open cover of \([0,1]\). Taking a finite partition finer than a Lebesgue number, the two endpoint laws of every successive partition interval lie in one such convex neighborhood, so the linear escape-law interpolation used in the displayed formula retains \(G'>0\) on each segment. Summing strict inequalities yields the comparison between \(P_-\) and \(P_+\).

Finally [Lyons–Pemantle–Peres 1996](https://www2.math.upenn.edu/~pemantle/papers/biased.pdf) gives zero speed when \(\lambda\ge m\) and strictly positive speed when \(\lambda<m\) on a supercritical leafless tree. On the one-child ray the same threshold is elementary (at \(\lambda\ge1\) the reflected walk has zero speed). Since the larger law has strictly larger mean, all cases outside the common transient range follow from these thresholds.

## Priority and exact target

The original question is in the final portion of the introduction of [Ben Arous–Fribergh–Sidoravicius, CPAM 67 (2014), 519–530](https://arxiv.org/pdf/1111.5865#page=3), in their leafless setting. [Mehrdad–Sen–Zhu (2015), Theorem 1 and Remark 3](https://www.numdam.org/articles/10.1214/13-AIHP573/) explicitly treats the fixed-bias law comparison at high outward bias and notes some further cases. [Ma–Astra, 20 Nov 2026, 2611.00735v1](https://hexagonmath.org/pdf/2611.00735v1) (Eq. (1.2), Lemma 2.3, §§4.2 and 6.2, plus [full manuscript](https://github.com/hengmamath/monotone-speed-biased-RW/blob/main/paper/github.pdf) Lemmas 6.2–6.3) already establishes the key analytic and continuity ingredients as part of a proof about changing the bias at fixed offspring law. [Kortchemski, 21 Nov 2026](https://hexagonmath.org/2611.00820v1) is also about changing the bias at fixed law. We found no statement of the complete two-law result in these sources. The result here is the fixed-bias implication, not an independent novelty claim for their moment inequality, outward stochastic-order preservation, or inward derivative positivity.