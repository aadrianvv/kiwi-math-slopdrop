# Jaffuel's critical branching-random-walk barrier: survival under the original assumptions

Research candidate, 17 December 2026. **Independently proof-checked. Literature screening is preliminary.** This supersedes the earlier extra-hypothesis density proof as to scope, using a distinct construction. The logarithmic choice of tube is due in continuous time to Roberts; the new proof concerns discrete generations.

## 1. Statement

At every vertex independently sample the same point process of offspring displacements \((\xi_i)_{1\le i\le B}\), with \(B\) finite a.s. and \(EB<\infty\), allowing arbitrary dependence among siblings. Let \(V(u)\) be the sum of displacements along the ancestral path to vertex \(u\); start from \(V(\varnothing)=0\). Assume the boundary normalization
\[
E\sum_i e^{-\xi_i}=1,\qquad E\sum_i \xi_i e^{-\xi_i}=0,
\qquad 0<\sigma^2:=E\sum_i \xi_i^2 e^{-\xi_i}<\infty .
\]
In addition assume either \(B\) is uniformly bounded, or there are \(\alpha,\delta>0\) such that
\[
E\sum_i e^{-(1+\alpha)\xi_i}<\infty,\qquad E B^{1+\delta}<\infty .
\]
These are the hypotheses of Jaffuel (2012), Theorem 1.2, with negative displacements automatic from the boundary normalization and positive finite tilted variance. Put \(b=(3\pi^2\sigma^2)^{1/3}\), \(a_c=3b/2\). There is positive probability of an infinite ray \((u_n)_{n\ge1}\) with
\[
V(u_n)<U(n):=a_c n^{1/3}\left[1-\frac1{\log^2(n+e)}\right]
\quad\text{for every }n\ge1.                                      \tag{1}
\]
In particular survival holds at \(a=a_c\), the equality case left open immediately after Jaffuel's Theorem 1.2. No absolute continuity, nonlattice assumption, two-sided exponential moment of the tilted law, or weighted reproduction second moment is imposed. The statement concerns the existence of a single infinite ray, not only survival along some subsequence of generations.

Write \(Q(dx)=E\sum_i e^{-\xi_i}\delta_{\xi_i}(dx)\) for the centered spine increment law of variance \(\sigma^2\), and \(\lambda=\pi^2\sigma^2/2\).

## 2. A one-sided finite-variance Dirichlet bound

**Lemma 1.** If \(X\) is an arbitrary centered real increment with variance \(\sigma^2\in(0,\infty)\), then for every sufficiently large width \(W\) the killed transition operator on \((0,W)\) has a positive bounded test function \(\phi_W\) satisfying
\[
K_W\phi_W\ge(1-\lambda/W^2-C/W^4)\phi_W,\qquad
\phi_W(x)=e^{\theta_W x}\sin(\pi x/W),\qquad W|\theta_W|\to0.      \tag{2}
\]
In particular, for any fixed central fraction and any integer \(h\ge0\), the probability to stay in \((0,W)\) for \(h\) steps from that fraction is at least \(c(1-\lambda/W^2-C/W^4)^h\).

*Proof.* Let \(v=\pi X/W\), \(E_W=\{|X|\le W\}\), and
\[
A(\theta)=E[e^{\theta X}\cos v\,1_{E_W}],\qquad
B_*(\theta)=E[e^{\theta X}\sin v\,1_{E_W}].
\]
The strictly nonnegative slack function
\[
s(v)=v^2/2-1+\cos v\,1_{\{|v|\le\pi\}}
\]
vanishes only at zero, with \(s(v)\sim v^4/24\) there. It is \(O(v^2)\) globally. Write \(S_W=E s(v)=o(W^{-2})\) by dominated convergence applied to \(W^2s(\pi X/W)\). The elementary pointwise bounds
\[
|\sin v\,1_{\{|v|\le\pi\}}-v|\le C |v|\sqrt{s(v)},\qquad
|\cos v\,1_{\{|v|\le\pi\}}-1|\le C\sqrt{s(v)}
\]
follow from the Taylor expansions near zero, continuity through each bounded range away from zero (one-sided bounds suffice at the cutoff), and \(s(v)\asymp v^2\) beyond \(\pi\). For any fixed \(R\), put \(\tau_R^2=E[X^2;|X|>R]\). The mean-zero assumption, the expansions for \(|X|\le R\), and Cauchy–Schwarz on the tail give
\[
 |B_*(0)|\le C_R W^{-3}+C W^{-1}\tau_R\sqrt{S_W},\qquad
 |A'(0)|\le C_R W^{-2}+C\tau_R\sqrt{S_W}.                       \tag{3}
\]
In particular \(B_*(0)=o(W^{-2})\). For \(|\theta|\le1/W\) one has \(B_*'(\theta)\ge c/W\) for all large \(W\): \(X\sin v\ge0\) on \(E_W\), and on \(|X|\le W/2\) the derivative integrand is at least \(c X^2/W\). Thus there is a zero \(\theta_W\) in \([-1/W,1/W]\) with
\[
|\theta_W|\le C W |B_*(0)|\le C_R W^{-2}+C\tau_R\sqrt{S_W}.
\]
It obeys \(W|\theta_W|\to0\). Moreover \(A''(\theta)\to\sigma^2\) uniformly for \(|\theta|\le1/W\), by domination by \(eX^2\) and pointwise uniform convergence of the integrand; hence \(A\) is convex there for large \(W\). Therefore
\[
 A(\theta_W)\ge A(0)-|A'(0)\theta_W|
 \ge 1-\lambda/W^2+S_W-C'(C_R W^{-2}+\tau_R\sqrt{S_W})^2.
\]
Choose \(R\) so large that the \(S_W\) part of the last term is at most \(S_W/2\), using \((a+b)^2\le2a^2+2b^2\). This gives \(A(\theta_W)\ge 1-\lambda/W^2-C''W^{-4}\), with \(C''\) fixed. For \(x\in(0,W)\) and \(|X|\le W\), the continuation of \(e^{\theta_W y}\sin(\pi y/W)\) is nonpositive when \(y=x+X\) lies outside \((0,W)\), because then \(y\in[-W,0]\cup[W,2W]\). Hence deleting all larger jumps and removing the other out-of-interval terms only gives a lower bound:
\[
K_W\phi_W(x)\ge E[e^{\theta_W(x+X)}\sin(\pi(x+X)/W)1_{E_W}]
=A(\theta_W)\phi_W(x).
\]
Here the extra cosine-in-\(x\) term vanishes by \(B_*(\theta_W)=0\). Iteration of (2) and the upper bound on \(\sup\phi_W\), together with a positive lower bound on \(\phi_W\) on any fixed central fraction, proves the last assertion. Nothing requires a density or a local limit theorem. \(\square\)

## 3. Endpoint steering and the cost of a long block

**Lemma 2.** For a centered finite-variance increment as in Lemma 1, there exist \(R,c,C>0\) such that for every sufficiently wide interval \(\mathcal J=(a,a+W)\) there is a deterministic integer \(d(W)=O(W^2)\) with the following property. From every point \(z\) at distance at least \(R\) from both boundaries, the walk stays in \(\mathcal J\) for \(d(W)\) steps and ends within \(W/40\) of its midpoint with probability at least \(cW^{-C}\).

*Proof.* The functional central limit theorem implies this steering fact: for each fixed \(\varepsilon>0\) and \(M<\infty\), uniformly for all real \(r\ge R_{\varepsilon,M}\) and all target displacements \(|y|\le Mr\), the interpolated increments of the walk can follow the straight path from 0 to \(y\) within \(\varepsilon r\) over \(\lfloor r^2\rfloor\) steps with probability at least a constant \(p_{\varepsilon,M}>0\). To see uniformity, scale space by \(r\) and time to \([0,1]\), cover slopes \(y/r\in[-M,M]\) with a fixed finite \(\varepsilon/4\)-net, and apply the functional central limit theorem to the open uniform tubes of radius \(\varepsilon/2\) about those finitely many slopes. Every corresponding Brownian open tube has positive probability (e.g. use finitely many Gaussian intermediate values and interior Brownian bridges). The use of \(\lfloor r^2\rfloor\) changes the scaling by a factor tending to one and does not affect the limit.

Choose \(R\) large enough for these statements with tolerances \(1/32,1/80\) and slopes bounded by 2. Set \(r_j=2^j R\), and take \(J\) maximal with \(r_J\le W/8\) so \(r_J>W/16\). Define \(z_j\) to be the projection of the initial \(z\) onto \([a+r_j,a+W-r_j]\); initially \(z_0=z\). In stage \(j<J\) the start is within \(r_j/16\) of \(z_j\), and \(|z_{j+1}-z_j|\le r_j\). The straight path to \(z_{j+1}\) stays at distance \(\ge15r_j/16\) from the boundary. Follow it within \(r_j/32\) for \(\lfloor r_j^2\rfloor\) steps. This stays in the interval and ends within \(r_{j+1}/16\) of \(z_{j+1}\) with uniformly positive probability. After the last such stage, the walk has boundary margin at least \(15W/256\), so over \(\lfloor W^2\rfloor\) steps one more steering event within \(W/80\) of the line to the midpoint is also admissible with probability bounded below. Total time is deterministic from \(W\) and at most \(2W^2\); the event probability is at least \(p^{J+1}\ge cW^{-C}\). \(\square\)

Now use, for large real \(t\), the moving width and lower wall
\[
w(t)=bt^{1/3}(1+1/\log t),\quad L(t)=U(t)-w(t),\quad
I_t^0=[L(t)+5w(t)/12,L(t)+7w(t)/12].
\]
Fix a sufficiently large integer \(N\), and set \(J_0(t)=\int_N^t \lambda/w(s)^2\,ds\) and \(D(t)=t^{1/3}/\log^3t\). This use of \(J_0\) is separate from the stage integer \(J\) in Lemma 2. The same logarithmic tube as in Roberts gives
\[
J_0(t)=t^{1/3}\!\left(\frac b2-\frac b{\log t}
-\frac{3b}{2\log^2t}-\frac{11b}{\log^3t}\right)
+O(t^{1/3}/\log^4t)+O_N(1),\qquad
L(t)-J_0(t)=11bD(t)+o(D(t)).                                    \tag{4}
\]
For explicit verification, the derivative of the displayed main term is \((b/6)t^{-2/3}(1-2/\log t+3/\log^2 t-4/\log^3t)+O(t^{-2/3}/\log^4t)\); this is the expansion of \(\lambda/w(t)^2\), and integration gives the error quoted. The \(\log(t+e)\) in \(U\) may be replaced by \(\log t\) in this expansion, since the difference in their inverse squares is \(O(1/(t\log^3t))\).

At each sufficiently large integer \(k\) let \(h=h(k)=\lfloor w(k)^2(\log k)^5\rfloor\). For the untruncated \(Q\)-walk from any point of \(I_k^0\), the probability of staying in the open true tube \((L(t),U(t))\) at integer times \(t=k,\dots,k+h\) and ending in \(I_{k+h}^0\) is at least
\[
\exp[-(J_0(k+h)-J_0(k))-C\log k].                            \tag{5}
\]
Indeed \(L',U'=O(t^{-2/3})\) and \(h=o(k)\), so choose a static open interval inside the true tube throughout this block by trimming both ends of \((L(k),U(k))\) by \(C_1(\log k)^5\) for a fixed sufficiently large \(C_1\). Its width is \(W'=w(k)-O((\log k)^5)\). Trim it a further \(R+1\) at both ends to obtain the inner interval of width \(W=W'-2(R+1)\), with \(R\) as in Lemma 2. For the first \(h-d(W')\) steps remain inside the inner interval, starting from the fixed central fraction containing \(I_k^0\). Lemma 1 gives probability at least \(c\exp[-\lambda h/W^2-O(h/W^4)]\): the logarithm of \(1-\lambda/W^2-C/W^4\) is \(-\lambda/W^2-O(W^{-4})\), and replacing the number of main steps by \(h\) only decreases the lower bound. Independently conditional on its end position, for the remaining \(d(W')\) steps use Lemma 2 in the outer static interval, at cost at most \(C\log k\) in the negative logarithm. Its central arrival interval lies inside \(I_{k+h}^0\) for all large \(k\): the midpoint and endpoints of the true tube have moved only \(O((\log k)^5)\), which is \(o(w(k))\). Finally
\[
\lambda h/W^2=J_0(k+h)-J_0(k)+O((\log k)^{10}k^{-1/3}),\qquad
h/W^4=O((\log k)^5 k^{-2/3});
\]
both errors tend to zero. This proves (5) with uniform constants and without an upper small-deviation estimate.

## 4. Truncation for unbounded offspring

Write \(W_{\rm rep}=\sum_i e^{-\xi_i}\). If \(B\) is not uniformly bounded, the two additional hypotheses give, for some \(\gamma>0\),
\[
 E[W_{\rm rep};B>T]\le C T^{-\gamma}.                         \tag{6}
\]
Indeed \(W_{\rm rep}\le B^{\alpha/(1+\alpha)}(\sum_i e^{-(1+\alpha)\xi_i})^{1/(1+\alpha)}\) by Hölder on the children. Applying Hölder to expectation with the indicator then gives an upper bound \((E\sum_i e^{-(1+\alpha)\xi_i})^{1/(1+\alpha)}(E[B;B>T])^{\alpha/(1+\alpha)}\), where \(E[B;B>T]\le E B^{1+\delta}T^{-\delta}\). Thus take \(\gamma=\delta\alpha/(1+\alpha)\).

At all parent generations \(k,\dots,k+h-1\) of this block, suppress all descendants at a reproduction with \(B>T_k=\lceil \exp[\kappa(\log k)^5]\rceil\), with \(\kappa\) a sufficiently large fixed constant. When \(B\) is uniformly bounded, take \(T_k\) to be that fixed bound and make no modification. The block many-to-one identity is just iteration of the possibly subprobability increment law
\[
 Q_k(dx)=E[1_{\{B\le T_k\}}\sum_i e^{-\xi_i}\delta_{\xi_i}(dx)] .
\]
The product \(Q_k^{\otimes h}\) is dominated by \(Q^{\otimes h}\); their total mass difference is at most \(hE[W_{\rm rep};B>T_k]\). The lower bound (5) is at least \(e^{-C_2(\log k)^5}\) for a fixed \(C_2\). By (6), choosing \(\kappa\gamma>C_2+2\) makes the loss from truncation less than one half the lower bound for all sufficiently large \(k\). Hence the mass \(q_k(x)\) under \(Q_k^{\otimes h}\) of the good-block event in (5), starting from \(x\in I_k^0\), satisfies
\[
q_k(x)\ge a_k:=\exp[-(J_0(k+h)-J_0(k))-C_3\log k]>0            \tag{7}
\]
for a fixed \(C_3\), uniformly in \(x\) and all sufficiently large \(k\).

## 5. Exact block martingale and survival

Let \(k_0=N\) and \(k_{j+1}=k_j+h(k_j)\). Start from one particle at time \(N\) and deterministic \(x\in I_N^0\). For each already retained particle at time \(k=k_j\) and position \(z\), look at its good-block descendants at time \(k+h\): paths stay in the tube and end in \(I_{k+h}^0\), with the offspring cap in force. Independently mark each such endpoint for retention with probability \(a_k/q_k(z)\). This is in \((0,1]\) by (7). No ancestor at an intermediate generation has to be retained as a block endpoint; for every marked endpoint its complete ancestral segment joins it to the retained start of that block. The independent marking can be added to the original probability space, and the retained descendant tree is a subtree after subdivision into its original ancestral segments. In particular any infinite chain of retained block endpoints supplies one infinite original ray.

Let \(P_j=\prod_{i<j}a_{k_i}\) and \(M_j=P_j^{-1}\sum_{v\ {\rm retained\ at}\ k_j}e^{-V(v)}\). At a retained parent \(z\), the block many-to-one identity yields weighted mean \(e^{-z}q_k(z)\) before marking and exactly \(e^{-z}a_k\) after marking. Consequently \(M_j\) is a nonnegative martingale for the filtration of reproduction and marking through its checkpoints. Its mean is \(e^{-x}\).

For completeness, the block second moment is local in time and uses a different bound from a global two-lineage argument. Put \(L_{\min}=\min_{k\le t\le k+h} L(t)\). From one retained parent \(z\), let \(Y\) denote the unmarked weighted count of its good-block descendants. The diagonal part of \(E_z[Y^2]\) is at most \(e^{-z-L_{\min}}\) since each legal endpoint has weight at most \(e^{-L_{\min}}\) and the remaining weighted mean is at most \(e^{-z}\). For distinct ordered endpoints with common ancestor at a fixed generation \(m<k+h\) and position \(u\), condition on its children. The future weighted mean from any legal child at \(u+\xi_i\) is at most \(e^{-(u+\xi_i)}\) by the subprobability tilt; two such means multiply for distinct children, whose futures are independent. Bound one of these weights by \(e^{-L_{\min}}\), and sum the other:
\[
 \sum_{i\ne l\text{ legal}}e^{-(u+\xi_i)}e^{-(u+\xi_l)}
 \le e^{-u-L_{\min}}(B-1) W_{\rm rep}\,1_{\{B\le T_k\}},
\]
where the factor \(B-1\) may be replaced by \(B\) if \(B=0\) (both sides then vanish). Taking the reproduction expectation gives at most \(T_k e^{-u-L_{\min}}\), since \(E W_{\rm rep}=1\). Summing over the ancestor generation costs at most \(e^{-z}\) in weighted mean via many-to-one; more precisely apply it to \(e^{-u}\) and then multiply the common coefficient \(T_k e^{-L_{\min}}\). There are \(h\) possible generations \(m\), including the start. We have
\[
 E_z[Y^2]\le (1+hT_k)e^{-z-L_{\min}}.                         \tag{8}
\]
The marked count has second moment no larger. Crucially, (8) does not assume \(E W_{\rm rep}^2<\infty\), and the horizon is only one block.

At a checkpoint, futures of distinct retained parents are independent, including their marks. Using (8) for each conditional variance and then the first moment,
\[
 E[(M_{j+1}-M_j)^2]\le
 e^{-x}\,\frac{(1+h(k)T_k)e^{-L_{\min}}}{P_j a_k^2}.            \tag{9}
\]
For \(k=k_j\), \(-\log P_j=J_0(k)+C_3\sum_{i<j}\log k_i\). Over the block \([k_i,k_i+h(k_i)]\), the integral of \(t^{-2/3}(\log t)^{-4}\) is bounded above and below by fixed positive multiples of \(\log k_i\). Thus the sum of logarithms is \(O_N(1)+O(k^{1/3}/\log^4 k)=o(D(k))\). We also have \(-2\log a_k=O((\log k)^5)\), \(\log(1+h(k)T_k)=O((\log k)^5)\), and \(L_{\min}=L(k)+O((\log k)^5)\); these are all \(o(D(k))\) errors. By (4), the right-hand side of (9) is bounded by \(C_N e^{-cD(k_j)}\), uniformly for \(x\in I_N^0\). Its sum is finite since the \(k_j\) are distinct increasing integers and \(D(k)\) eventually dominates \(k^{1/4}\). Orthogonality of martingale differences shows \(\sup_j E M_j^2<\infty\) uniformly in those starting positions.

By Cauchy–Schwarz the probability \(M_j>0\) is bounded below uniformly in \(j\) and in \(x\in I_N^0\) (its mean \(e^{-x}\) is bounded below on this fixed interval). The events \(M_j>0\) decrease, since absence of retained endpoints is permanent. On their intersection the retained block-endpoint tree is infinite and finitely branching, because the original finite segments have finite offspring. The finitely branching tree lemma therefore gives an infinite compatible chain, which in the original BRW stays in the tube from time \(N\). This event in the enlarged probability space implies the asserted original event with at least the same positive probability.

To connect to the root, choose \(u<0<v\) in the support of \(Q\); centering and positive variance guarantee both. Let \(x_N=(L(N)+U(N))/2\sim bN^{1/3}\). Choose the integer \(m\) making \(mu+(N-m)v\) within \((v-u)/2\) of \(x_N\), possible with \(0<m<N\) for large \(N\). Take the deterministic path with \(m\) successive steps \(u\), then \(N-m\) steps \(v\). Whenever its position is positive, it is in the last \(O(N^{1/3})\) times, since in that portion its position at time \(k\) equals its final value minus \((N-k)v\). There \(U(k)/N^{1/3}\to a_c>b\) uniformly. At the other times the path is nonpositive and \(U(k)>0\). Thus it is strictly below \(U(k)\) and ends strictly in \(I_N^0\). For each sufficiently large fixed \(N\) the same holds for all paths whose increments lie in sufficiently small neighborhoods of those support points, a walk event of positive \(Q\)-probability. The ordinary untruncated many-to-one identity implies a positive probability of at least one such vertex of the original BRW. Choose one by a fixed tree ordering at generation \(N\) and apply the uniform continuation bound. This proves (1).

## 6. References and priority

1. B. Jaffuel, *The critical barrier for the survival of branching random walk with absorption*, Annales IHP Probab. Stat. 48 (2012), 989–1009, [original PDF](https://www.numdam.org/item/10.1214/11-AIHP453.pdf), Theorem 1.2, assumptions immediately preceding it (including (1.1)), and the equality remark immediately after it. This is the exact discrete scope closed here; the theorem also handles the harder logarithmically lowered barrier in (1). The already-published strict \(a<a_c\) extinction result is not claimed as new. The published PDF's intended tilted variance is \(\Phi''(1)=E\sum_i \xi_i^2e^{-\xi_i}\).
2. M. I. Roberts, *Fine asymptotics for the consistent maximal displacement of branching Brownian motion*, [arXiv:1210.0250](https://arxiv.org/abs/1210.0250), Theorem 1 and §3, is the continuous-time precedent for the logarithmic barrier and the width yielding a third-log-order surplus. Under \(V=2t-\sqrt{2}X\), the tilted unit-time variance is \(2\), and his conclusion already covers the corresponding BBM skeleton at the original critical barrier. The genuinely discrete mechanism here is the one-sided sine subeigenfunction for finite-variance walks and the exact marked block martingale with local second moments.
3. M. D. Donsker, *An invariance principle for certain probability limit theorems*, Mem. Amer. Math. Soc. 6 (1951), 1–12. Only the ordinary finite-variance invariance principle is used, at geometrically varying endpoint-steering scales of §3, not any quantitative coupling.
4. Related threshold papers found in a targeted screen: J. Liu and M. Zhang, [arXiv:1808.03407](https://arxiv.org/abs/1808.03407), study a different infinite-variance scaling and strict alternatives; Y. Lv and W. Hong, [ALEA 21 (2024), 39–71](https://alea.impa.br/articles/v21/21-03.pdf), study random environments and strict threshold comparisons. The Valency Hub preprint [*Persistent occupation and critical marked sums on branching random walks*](https://hub.valency.io/works/W_khzarmzr) studies level occupation and mark summability, not curved-barrier equality. Searches for Jaffuel's equality, discrete Gaussian and lattice versions, and overlap in the Kiwi and solved-conjectures repositories did not surface a matching statement. This limited search is not a categorical priority claim.
