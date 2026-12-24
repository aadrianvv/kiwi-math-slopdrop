# The exact first-order Hausdorff error of an equally spaced Brownian hull grid

Let \(d\ge2\) be fixed and let \(X\) be standard Brownian motion, or a standard zero-to-zero Brownian bridge, on \([0,1]\) in \(\mathbb R^d\). Put \(K=\operatorname{conv} X([0,1])\), \(K_n=\operatorname{conv}\{X_{i/n}:0\le i\le n\}\), and \(H_n=d_H(K,K_n)\).

**Theorem.** For either process,
\[
 \sqrt{\frac{n}{\log\log n}}\,H_n
 \ \longrightarrow\ \sqrt{\frac{d-1}{2}}
 \quad\text{in probability and in every finite }L^p,\quad p>0 .
 \tag{1}
\]
The result concerns a fixed deterministic grid and a supremum over all support directions, not a single prescribed directional maximum. It does not assert an almost-sure limit, a second-order limit law, or an optimal adaptive sample count.

**Prior/scope.** In one prescribed direction, the exact \(n^{-1/2}\) discretization scale and limit law are classical [Asmussen–Glynn–Pitman (1995), §3](https://web.stanford.edu/~glynn/papers/1995/AGP95.html). [Eldan (2014)](https://arxiv.org/abs/1211.2443) approximates the hull with Poisson time samples and controls relative *volume* in growing dimension. Neither gives (1). Targeted searches for fixed-dimensional deterministic-grid Brownian-hull Hausdorff error or an iterated-logarithm sampling loss found no matching result. The continuous contact law in the companion manuscript supplies two pathwise inputs, not (1) itself.

## 1. A weighted bound for occupied intervals

Write \(\delta=1/n\), \(m=d-1\). On a block \(J=[a,a+\delta]\) of consecutive grid times in a Brownian-motion interval \([0,T]\), \(T\) an integer multiple of \(\delta\), \(T\le1\), put
\[
 L_1=a,\quad L_2=T-a-\delta,\quad M=\sup_{s\in J}|X_s-X_a|.
\]
Let \(C_J\) be the event that \(J\) contains a time at which the path hits the boundary of its hull on \([0,T]\), and let \(A_J\) be any event measurable in the local increments on \(J\). The argument of §1 of the companion contact-dimension proof gives the weighted form
\[
 \mathbb P(C_J\cap A_J)\le C_d
 \frac{\delta\,(\log(2+n))^m}{\sqrt{(L_1+\delta)(L_2+\delta)}}
 \mathbb E\big[(1+M/\sqrt\delta)^2\mathbf1_{A_J}\big].
 \tag{2}
\]
The same statement holds for \(C_J\) meaning either endpoint is on the boundary of the **sampled** hull within \([0,T]\), with \(M=|X_{a+\delta}-X_a|\) and \(A_J\) measured from that increment.

Here are the details that ensure both forms. The backward and forward outside increments based at \(a,a+\delta\) respectively form independent Brownian motions \(W_1,W_2\) of durations \(L_1,L_2\), independent of the local increments. On a bin \(j-1\le M/\sqrt\delta<j\), \(j\ge1\), put \(h=j^2\delta\). A witnessing normal \(u\) bounds the relevant outside projections above by \(2M\), in the sampled case at times \(kh\) because these are original grid steps relative to the respective endpoints. Prepend independent Gaussian first steps \(G_i\sim N(0,hI_d)\) to the samples \(W_i(0),W_i(h),\ldots,W_i(\lfloor L_i/h\rfloor h)\), by adding \(G_i\) to each. Given contact and the original path, with a fixed positive probability \(u\cdot G_i<-3\sqrt h\) for both chains, so their shifted joint hull does not absorb zero. Its nonabsorption event is independent of \(A_J\) and the bin. The two walks have \(q_i=1+\lfloor L_i/h\rfloor\) partial sums. By [Kabluchko–Vysotsky–Zaporozhets, GAFA 2017 Theorem 2.9, (21)–(22)](https://d-nb.info/1142178838/34#page=11), their nonabsorption probability is \(\le C_d(\log(2+q_1+q_2))^m/\sqrt{q_1q_2}\): factor out the constant term in the coefficient polynomial and bound the elementary symmetric coefficients in the odd reciprocals by powers of their sum. Their general position hypothesis holds for the nondegenerate Gaussian increments; a finite short regime is absorbed in the constant. Now use \(q_i\ge(1+L_i/h)/2\), \(h\ge\delta\), \(q_i\le1+n\), and sum the bin weights \(j^2\mathbb P(A_J,\text{bin }j)\). This proves (2).

The sum of the deterministic weights \(\delta/\sqrt{(L_1+\delta)(L_2+\delta)}\) over all blocks in \([0,T]\) is universally bounded: if \(T=l\delta\), it is \(\sum_{k=0}^{l-1}[(k+1)(l-k)]^{-1/2}\). To transfer the **summed** probability estimates from (2) to a zero-to-zero bridge on \([0,1]\), split at the grid time \(\lfloor n/2\rfloor/n\) and reverse the second chunk. The bridge is time-reversal invariant, and on either resulting prefix, of length at most \(2/3\) for \(n\ge3\), its density relative to Brownian motion is \(p_{1-T}(X_T,0)/p_1(0,0)\le3^{d/2}\). A full-path support point in a block is a support point for the chunk containing the block, whether for the path or for the sampled hull. The norm of the increment and the norm of the interpolation residual are invariant under reversing the block, so the summed bounds below hold unchanged up to a constant.

## 2. Upper bound and moment control

The error is the largest support-function gap because \(K_n\subset K\). A gap \(>x\sqrt\delta\) in a direction \(u\) is achieved at a path contact in a block \(J\). The linearly interpolated position at the same time lies in \(K_n\), so the norm supremum of the interpolation residual on that block is \(>x\sqrt\delta\). Thus apply (2) with \(A_J=\{R>x\}\), where \(R\) is the norm maximum of the residual divided by \(\sqrt\delta\). For motion the underlying increment divided by \(\sqrt\delta\) is a standard \(d\)-Gaussian \(Z\), independent of the standard Brownian bridge residual used in \(R\). Then \(M/\sqrt\delta\le |Z|+R\). For every \(\zeta>0\),
\[
 \mathbb E[(1+|Z|+R)^2\mathbf1_{R>x}]
 \le C_{d,\zeta}e^{-(2-\zeta)x^2},\qquad x\ge1,\quad 0<\zeta<2 .
\]
Indeed, a fixed spherical net with arbitrarily small radius detects some scalar projection of a point of norm \(x\) above \((1-\eta)x\); the standard bridge's scalar one-sided maximum has tail \(e^{-2x^2}\) by reflection. The union bound, integration of the squared tail weight, and independence of \(Z\) give the inequality by choosing \(\eta\) small and absorbing the polynomial. Summing (2) and using the prefix transfer gives for both models
\[
 \mathbb P(\sqrt n\,H_n>x)\le C_{d,\zeta} (\log(2+n))^m e^{-(2-\zeta)x^2}.
 \tag{3}
\]
For \(x=c\sqrt{\log\log n}\) with \(c>\sqrt{m/2}\), choose \(\zeta\) so that \((2-\zeta)c^2>m\). This proves the upper probability claim. Also (3) at, for example, \(\zeta=1\) gives a uniform Gaussian tail above a fixed \(d\)-dependent level for \(\sqrt{n/\log\log n}\,H_n\), for all sufficiently large \(n\). This will give all the asserted moment convergence once the probability limit is known.

## 3. Many distinct grid vertices have non-large outgoing increments

We use the following two almost-sure assertions of the companion contact law for either process: the angular-time pushforward \(\mu\) has exact local logarithmic exponent \(m\) at \(\mu\)-almost every time, and for \(\sigma\)-almost every \(u\) the unique continuous maximizing time \(T(u)\) obeys
\[
 u\cdot(X_{T(u)}-X_t)\ge b(u)|T(u)-t|\quad(0\le t\le1), \qquad b(u)>0.
 \tag{4}
\]
For the bridge the companion transfers (4) on a rational prefix containing all support times; on the remaining terminal segment the projection gap is strictly positive, by the uniform distance of that segment to the interior of the earlier hull. Equivalently shrink the sample-dependent \(b(u)\) to extend (4) there. We also use the ordinary sample Hölder bound with any fixed exponent \(\kappa\in(0,1/2)\) and finite sample constant \(C_X\ge1\).

Fix \(\epsilon>0\) small. For almost every path choose a positive spherical measure set \(U\) of directions with a common \(b(u)\ge b_0>0\), on which for \(0<r<r_0\) one has
\(\mu(B(T(u),r))\le(\log(1/r))^{-m+\epsilon/2}\)
with a common \(r_0>0\). These common parameters follow by countable exhaustion from the almost-everywhere assertions. Remove the finitely supported grid direction ties between **distinct** sampled points for every \(n\); these are a countable union of proper great subspheres for the fixed path. For each remaining \(u\), let \(T_n(u)\) be the first maximizing grid index divided by \(n\). A nearest grid point to \(T(u)\) and the Hölder estimate give a height loss at most \(C_X n^{-\kappa}\); maximality on the grid and (4) imply \(|T_n(u)-T(u)|\le b_0^{-1}C_X n^{-\kappa}\) on \(U\). Hence all directions of \(U\) assigned to a single grid index have their continuous maximizing times within \(2b_0^{-1}C_Xn^{-\kappa}\) of the continuous maximizing time of one representative direction. Their spherical measure is at most \(C_X'(\log n)^{-m+\epsilon/2}\), by the bound for that representative. Distinct attained grid indices correspond to distinct vertices (by choosing the first occurrence for coincident locations). Therefore the number of distinct grid vertices is almost surely at least \((\log n)^{m-\epsilon}\) for all sufficiently large \(n\); the positive random constants were absorbed by the slack \(\epsilon/2\).

Now discard the terminal index \(n\) if it represents a vertex, and for any fixed \(a_0>0\) discard each remaining representative index \(i\) whose increment on \(J_i=[i/n,(i+1)/n]\) has norm \(>a_0\sqrt{\delta\log\log n}\). Its sampled endpoint is a support point. The discrete form of (2) for this weight, summed and transferred to the bridge as needed, gives
\[
 \mathbb E[\#\text{ discarded for the increment test}]
 \le C_d(\log(2+n))^m e^{-(a_0^2/4)\log\log n}.
 \tag{5}
\]
Indeed \(\mathbb E[(1+|Z|)^2\mathbf1_{|Z|>y}]\le C_de^{-y^2/4}\) for a standard Gaussian \(Z\). For \(\epsilon<a_0^2/4\), Markov and the vertex lower bound give at least \(\tfrac13(\log n)^{m-\epsilon}\) remaining distinct index-cell pairs with probability tending to one. This event, the selection of the pairs and all their increments depend only on the sampled skeleton; the full path was used to prove the number of vertices is large, not to make the selection.

## 4. Independent hidden overshoots and the exact constant

Fix \(0<c<\sqrt{m/2}\). Choose \(a_0>0\) small and then \(\epsilon>0\) so that both \(\epsilon<a_0^2/4\) and \(2c(c+a_0)<m-\epsilon\). For each good index \(i\), choose a unit direction \(u_i\) exposing its grid vertex uniquely among distinct sampled locations, measurably using only the skeleton. One may take the first such direction in a fixed countable dense list, since the strict inequalities to the other finitely many distinct points describe a nonempty open cone. Use \(J_i\) on the right; the cells are distinct for all selected indices. Write \(H_i=h_{K_n}(u_i)\) and \(z_i=H_i-u_i\cdot X_{(i+1)/n}\), so \(0\le z_i\le a_0\sqrt{\delta\log\log n}\).

Conditionally on the skeleton, the interpolation residuals on all grid cells are independent centered \(\delta\)-duration vector bridges. For motion this is Gaussian increment independence and each residual's independence of its endpoint increment. For a standard bridge realized as \(X_t=W_t-tW_1\), the same cell residuals are literally unchanged by subtracting the affine path, and the bridge skeleton is a function of the motion skeleton, so they remain independent of it. The chosen \(u_i\) are then deterministic conditional on the skeleton. A scalar bridge from \(H_i\) to \(H_i-z_i\) crosses \(H_i+x\) with probability \(e^{-2x(x+z_i)/\delta}\) by reflection (the ratio of the reflected endpoint heat density to the free one). At \(x=c\sqrt{\delta\log\log n}\) this is at least \((\log n)^{-2c(c+a_0)}\), and any crossing forces a hull error above \(x\). On the event in §3, the conditional probability of no such crossing is at most
\[
 \exp\!\left[-\tfrac13(\log n)^{m-\epsilon-2c(c+a_0)}\right]\longrightarrow0 .
\]
This proves the lower probability bound up to every \(c<\sqrt{m/2}\). Together with (3), it proves (1), including all finite \(p>0\) by uniform integrability from the Gaussian tail.