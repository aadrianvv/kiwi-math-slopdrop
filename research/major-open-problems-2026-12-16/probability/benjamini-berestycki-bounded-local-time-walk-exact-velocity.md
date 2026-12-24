# The exact speed of the bounded-local-time random walk and its Brownian limit

For a simple symmetric random walk \(S\) on \(\mathbb Z\) started at 0, let \(\tau_r\) be the first hit of \(r>0\), and let \(B_r^{(L)}\) be the event that every site is visited at most \(L\) times up to \(\tau_r\), counting times \(1,\ldots,\tau_r\) but not time 0. Let \(Q_L\) be the limit of \(P(\cdot\mid B_r^{(L)})\). This is exactly [Benjamini–Berestycki, *Random paths with bounded local time* (2010), Theorem 5 and definition of \(B_r\), printed p.822](https://ems.press/content/serial-article-files/31728#page=4). They proved that the limiting walk has an almost-sure velocity \(\gamma(L)>1/L\) (for \(L\ge2\)); their abstract explicitly leaves its value unknown. The [2008 preprint, §3(1), PDF p.5](https://arxiv.org/pdf/0805.3326v2#page=5) expressly asks for the finite-cap exact speed and states the large-cap equivalent (3) as **Conjecture 5**. The same conjecture is in v1; the numbered section was not retained in the journal paper.

**Finite cap.** Define a real symmetric \(L\times L\) matrix, indexed by \(0,\ldots,L-1\), by
\[
 K_L(i,j)=\mathbf1_{\{i+j\le L-1\}}\binom{i+j}{j}2^{-(i+j+1)}.
\tag{1}
\]
If \(h_L>0\) is its normalized Perron eigenvector, \(\sum_i h_L(i)^2=1\), then
\[
 \boxed{\quad \gamma(L)=\frac{1}{1+2\sum_i i\,h_L(i)^2}.\quad}
\tag{2}
\]
For example \(\gamma(2)=(4+\sqrt2)/7\), and for \(L=1\) the formula gives 1.

**Growing cap.** With \(j_{0,1}\) the first positive zero of \(J_0\),
\[
 \boxed{\quad \lim_{L\to\infty}L\,\gamma(L)
       = \frac{3j_{0,1}^2}{j_{0,1}^2-2}
       =\gamma_0=4.5860\ldots .\quad}
\tag{3}
\]
This is the speed in the **first-passage conditioned** Brownian model of Benjamini–Berestycki, not the different deterministic-time conditioned Brownian velocity. The result concerns the limits in the given order (first \(r\to\infty\) defining \(Q_L\), then \(L\to\infty\) for the velocity).

The untruncated spatial downcrossing chain is classical discrete Ray–Knight theory (Knight; see the primary transfer-matrix form in [van der Hofstad–Klenke, (2.1) and §3.1](https://www.staff.uni-mainz.de/klenke/papers/hk.pdf#page=19), following van der Hofstad–den Hollander–König). Their soft-polymer eigenvalue methods are related but use different weights and conditioning. [Sakhanenko–Foss (2017)](https://geodesic.mathdoc.fr/item/SEMR_2017_14_a51/) and [Foss–Sakhanenko (2020)](https://arxiv.org/abs/2007.05165) extend regenerative theory to much broader local constraints. We use the exact cap and original stopping convention, identify the **actual total** downcrossing chain under \(Q_L\), and prove convergence of the cap-dependent Perron eigenvectors. A targeted search found the cited antecedents but not (2) or (3) in this hard-cap first-passage model.

## 1. Finite cap: transfer matrix and genuine infinite-path counts

Under the walk stopped at \(\tau_r\), write \(D_x^{(r)}\) for the number of steps from \(x\) to \(x-1\); \(D_r^{(r)}=0\). Construct the usual walk from independent stacks of fair direction bits at every site. The number of right steps out of a site \(x\) equals \(D_{x+1}^{(r)}+1\) for \(0\le x<r\) by nearest-neighbor net flux, and \(D_{x+1}^{(r)}\) for \(x<0\). Its last departure, if any, is rightward. Thus the left steps at \(x\) tally the failures before this specified number of right successes in that site's stack. Descending from \(r-1\), the success count is determined by earlier (higher-site) stacks, so the failures are independent geometric sums conditionally on it. For \(1\le x<r\) this gives
\[
 P(D_x^{(r)}=j\mid D_{x+1}^{(r)}=i)
   =P(i,j):=\binom{i+j}{j}2^{-i-j-1},\qquad i,j\ge0.
\tag{4}
\]
Each individual geometric failure count has mean 1 and variance 2 and takes values \(0,1,\ldots\).

For \(1\le x<r\), total visits to \(x\) equal its departures and are \(D_x^{(r)}+D_{x+1}^{(r)}+1\). Hence the cap imposes exactly (1) for the transitions from \(r\) down to 1. At \(0\) the visit count is \(D_0^{(r)}+D_1^{(r)}\) because the time-0 visit is excluded; for \(x<0\) the visit count is \(D_x^{(r)}+D_{x+1}^{(r)}\). The negative-side and origin restrictions consequently give a terminal weight \(w_L(i)\in(0,1]\) depending only on \(D_1^{(r)}=i\), not on \(r\): the remaining lower-site stacks are independent and have the described conditional success counts. It is positive because all \(i+1\) necessary right departures from 0 can occur without any left departure, leaving no negatively indexed sites visited and all constraints valid. The one visit to \(r\) always satisfies the cap.

By symmetry of (1), for \(r\ge m\) the unnormalized weight of \(D_1^{(r)}=i_1,\ldots,D_m^{(r)}=i_m\) is
\[
 w_L(i_1)\prod_{x=1}^{m-1}K_L(i_x,i_{x+1})\,(K_L^{r-m})(i_m,0).
\]
The matrix is primitive (every state connects to 0 and \(K_L(0,0)>0\)). Its Perron limit therefore yields a limiting Markov count field \(D_1,D_2,\ldots\) with initial law proportional to \(w_L(i)h_L(i)\), and transition
\[
 P_L(i,j)=\frac{K_L(i,j)h_L(j)}{\lambda_L h_L(i)} .
\]
This irreducible chain has invariant probability \(h_L(i)^2\) by symmetry.

It is necessary to check that the limit field really measures the counts of the infinite path, rather than counts from excursions escaping to infinitely late time. Take a joint subsequential limit of the whole walk and these count marks (pad \(D_x^{(r)}=0\) above \(r\)). The path marginal is \(Q_L\) by Theorem 5 and the positive count-field marginal is the chain just determined; existence of the joint subsequence follows from path tightness and compactness of the fixed-cap mark product. For any \(m>x\ge1\), in the stopped walks, on \(D_m^{(r)}=0\), all the downcrossings at \(x\) occur by \(\tau_m\): after the first hit of \(m\) the path cannot step below \(m\) before \(\tau_r\). Impose \(\tau_m\le T\) to make this equality and the no-downcrossing assertion through any fixed time \(T'\ge T\) finite-prefix statements, and take \(r>T'\). They pass to the joint limit. Next take countably many \(T,T'\to\infty\); under \(Q_L\) each \(\tau_m\) is finite by Theorem 5. The chain visits state 0 infinitely often; choosing such an \(m>x\) proves that \(D_x\) is the actual total downcrossing count on the infinite path. The first such positive zero also ensures that the finitely long preceding path accounts for all nonpositive-site downcrossings. For \(L=1\), the same conclusion follows directly: a path to positive \(r\) with no allowed repeat outside the initially uncounted origin can only have an initial negative excursion of length 2 or no negative excursion, followed by increasing steps.

For any arbitrarily large zero-mark level \(r\) of this true count field, the exact clock is
\(\tau_r=r+2\sum_{x<r}D_x\), where \(D_x\) for nonpositive \(x\) are actual totals. Such \(r\) intercept all downcrossings from sites below \(r\) and none from above, because after \(\tau_r\) there is no downward step from \(r\). The chain ergodic theorem gives \(\tau_r/r\to1+2\sum i h_L(i)^2\) along these levels. The existing almost-sure velocity under \(Q_L\), evaluated on this clock subsequence, is exactly (2).

## 2. The hard cutoff under diffusion scaling

For this part (4) is the unrestricted Markov matrix on the nonnegative integers. Realize \(Y_{k+1}=\sum_{j=1}^{Y_k+1}G_{k,j}\) with independent geometric failure counts \(G\) of mean 1. Thus this is critical branching with one additional parent each generation. From any initial states \(i_L/L\to y\ge0\), the process \(Y_{\lfloor Lt\rfloor}/L\) converges on fixed time intervals to
\[
 dZ_t=dt+\sqrt{2Z_t}\,dW_t,\qquad Z_0=y,
\tag{5}
\]
the squared radius of two-dimensional standard Brownian motion divided by 2. For detail, conditionally on \(Y_k=i\), the increment has mean 1, second moment \(2i+3\), and fourth moment \(O((i+1)^2)\), by the independent centered geometric sum. Compact containment follows from the nonnegative submartingale maximal inequality and \(E_iY_k=i+k\). On the process stopped upon exceeding \(RL\), the martingale bracket on a time interval of length \(\delta\) is bounded in expectation by \(C_R(\delta+1/L)\) after scaling, and the drift is bounded by \(\delta+1/L\). The fourth moment gives vanishing maximal scaled jumps by a union bound on \(O(L)\) steps below the cutoff. These give the usual stopping-time tightness test, and Taylor expansion on compact states gives limiting generator \(\partial_y+y\partial_{yy}\) (the summed third-order error is \(O_R(L^{-1/2})\)). The martingale problem is unique: the bounded backward solutions \((1+\theta t)^{-1}\exp(-\theta y/(1+\theta t))\), \(\theta>0\), identify all conditional transition Laplace transforms by localization. The radial Brownian motion gives one solution. Removing the containment cutoff proves (5).

For every fixed positive time \(t\) and any bounded continuous test of the terminal location, the transition \(K_L^{\lfloor Lt\rfloor}\) converges along scaled initial states below \(1/2\) to (5) killed at \(1/2\). In fact discrete survival is precisely the constraint \(Y_k+Y_{k+1}\le L-1\) on every step. Its maximal adjacent average, scaled by \(L\), differs from the maximal scaled \(Y_k\) by at most half the maximal scaled jump. By functional convergence to continuous paths, survival therefore converges wherever the limiting maximum is not exactly \(1/2\). That equality has probability zero: a hit strictly before \(t\) is immediately followed by crossing (the diffusion is nondegenerate near \(1/2\)), and the endpoint at time \(t\) has a density. For an initial state below the threshold this argument proves the stated killed convergence, also for tests with discontinuities on a terminal-law-null set. For \(y>1/2\) survival probability tends to zero already in the first step, since the conditional mean is \(i_L+1\) and the variance \(2(i_L+1)\). No boundary-layer approximation at \(1/2\) is assumed.

## 3. Perron eigenvector convergence and speed

Two unrestricted discrete kernel facts will control states near 0 and the hard wall. The offspring generating function is \(\psi(s)=1/(2-s)\), with
\(\psi^{\circ m}(s)=(1+(m-1)(1-s))/(1+m(1-s))\). The descendants of the additional parents give, after \(m\) steps, an independent geometric immigration component with generating function
\(\prod_{j=1}^m\psi^{\circ j}(s)=1/(1+m(1-s))\).
In particular
\[
 \sup_{i,j\ge0}P^m(i,j)\le\frac1{m+1},\qquad
 d_{\rm TV}(P^m(i,\cdot),P^m(i',\cdot))
 \le \frac{|i-i'|}{m+1}.
\tag{6}
\]
The latter bound couples common immigrants and initial ancestors; the extra initial ancestors each have a surviving lineage with probability \(1-\psi^{\circ m}(0)=1/(m+1)\).

Let \(H_L(y)=\sqrt L\,h_L(\lfloor Ly\rfloor)\) on \(0\le y<1\). Then \(\|H_L\|_{L^2[0,1]}=1\). The quantities \(\lambda_L^L\) are bounded below away from zero: take a nontrivial compact interval strictly inside \((0,1/2)\) and the indicator vector on its corresponding states. The Rayleigh quotient of \(K_L^L\) at this vector is bounded below by the uniformly positive probability, for (5) started in that interval, to survive for time 1 and return to the interval. This follows by killed diffusion convergence from any sequence of starting states in the interval and the positive continuous killed radial transition density there. The operator norm of \(K_L^L\) equals \(\lambda_L^L\). Now \(K_L^L\le P^L\) entrywise, its row sums are at most 1, and by (6) each entry is at most \(1/(L+1)\). The row \(L^2\)-bound and the eigenvector equation give a uniform bound on \(\|H_L\|_\infty\).

The \(H_L\)'s are asymptotically equicontinuous on compact subintervals strictly inside \((0,1/2)\). Fix a positive distance \(\delta\) below \(1/2\) and consider \(i/L,i'/L\le1/2-\delta\). Run \(m=\lfloor\epsilon L\rfloor\) steps with \(0<\epsilon<\delta/2\). The probability of violating the cap during these steps is \(O(\epsilon/\delta^2)+o(1)\) uniformly in these states: a violation forces some \(Y_k\ge L/2\), while its deterministic mean trend is at most \(i+m\); the centered martingale's variance at \(m\) is \(\sum_{k<m}2E(Y_k+1)=O(\epsilon L^2+L)\), so use its maximal inequality. Extend \(H_L\) as zero outside the state space, apply the eigenvector equation over these \(m\) steps, drop killing with error controlled by the preceding probability and the supremum bound, and compare the unrestricted expectations using (6). As \(\lambda_L^{-m}\) is bounded for \(m\le L\), this gives
\[
 |H_L(i/L)-H_L(i'/L)|
 \le C\bigl(|i-i'|/(m+1)+\epsilon/\delta^2+o(1)\bigr).
\tag{7}
\]
Taking first nearby starting points and then \(\epsilon\downarrow0\) proves the asserted equicontinuity (also for the piecewise-constant interpolation). Above \(1/2+\delta\), the one-step row-sum bound by Chebyshev and the eigenvector equation show \(H_L\to0\) uniformly; \(\lambda_L\) is bounded away from zero. Diagonal compactness on the interior plus the uniform supremum bound therefore yields, along subsequences, strong \(L^2[0,1]\) convergence to a nonnegative unit vector \(H\) supported in \([0,1/2]\). No mass can concentrate at the two endpoints.

To identify \(H\), take a subsequence also with \(\lambda_L^L\to\theta>0\), test against the restriction of any continuous \(\varphi\) to the mesh, and use symmetry of \(K_L^L\). By the killed convergence in §2, the action of \(K_L^L\) on that test tends, in \(L^2[0,1]\) by bounded convergence, to the time-one killed semigroup of (5), extended by zero above \(1/2\). Thus \(H\) is a nonnegative unit eigenfunction of this semigroup with eigenvalue \(\theta\). This is the radial Dirichlet heat semigroup on the planar unit disk, in the coordinate \(y=\tfrac12 r^2\) (Lebesgue measure \(dy=r\,dr\) is radial area up to a constant). Its strictly positive kernel has unique positive unit eigenfunction \(H(y)\propto J_0(j_{0,1}\sqrt{2y})\), with eigenvalue \(e^{-j_{0,1}^2/2}\). Pairing with that eigenfunction shows that every such \(\theta\) is this value, then simplicity identifies \(H\). Consequently the full sequences converge.

It now follows that \(\sum_i(i/L)h_L(i)^2\to\int yH(y)^2dy\), and (2) gives
\[
 L\gamma(L)\ \longrightarrow\
 \frac{\int_0^1 r J_0(j_{0,1}r)^2\,dr}
 {\int_0^1 r^3 J_0(j_{0,1}r)^2\,dr}.
\]
To evaluate the ratio put \(u(r)=J_0(j_{0,1}r)\), \(I_k=\int_0^1 r^k u(r)^2\,dr\), \(j=j_{0,1}\). In the ODE \(u''+u'/r+j^2u=0\), multiplication by \(r^3u\) gives \(\int r^3(u')^2=j^2 I_3+2I_1\); multiplication by \(r^4u'\) then gives \(u'(1)^2/2=3j^2 I_3+2I_1\). Multiplication by \(r^2u'\) gives \(u'(1)^2/2=j^2 I_1\). Thus \(I_3/I_1=(j^2-2)/(3j^2)\), proving (3) with the same first-passage Brownian velocity formula as in the original paper.