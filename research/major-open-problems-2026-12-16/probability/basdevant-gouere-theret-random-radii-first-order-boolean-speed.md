# Exact dilute-speed asymptotic for Euclidean Boolean first-passage percolation with random radii

Fix \(d\ge2\), write \(\beta=2/(d+1)\), and let \(m(\nu)\in[0,1]\) be the Euclidean Boolean time constant for intensity \(dx\,\nu(dr)\) with zero travel cost inside the balls. Put
\[
 J(\nu)=\int_0^\infty \nu([r,\infty))^\beta r^{(d-1)/(d+1)}\,dr.
\]
For every finite nonzero radius measure \(\nu\) on \((0,\infty)\) with \(J(\nu)<\infty\), there exists a number \(K(\nu)\) such that
\[
 1-m(\lambda\nu)\sim K(\nu)\lambda^\beta
 \quad(\lambda\downarrow0),\qquad
 0<c_d J(\nu)\le K(\nu)\le C_d J(\nu)<\infty .                    \tag{1}
\]
In fact the estimates by dimension-only constants on \((1-m(\nu))/J(\nu)\) hold uniformly when \(J(\nu)\) is sufficiently small. If \(J(\nu)=\infty\), the [exact phase theorem](gouere-theret-boolean-first-passage-exact-tail-phase.md) gives \(m(\lambda\nu)=0\) at every \(\lambda>0\). Thus finite \(J\), not merely a moment of order \(d\), is exactly the scope of the nondegenerate dilute asymptotic. The constant in (1) is characterized by monotone marked-route limits below; no closed numerical expression or exchange of the two limits is asserted.

[Basdevant–Gouéré–Théret (2025), Theorem 2 and §6.5](https://arxiv.org/pdf/2402.07509#page=3) prove the exact dilute limit for a common deterministic radius, including the Euclidean exponent \(\beta\). Their model explicitly restricts to constant radii. The marked anisotropic rescaling below uses their mechanism, not a new proof of priority for the constant-radius case. The new conclusions concern arbitrary bounded and unbounded radii, with the exact tail threshold from the companion phase theorem. The unbounded-length estimate below modifies the Poisson refinement bound of [Baslingker–Spivak–Virág (2026), §2](https://arxiv.org/html/2611.24341v1#S2).

## 1. An unbounded-length excess-reward estimate

For a polygon \(P\) between two fixed endpoints at distance \(L\), let \(\ell(P)\) be its Euclidean length, and let \(W(P)\) be the sum of rewards on its distinct interior marked vertices. We allow all finite ordered sequences of distinct Poisson centers, including the empty sequence, with no length constraint. For a finite collection of dyadic levels, with rewards \(w_1>\cdots>w_q>0\), \(w_{i+1}\le w_i/2\), and independent Poisson intensities \(a_i\), set \(S=\sum_i(a_i w_i^d)^\beta\). If \(S\le c_d\) then
\[
 \mathbb E\sup_P\{W(P)-(\ell(P)-L)\}
          \le C_d SL+C_d w_1 .                                    \tag{2}
\]
In particular, for Poisson ball radii with measure \(\sigma\) restricted to radii at most \(R\), and actual rewards \(2r\), the left side is at most \(C_d J(\sigma)L+C_dR\) whenever \(J(\sigma)\le c'_d\). Round the reward up in each dyadic radius bin, apply (2) to finitely many bins and increase their union. The dyadic equivalence used here is \(J(\sigma)\asymp_d\sum_j(2^{dj}\sigma([2^j,2^{j+1})))^\beta\), obtained from geometric convolution and subadditivity of the power \(\beta\). Rounding changes only dimensional constants and yields a largest reward at most \(4R\). Monotone convergence applies to the nonnegative suprema, because all candidate sequences are finite. The same derivation shows \(\int r^d\sigma(dr)<\infty\) whenever \(J(\sigma)<\infty\).

Here are details on (2), where permitting arbitrarily long paths is important. For \(0<\gamma\le1\) and a unit vector \(e\),
\[
 \left\|\exp[-\tau(|\cdot|-(1-\gamma)e\cdot\,)]\right\|_1
             \le C_d\tau^{-d}\gamma^{-(d+1)/2},\qquad
 \left\|\exp[-\tau(|\cdot|-(1-\gamma)e\cdot\,)]\right\|_\infty=1 .
\]
This follows by polar integration, using \(\int_0^\pi u^{d-2}(\gamma+u^2)^{-d}du\) for the angular bound. When inserting \(k\) distinct new vertices of reward \(w\) and intensity \(a\) along an old edge of length \(D\), their conditional factorial integral with exponential reward factor and length penalty \(\varphi\) is at most
\[
 e^{\theta\varphi\gamma D}
       \big(a e^{\theta w} C_d(\theta\varphi)^{-d}\gamma^{-(d+1)/2}\big)^k .
\]
Use the kernel in the direction of the old edge (any direction if its length is zero), and bound the \((k+1)\)-fold convolution at its endpoint by the \(k\)-th power of the kernel's \(L^1\) norm. Summation gives \(2e^{\theta\varphi\gamma D}\) when the parenthesized expression is at most \(1/2\).

Let \(\theta_i=1/w_i\), \(b_i=(\log2)\sum_{j>i}w_j\), \(\gamma_i=C'_d(a_iw_i^d)^\beta\), and recursively set \(\varphi_q=1,\ \varphi_{i-1}=\varphi_i(1-\gamma_i)\). Drop zero-intensity levels. For \(S\le c_d\) all \(\varphi_i\ge1/2\) and \(\gamma_i\le1\); with \(C'_d\) large enough, the preceding geometric bound applies with new reward \(w_i+b_i\), since \(b_i\le w_i\log2\). Let \(Z_i\) sum
\[
     \exp[\theta_i(W(P)+b_i h(P)-\varphi_i(\ell(P)-L))]
\]
over routes using the first \(i\) levels, where \(h(P)\) counts the marks and the empty route contributes one. Deleting the \(i\)-th level produces an old route, and the original route is an insertion on its \(h+1\) edges. Global distinctness of new points is imposed in the Poisson factorial formula before factoring the integrals across edges. For the old route of length \(\ell\), insertion costs at most \(2^{h+1}e^{\theta_i\varphi_i\gamma_i\ell}\); \(2^h\) is absorbed by \(b_{i-1}-b_i=w_i\log2\), while
\[
 -\varphi_i(\ell-L)+\varphi_i\gamma_i\ell
            =-\varphi_{i-1}(\ell-L)+\varphi_i\gamma_i L.
\]
Thus conditionally on all preceding levels, the new \(Z_i\) has expectation at most \(2e^{\theta_i\varphi_i\gamma_i L}Z_{i-1}^{\theta_i/\theta_{i-1}}\), with \(Z_0=1\). This uses \(\sum x^p\le(\sum x)^p\) for \(p\ge1\). In particular all \(Z_i<\infty\) almost surely, by induction; conditional Jensen after taking logs gives
\[
 \mathbb E[\theta_q^{-1}\log Z_q]\le
           \sum_i(\varphi_i\gamma_iL+w_i\log2)
           \le C_d SL+C_d w_1 .
\]
Taking the largest summand at the final level proves (2). For a length penalty \(\vartheta\in(0,1]\) instead of one, apply (2) to rewards divided by \(\vartheta\) and multiply by \(\vartheta\). For radius measure \(\lambda\sigma\) restricted to radii at most \(R\), this gives
\[
 \mathbb E\sup_P\{W(P)-\vartheta(\ell(P)-L)\}
       \le C_d \lambda^\beta\vartheta^{1-d\beta}J(\sigma)L+C_dR   \tag{3}
\]
if \(\lambda^\beta\vartheta^{-d\beta}J(\sigma)\le c'_d\). The error bound on the largest mark remains \(C_dR\).

## 2. Deterministic ball gaps and localization

For a finite collection of balls, the passage metric is the shortest distance in the complete graph of balls and point endpoints, with edge weight \((|z_i-z_j|-r_i-r_j)_+\); give the endpoints radius zero. Concatenating gap segments and chords in the balls proves one inequality. For the other, the minimum, over the point start and all balls \(B_i\), of the shortest graph distance from the start to \(i\) plus the Euclidean distance to \(B_i\) is 1-Lipschitz and equals a constant on each \(B_i\), by the graph triangle inequality. Its change along any rectifiable curve is bounded by the curve length outside the balls, by absolute continuity. The graph path may be taken simple. If the collection is locally finite on compact sets, the same statement with an infimum over all finite center sequences follows: a polygonal traversal is compact and sees finitely many balls, and all finite sequences give feasible paths. Closed and open balls give the same polygonal metric here, since each segment has zero length on the boundaries of a locally finite collection. Finite \(d\)-th moment ensures local finiteness of intersecting balls.

Consequently, for rewards \(W(P)=2\sum_{i\text{ interior}}r_i\) and endpoints at distance \(L\), the true time deficit is at most the unclamped reward supremum in (2). Conversely, on a specified route the true deficit is at least its unclamped reward minus the sum of the negative parts of the signed gaps. These comparisons do not assume the balls are disjoint.

Suppose \(0<J(\sigma)\le c'_d\). For a fixed \(\xi>0\), no ball of radius \(>\xi L\) hits \(B(0,2L)\) with probability \(1-o_L(1)\): the expected number is at most \(C_d(1+2/\xi)^d\int_{\xi L}^\infty r^d\sigma(dr)=o_L(1)\). Use this upper cutoff across the whole model. Take a fixed-size \(L/4\)-net of \(S(0,2L)\) by scaling a net of the radius-two sphere. Any full-model path that exits \(B(0,2L)\) at cost at most \(9L/8\) supplies, by truncating at first exit and appending a segment of length at most \(L/4\), a truncated-model path to one net point costing at most \(11L/8\), on the no-large-ball event. This gains at least \(5L/8\) relative to its endpoint distance \(2L\). By (2) and Markov, the chance of any such exit is at most \(C_d(J(\sigma)+\xi)+o_L(1)\). With \(\xi=J(\sigma)\), and \(J(\sigma)\) small enough, this is less than \(1/4+o_L(1)\). On the good event the full and truncated point-to-point times to \(Le_1\) agree: the infimum is at most \(L\) by the straight path, and all paths approaching it are confined, where the media agree. Another application of (2) and Markov makes the probability that the truncated deficit exceeds \(C_dJ(\sigma)L\) at most \(1/4\), choosing \(C_d\) larger if needed. The deterministic shape limit therefore gives
\[
                   1-m(\sigma)\le C_dJ(\sigma).                    \tag{4}
\]
The lower inequality \(1-m(\sigma)\ge c_dJ(\sigma)\) for small \(J(\sigma)\) follows from bound (3) of the [companion phase theorem](gouere-theret-boolean-first-passage-exact-tail-phase.md) and its dyadic equivalence. Indeed when \(J\) is small each dyadic shell's activity to the power \(\beta\) is small, so that bound reads \(m(\sigma)\le e^{-c_d'J(\sigma)}\).

Once \(m(\sigma)>3/4\), the same confinement comparison holds with probability \(1-o_L(1)\) at each fixed macro cutoff \(\xi>0\): the exact stationary directional shape limit at the finitely many net directions excludes full-model cheap exits without Markov. Any such exit would give a net endpoint full-model time \(\le11L/8\), whereas its ratio to \(L\) tends to \(2m(\sigma)>3/2\). Thus full and truncated deficits agree with probability \(1-o_L(1)\); the deficit is always in \([0,L]\). This stronger version is used only at fixed \(\lambda\) before taking \(\lambda\downarrow0\).

## 3. Bounded radii: exact comparison and rescaling

First assume \(\nu\) supported in \(r\le R_0<\infty\), write \(W_0=2R_0>0\), and set \(a=\lambda\nu((0,\infty))\). Let \(G_\lambda(L)\) denote the random nonnegative excess-reward supremum from \(0\) to \(Le_1\), without clamping. The overstatement of the gain by a route is at most \(W_0\) per edge of length at most \(W_0\), by the gap formula. Uniformly over routes of nonnegative reward minus excess length, the maximal number \(B\) of such short edges has expectation
\[
       \mathbb E B\le  C_d(1+\theta\gamma L/u),\quad
 \theta=W_0^{-1},\quad
 \gamma=C_d'(aW_0^d)^\beta,\quad
 u=\tfrac12\log(1/(aW_0^d))                                  \tag{5}
\]
for small enough \(aW_0^d\). To see this, bound the indicator of nonnegative gain by its exponential at tilt \(\theta\). Give every short edge an additional bonus \(e^u\); bound this bonus on the last edge by \(e^u\), using the unmodified kernel there with sup norm one. The \(L^1\) norm of the modified kernel for the other edges is at most \(\|K\|_1+e^u v_dW_0^d\), where \(K(z)=\exp[-\theta(|z|-(1-\gamma)e_1\cdot z)]\). The factorial integral, after summing all mark counts \(h\) and using each reward \(\le W_0\), is at most
\[
 e^{\theta\gamma L+u}\sum_{h\ge0}
       \big[a e^{\theta W_0}(\|K\|_1+e^u v_d W_0^d)\big]^h
      \le 2 e^{\theta\gamma L+u}.
\]
The first term in the geometric ratio is at most \(1/4\) by choosing \(C'_d\) large, the second is \(O_d((aW_0^d)^{1/2})\). This also ensures finitely many nonnegative-gain routes almost surely for each fixed \(L\). Apply Markov to existence of one with \(B\ge b\) and sum the resulting capped geometric tail to get (5). In particular, with \(\Delta_\lambda(L)=L-T_{\lambda\nu}(0,Le_1)\),
\[
 0\le \mathbb E G_\lambda(L)-\mathbb E\Delta_\lambda(L)
       \le C_d\gamma L/u+C_d W_0 .                                 \tag{6}
\]
The coefficient \(\gamma/u\) is \(o(\lambda^\beta)\) for each fixed bounded law.

On the fixed marked Poisson field of intensity \(dx\,\nu(dr)\), rescale from the original field by \((x_1,x_\perp)\mapsto(\delta x_1,\sqrt{\delta}\, x_\perp)\), \(\delta=\lambda^\beta\), whose determinant is \(\lambda\). Write \(V_{\nu,\delta}(t)\) for the supremum of total radius rewards \(2r\) minus summed edge costs
\[
       h_\delta(a,v)=\frac{\sqrt{a^2+\delta|v|^2}-a}{\delta}
\]
between \(0,te_1\) in these coordinates. For the edge longitudinal increments \(a\), their signed sum equals \(t\), so \(G_\lambda(t/\delta)\) has exactly this law. The cost \(h_\delta\) is decreasing in \(\delta>0\) (rationalize for \(a>0\), and add \(2|a|/\delta\) for \(a<0\); at \(a=0\) it is \(|v|/\sqrt\delta\)). Hence
\[
 \mathcal K_\nu(\lambda):=\limsup_{t\to\infty}
                \frac{\mathbb E V_{\nu,\lambda^\beta}(t)}t
\]
is nondecreasing in \(\lambda\) and bounded above by \(C_d J(\nu)\) near zero by (2). The shape limit for the actual time and (6) imply that \((1-m(\lambda\nu))/\lambda^\beta\) differs from \(\mathcal K_\nu(\lambda)\) by \(o(1)\). This proves (1) for bounded radii, with the claimed monotone characterization \(K(\nu)=\lim_{\lambda\downarrow0}\mathcal K_\nu(\lambda)\). The positive lower bound follows from §2. We did not require a separate shape theorem for the reward model.

## 4. Arbitrary tails: a splitting bound and exact convergence

Write \(\nu_R=\nu|_{(0,R]}\), \(\eta_R=\nu|_{(R,\infty)}\). Fix \(0<\vartheta<1\). For one route \(P\), delete all centers from \(\eta_R\) to get \(P_1\), and all centers from \(\nu_R\) to get \(P_2\). Neither deletion can increase Euclidean length. Thus, with \(W_1,W_2\) the corresponding rewards,
\[
 W(P)-(\ell(P)-L)
 \le [W_1-(1-\vartheta)(\ell(P_1)-L)]
        +[W_2-\vartheta(\ell(P_2)-L)] .                              \tag{7}
\]
Take \(\lambda\) small enough for \(m(\lambda\nu)>3/4\) by (4), and for the estimate (3) on the tail. Fix a macro cutoff \(\xi L\), where \(\xi>0\) does not depend on \(L\). By §2, replacing full passage by passage with that cutoff changes its expected deficit divided by \(L\) by \(o_L(1)\). For \(L\) large the bounded part \(\nu_R\) is intact. Bound the truncated passage's deficit by the unclamped reward supremum, then use (7) and (3). First take \(\limsup_{L\to\infty}\), then \(\xi\downarrow0\), to remove the \(C_d\xi\) additive term in the tail bound. This gives
\[
 1-m(\lambda\nu)
 \le (1-\vartheta)\limsup_{L\to\infty}\frac{\mathbb E G_\lambda^{(c)}(L)}{L}
      +C_d\lambda^\beta\vartheta^{1-d\beta}J(\eta_R),
       \qquad c=(1-\vartheta)^{-1},
\]
where \(G_\lambda^{(c)}\) uses \(\nu_R\) centers and rewards \(2cr\). Scaling all radii by \(c\) with intensity \(\lambda\) is equivalent by spatial dilation to leaving radii fixed with intensity \(c^d\lambda\); this holds for the reward supremum divided by distance as well. Using §3,
\[
 \limsup_{\lambda\downarrow0}\frac{1-m(\lambda\nu)}{\lambda^\beta}
     \le (1-\vartheta)^{1-d\beta}K(\nu_R)
                   +C_d\vartheta^{1-d\beta}J(\eta_R).                \tag{8}
\]
On the other hand monotonicity of the actual passage metric gives the liminf at least \(K(\nu_R)\) for every \(R\). The increasing \(K(\nu_R)\) are bounded by \(C_dJ(\nu)\) and \(J(\eta_R)\to0\) by dominated convergence. Let \(R\to\infty\) in (8) with fixed \(\vartheta\), and then \(\vartheta\downarrow0\). This proves (1) with \(K(\nu)=\sup_R K(\nu_R)\), under exactly the claimed hypothesis.
