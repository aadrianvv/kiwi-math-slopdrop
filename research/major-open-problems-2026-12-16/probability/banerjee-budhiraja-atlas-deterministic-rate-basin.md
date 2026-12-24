# The deterministic collision-rate basins of infinite rank-dependent Brownian particles

Proposed proof, 19 December 2026. [Banerjee–Budhiraja, *Extremal Invariant Distributions of Infinite Brownian Particle Systems with Rank Dependent Drifts*, Remark 3.9, printed p. 9](https://arxiv.org/pdf/2207.08331v2#page=10) asks to identify the deterministic initial gaps giving the prescribed expected collision-local-time rates. It separately asks whether support on that set implies strong attraction of the gap law; the remark is in the July 2024 revision, not the July 2022 first version. We identify the deterministic set exactly for every signed square-summable drift vector and every equilibrium parameter of the source. We prove the strong-attraction implication, and its deterministic converse, for **zero rank drift**; strong attraction for nonzero rank drift remains open here. The other, absolutely-continuous-initial-law conjecture in the same remark is separate.

## 1. Statement and comparison with named free particles

Let \(0=x_0\le x_1\le\cdots\) be deterministic and rankable in the source's sense: \(\sum_i e^{-u x_i^2}<\infty\) for every \(u>0\). Put \(N(R)=\#\{i:x_i\le R\}\) and write \(\bar g_k=k^{-1}\sum_{i<k}g_i\). For \(g\in\ell^2\) set \(d=-\inf_{k\ge1}\bar g_k\ge0\). Let \(b>2d\), or let \(b=2d\) when the endpoint stationary law is allowed by the source's condition \(g\in D_1\). In the latter case \(b=0\): the defining strict record-low subsequence of averages tends to zero by \(\ell^2\), so the infimum is zero. Then the following are equivalent:
\[
 \lim_{R\to\infty}\frac{\log N(R)}R=b,\qquad
 \lim_{t\to\infty}\frac{\mathbb E_x L_1(t)}t=2g_0+b,\qquad
 \lim_{t\to\infty}\frac{\mathbb E_x L_k(t)}{kt}=2\bar g_k+b\quad(k\ge1).
 \tag{1}
\]
In particular, the proposed set \(V_b\) in the source is exactly the first condition in (1). When \(g=0\) and \(b>0\), these conditions are also equivalent to weak convergence of the gap law at time \(t\) to \(\bigotimes_{k\ge1}{\rm Exp}(bk)\). Consequently that convergence holds from any initial law supported on \(V_b\) when \(g=0\).

Use the source's absolute rank coordinates \(Y_i\), collision coordinates \(L_i\), \(L_0=0\), and named Brownian motions \(W_i\), with unit diffusion coefficients. On the same probability space let \(U_i(t)=x_i+W_i(t)\) be the free named particles and \(Q_k(t)\) their zero-based ranks. The source's local-time convention gives
\[
 \mathbb E_x L_k(t)=2t\sum_{i<k}g_i+2\sum_{i<k}(x_i-\mathbb E_x Y_i(t)).
 \tag{2}
\]
All terms are integrable. Indeed, the lower tail of \(Q_0(t)\) at \(-u\), \(u\ge0\), is at most \(e^{-u^2/(2t)}\sum_i e^{-x_i^2/(2t)}\); \(Q_k(t)\) is at most the maximum of the first \(k+1\) named free positions, while \(|Y_i(t)-Q_i(t)|\le \|g\|_\infty t\) by the named pointwise bounds. These give every finite power moment at a fixed time, and then the pathwise version of (2) does so for collisions. In particular \(\mathbb E_x Y_0(t)/t\to-b/2\) is equivalent to the middle condition of (1).

A sharper one-sided comparison only needs a bounded number of ranks. For \(\eta>0\) choose \(K\) with \(|g_i|\le\eta\) for \(i\ge K\) and put \(G_K=\sum_{i<K}|g_i|\). The contribution \(D_i^{\rm low}(s)\) to the displacement of name \(i\) from time spent in the first \(K\) ranks satisfies
\[
 \sum_i |D_i^{\rm low}(s)|\le G_Ks
\]
pathwise, by integrating the sum of absolute drifts in those ranks. Its remaining displacement is at most \(\eta s\) in absolute value. With integer \(M>G_K/\eta\) there are fewer than \(M\) names with \(|D_i^{\rm low}(s)|>\eta s\). Thus
\[
 Y_k(s)\le Q_{k+M}(s)+2\eta s,\qquad s>0.
 \tag{3}
\]
This holds for both signs of every drift.

For the free cloud, if \(\varphi_t\) is the centered normal density of variance \(t\) and \(\overline\Phi\) the standard normal upper tail, its expected count to the left of \(y\) has the two equivalent forms
\[
 F_t(y)=\sum_i\overline\Phi((x_i-y)/\sqrt t)
       =\int_0^\infty N(x)\varphi_t(x-y)\,dx .
 \tag{4}
\]
The latter follows by writing each normal tail as an integral from \(x_i\) to infinity and using Tonelli. If \(N(x)\le C_A e^{Ax}\) then
\[
 F_t(y)\le C_A e^{Ay+A^2t/2}.
 \tag{5}
\]
Together with the fixed named upper bound and \(|Y_i-Q_i|\le\|g\|_\infty t\), this gives uniform integrability of \(Y_i(t)/t\) and \(Q_i(t)/t\) for \(t\ge1\) and each fixed \(i\). At any test level with \(F_t(y)\to\infty\), all fixed \(Q_i(t)\le y\) with probability tending to one, since the free count is a sum of independent indicators whose variance is at most its mean.

## 2. A moving lower barrier for signed drifts

Fix \(T>0\), a margin \(\eta>0\), and a deterministic piecewise linear function \(\ell\) on \([0,T]\) with \(\ell(0)\le0\) and slopes at most \(-d\). Let \(B\) be the event that some free name crosses below \(\ell(s)+\eta T\) by time \(T\). Choose \(K\) now with \(\sup_{i\ge K}|g_i|\le\eta/2\) and \(M>2G_K/\eta\). Before the first time any free name meets this upper barrier, fewer than \(M\) interacting names can lie strictly below \(\ell(s)\): every such name must have \(|D_i^{\rm low}(s)|\ge\eta T/2\), and the sum of these absolute displacements is at most \(G_KT\).

Write \(w_i(s)=(\ell(s)-Y_i(s))_+\). Apply Itô to \(\sum_{i=0}^{M-1} w_i^2\), stopped at the first free barrier contact or \(T\), whichever comes first. The free barrier contact is a stopping time (the free minimum is continuous on compact time intervals, by the rankability bound and Brownian reflection). The squared positive part has absolutely continuous first derivative; the second derivative term is bounded by \(M\,ds\). Adjacent collision terms cancel because touching ranks have equal weights; the last term with \(L_M\) also vanishes, since \(w_{M-1}=0\) throughout the pre-stop interval and the local time is continuous. Summation by parts, with \(w_M=0\) in this finite sum, gives
\[
 \sum_{i=0}^{M-1}w_i(\ell'-g_i)
   =\sum_{j=1}^M (w_{j-1}-w_j)\,j(\ell'-\bar g_j)\le0 .
\]
The initial squared deficit is zero. Localize the martingale and use nonnegativity and Fatou to conclude that the expected stopped squared deficit is at most \(MT\). Hence for every \(u>0\),
\[
 \mathbb P\{Y_0(T)<\ell(T)-uT\}\le\mathbb P(B)+\frac{M}{u^2T}.
 \tag{6}
\]
Here and below use first contact rather than strict crossing in \(B\); the same Brownian upper bounds apply. No independence of the ranked noises from the stopping event is needed.

In particular, if \(\limsup\log N(R)/R\le c\) for \(c\ge2d\), take
\(\ell(s)=-(c/2+\eta)s-2\eta T\). The chance that free name \(i\) ever meets the upper line is \(e^{-(c+2\eta)(x_i+\eta T)}\), by the one-dimensional hitting formula for Brownian motion with positive drift. The sum over names is exponentially small in \(T\), since \(\sum_i e^{-(c+2\eta)x_i}<\infty\). Thus (6) and (5) imply \(\liminf_{t\to\infty}\mathbb E_x Y_k(t)/t\ge-c/2\) for every fixed \(k\), on letting \(\eta,u\downarrow0\).

## 3. Proof of the exact deterministic basin

First suppose \(\log N(R)/R\to b\). The lower bound is §2 with \(c=b\). For \(b>0\), take any \(0<v<b/2\) and \(a<b\) with \(v<a/2\). At \(x=(a-v)t\) the bound \(N(x)\ge e^{ax}\) for all large \(x\) gives
\[
 F_t(-vt)\ge N(x)\overline\Phi((x+vt)/\sqrt t)
       \ge \exp\{[a(a/2-v)+o(1)]t\}\longrightarrow\infty.
\]
Hence (3), followed by \(v\uparrow b/2,\eta\downarrow0\), gives the matching upper bound in probability. For \(b=0\) the same upper conclusion follows directly from (3) and the upper bound on a fixed free rank by finitely many named positions. Uniform integrability and (2) now give all the rates in (1).

Conversely assume \(\mathbb E_x Y_0(t)/t\to-b/2\) and put \(A=\limsup_{R\to\infty}\log N(R)/R\). If \(A>b\), choose \(b<a<A\) and a sequence \(R\to\infty\) with \(N(R)\ge e^{aR}\). At \(t=2R/a\) and \(b/2<v<a/2\),
\[
 F_t(-vt)\ge e^{aR}\overline\Phi((R+vt)/\sqrt t)
       \ge \exp\{[a^2/2-(a/2+v)^2/2+o(1)]t\}.
\]
This diverges. With \(\eta\) small in (3), \(Y_0(t)/t\) is then strictly below \(-b/2\) by a fixed margin with probability tending to one. The positive parts of \(Y_0(t)/t\) are uniformly integrable even when \(A=+\infty\), by the direct upper bound using the name initially at the origin and bounded drift. This contradicts the expected limit. If \(A<b\), admissibility makes \(2d<b\) (the admitted endpoint is \(b=0\)) and §2 with \(\max(2d,A)<c<b\) contradicts the limit in the other direction. Thus \(A=b\). If \(b=0\) this suffices.

Suppose \(b>0\), but \(\log N(R)\le(b-\delta)R\) on a sequence \(R\to\infty\), with \(0<\delta<b\). Choose a small fixed \(0<\zeta<\delta/(2b)\) and put \(T=2(1-\zeta)R/b\) along this sequence. There exist fixed \(\kappa,c_1>0\), with \(\kappa<b/2\), such that
\[
             F_T(-(b/2-\kappa)T)\le e^{-c_1T}.
 \tag{7}
\]
To see this using (4), set \(u=x/T\). A fixed narrow interval \(|u-b/2|\le w\) has \(x<R\) and, by the deficient count at \(R\), \(\log N(Tu)/T\le bu-\Delta\) there for some \(\Delta>0\): at \(u=b/2\) the deficit is \(b(\delta-b\zeta)/(2(1-\zeta))\), and shrink \(w\). Off that interval use \(\log N(x)\le (b+\rho)x+\log C_\rho\) for arbitrarily small \(\rho>0\). At \(\rho=\kappa=0\) the Gaussian exponent per \(T\) before the count deficit is \(-\tfrac12(u-b/2)^2\); the deficit gives a strict negative bound on the interval, and its complement already has a strict negative bound. Both persist for small positive \(\rho,\kappa\), with a negative quadratic tail as \(u\to\infty\). Integration proves (7), decreasing \(c_1\) to absorb prefactors.

By Brownian reflection and the union bound, with probability \(1-O(e^{-c_1T})\) every free name stays above the fixed level \(-(b/2-\kappa)T\) throughout \([0,T]\). Choose \(0<\theta<1\) with \(b\theta/2<\kappa\). In (6) use the old lower line of slope \(-(b/2+\eta)\) and intercept \(-2\eta T\) up to \(s=(1-\theta)T\), and continue thereafter with slope \(-d\). On the first segment the upper barrier \(\ell+\eta T\) is crossed with exponentially small probability as in §2, because \(A=b\). On the second it is below the fixed level in (7) (compare at the switch and use \(-d\le0\)). Both slopes meet §2's condition. Since \(b>2d\), set \(\eta>0\) sufficiently small so that
\[
 \ell(T)/T=-b/2+\theta(b/2-d)-\eta(3-\theta)>-b/2+\tfrac12\theta(b/2-d).
\]
Equation (6), with \(u\) also small, gives a strictly larger limiting lower bound in probability along this sequence, and now the exponential count bound gives uniform integrability of both signs. This final contradiction proves (1).

## 4. Strong attraction and its converse when the names are independent

Let \(g=0\) and \(b>0\). Set \(F_t(m(t))=1\), which has a unique solution at each \(t>0\) by (4), rankability, and the infinite supply of names. For any fixed \(H\), \(F_t(-H\sqrt t)\to\infty\) by considering arbitrarily many fixed names, hence \(m(t)/\sqrt t\to-\infty\). If \(A=\limsup\log N(x)/x<\infty\), (5) also gives \(-m(t)/t\) bounded above. Define the probability law
\[
 \rho_t=\sum_i \overline\Phi((x_i-m(t))/\sqrt t)\,\delta_{(x_i-m(t))/t}.
\]
It is asymptotically supported on a fixed compact subset of \([0,\infty)\), with negligible tails also after any fixed exponential and polynomial weighting. Indeed, group \(x_i/t\) into unit intervals \([j,j+1)\); the count on each is at most \(C e^{A'(j+1)t}\) for fixed \(A'>A\), while the tail weight is at most \(e^{-j^2t/2}\) and the support coordinate is at most \(j+1+O(1)\). A sufficiently large fixed cut leaves an exponentially small sum. The normal Mills inequalities give, uniformly in names and bounded \(h\),
\[
 \frac{\overline\Phi((x_i-m(t)-h)/\sqrt t)}
      {\overline\Phi((x_i-m(t))/\sqrt t)}
   =(1+o(1))e^{h(x_i-m(t))/t}.
 \tag{8}
\]
Indeed the smallest standardized argument tends to infinity and the ratio of the two reciprocal-argument prefactors tends uniformly to 1. If \(\rho_t\Rightarrow\rho\) along a subsequence, (8) gives \(F_t(m(t)+h)\to F(h)=\int e^{qh}\rho(dq)\). Independent rare indicators give the corresponding Poisson limits of counts on any finite collection of disjoint intervals with bounded endpoints, including a left half-line. The largest single probability tends to zero because \(m(t)/\sqrt t\to-\infty\), and the sums of probabilities are the just-computed increments of \(F\).

If \(\log N(x)/x\to b>0\), the Gaussian bounds in §§1 and 3 give \(m(t)/t\to-b/2\). The terms defining \(\rho_t\) with \(|x_i/t-b/2|\ge\epsilon\) have vanishing total weight for each fixed \(\epsilon>0\): group \(x_i\) into unit intervals \([j,j+1)\), bound the count by \(C_\rho e^{(b+\rho)(j+1)}\), and the normal tail by \(e^{-(j-m(t))^2/(2t)}\). The exponent per \(t\) tends, as the auxiliary \(\rho\downarrow0\), to \(-\tfrac12(j/t-b/2)^2\), strictly negative off the band, with a quadratic negative tail uniformly beyond a large bounded interval. Thus \(\rho_t\Rightarrow\delta_b\). The centered cloud has limiting Poisson cumulative intensity \(e^{bh}\). Its leftmost ranks are tight in the chosen coordinates, as \(e^{bh}\to0\) at \(-\infty\) and diverges at \(+\infty\), so all finite vectors of successive gaps converge. Under \(h\mapsto e^{bh}\), this Poisson process becomes the unit-rate Poisson process on \((0,\infty)\). If \(S_1,S_2,\ldots\) denote its ordered positions, the ratios \(S_j/S_{j+1}\) are independent \({\rm Beta}(j,1)\): this follows for each finite list from the constant conditional density of the lower ordered arrivals given the last arrival, with the change to successive ratios. The log gaps are therefore independent \({\rm Exp}(bj)\). Finite-dimensional convergence here implies weak convergence in the countable product, since coordinatewise tightness gives tightness in the product. For an initial law supported on \(V_b\), integrate convergence of bounded continuous functions by dominated convergence over the starting state.

For the converse, first exclude \(A=+\infty\). Along \(R\to\infty\) with \(a_R=\log N(R)/R\to\infty\), use \(t=2R/a_R\to\infty\), as rankability implies \(\log N(R)=o(R^2)\). The level \(-R/2\) has mean count tending to infinity by the \(N(R)\) names and a single normal tail, so \(m(t)\le-R/2\) and \(-m(t)/t\to\infty\) along these times. For any fixed \(h>0\), the normal tail ratio bounds in (8) (valid also here before integrating) give \(F_t(m(t)-h)\to0\) and \(F_t(m(t)+h)\to\infty\). Thus the first two ranks are within \(h\) of \(m(t)\) with probability tending to one, and their gap tends to zero along this subsequence, contradicting the nondegenerate target.

Now take any subsequential limit \(\rho\) for finite \(A\). If \(\rho(\{0\})>0\), for each \(H>0\) there is limiting probability \(F(-H)e^{-F(0)}\ge e^{-1}\rho(\{0\})\) of exactly one particle below \(m(t)-H\) and none between there and \(m(t)\). This gives a first gap exceeding \(H\), contradicting its tightness as \(H\to\infty\). Thus \(\rho(\{0\})=0\); the centered rank vectors converge on this subsequence to the ordered positions of the Poisson process with cumulative intensity \(F\). Put \(q_*=\sup\operatorname{supp}\rho>0\). Since \(\log F(h)/h\to q_*\) at \(+\infty\), and the transformed ordered points via \(F\) have \(j\)-th position asymptotic to \(j\), the distance of the \(j\)-th Poisson point from its first point is asymptotic to \((\log j)/q_*\) almost surely. For the proposed independent \({\rm Exp}(bj)\) gaps this coefficient is \(1/b\), by summable variances. Equality of all finite-dimensional gap laws implies \(q_*=b\). If \(\rho\ne\delta_b\) then \(F(x+h)<e^{bh}F(x)\) for every \(x\) and \(h>0\). The first gap in this Poisson process has survival
\[
 \int_{\mathbb R} e^{-F(x+h)}\,dF(x)>\int_{\mathbb R}e^{-e^{bh}F(x)}\,dF(x)=e^{-bh},
\]
again contradicting the target. Thus every subsequence gives \(\rho_t\Rightarrow\delta_b\).

Finally \(F_t\) solves the one-dimensional heat equation, by differentiating its Gaussian integral. Writing \(f_t=\partial_y F_t\), implicit differentiation gives \(m'(t)=-f_t'(m(t))/(2f_t(m(t)))\), where the prime on \(f_t\) is spatial. By the same Mills inequalities the ratio of the Gaussian density at \(m(t)\) for a name to its tail probability is \(q+O(1/|m(t)|)\) with \(q=(x_i-m(t))/t\), and the density's spatial derivative is exactly \(q\) times itself there. The exponential-weighted tail bound above gives \(f_t(m(t))\to b\), \(f_t'(m(t))\to b^2\). Hence \(m(t)/t\to-b/2\); the first centered position is tight by its Poisson limit, so uniform integrability gives \(\mathbb E Q_0(t)/t\to-b/2\). Equation (1) now recovers \(\log N(x)/x\to b\).

**Priority and scope.** [Ruzmaikina–Aizenman (2005), §§5–6](https://arxiv.org/pdf/math/0410276#page=17) already introduced normalized Poissonization and the exponential-mixture representation (in particular their (6.14)) for independent particles in the quasi-stationarity analysis. Section 4 above uses exactly that mechanism in the Gaussian deterministic setting, not a new Poissonization principle. Their theorem assumes quasi-stationarity with an exponential expected count bound and classifies invariant gap laws; it does not give the present deterministic entrance-basin criterion. [Shkolnikov (2009), Proposition 1.4](https://doi.org/10.1214/EJP.v14-635) studies attraction within a class of Poisson initial processes. [Banerjee–Budhiraja (2022)](https://arxiv.org/abs/2103.10508) gives sufficient conditions for weak (time-averaged) attraction of the interacting Atlas gap distributions, and [Tsai (2018), Corollary 1.3](https://arxiv.org/pdf/1702.02043#page=3) gives the stationary Atlas speed with an exponential deviation bound. Neither addresses the exact deterministic expected-rate set for general signed drifts. No general strong attraction for nonzero drift, convergence of an expected rate for arbitrary mixtures of \(V_b\) points, or classification of non-product stationary laws is asserted here.