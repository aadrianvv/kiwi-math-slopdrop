# An exact beta occupation law for the impatient random walk on the line

Start a simple symmetric walk on \(\mathbb Z\) at zero. The \((k+1)\)-st crossing of an unoriented edge takes \(s_k\) units of actual time, where \(1=s_0\ge s_1\ge\cdots\ge0\). Put \(C(h)=\sum_{j=0}^{h-1}s_j\), \(C(0)=0\). Let \(P_t\) be the actual time spent strictly to the right of zero by actual time \(t\), and \(R_t\) the distinct-edge range.

**Main theorem.** If \(C\) is regularly varying of index \(\rho\in[0,1]\), then
\[
           \boxed{\quad \frac{P_t}{t}\ \Longrightarrow\
                 \operatorname{Beta}\left(\frac1{1+\rho},\frac1{1+\rho}\right).\quad}          \tag{1}
\]
This covers **every strongly impatient schedule** (then \(C\) tends to a finite positive limit, hence \(\rho=0\)), as well as weakly impatient schedules with slowly divergent cumulative cost. For \(s_k\sim k^{-\alpha}\ell(k)\), \(0\le\alpha<1\), the two beta parameters are \(1/(2-\alpha)\). The \(\rho=1\) case is the usual arcsine law, and the \(\rho=0\) case is uniform. For \(\rho<1\) the law is strictly more concentrated about \(1/2\) than the arcsine law: the density ratio is strictly increasing toward \(1/2\) on either side. Without asymptotic assumptions on the schedule a limit need not exist, even if all \(s_j>0\) strictly decrease to zero and \(\sum_j s_j=\infty\).

There is also a functional theorem for the clock, range, and occupation. Let \(B\) be standard Brownian motion, \(L_u(x)\) its local time in the occupation-density normalization \(\int f(x)L_u(x)\,dx=\int_0^u f(B_v)\,dv\), and \(M_u,m_u\) its running maximum and minimum. For \(0<\rho\le1\) put \(A^\pm(u)=\int_{\{\pm x>0\}}L_u(x)^\rho\,dx\); for \(\rho=0\), put \(A^+(u)=M_u,A^-(u)=-m_u\). Set \(A=A^++A^-\) and \(h_n=\sqrt n\,C(\lfloor\sqrt n\rfloor)\). If \(T(v)\) is the linearly interpolated actual clock after \(v\) underlying steps, then
\[
 \left(\frac{T(nu)}{h_n},\frac{R_{h_n u}}{\sqrt n},\frac{P_{h_n u}}{h_n}\right)_{u\ge0}
   \Longrightarrow
 \bigl(A(u),\,M_{\tau(u)}-m_{\tau(u)},\, A^+(\tau(u))\bigr)_{u\ge0},            \tag{2}
\]
where \(\tau\) is an inverse at level \(u\). For \(\rho=0\), the range coordinate is \(u\) and both actual-time observables are well-defined across any flat of \(A\). Convergence is locally uniform in distribution, with interpolation, or with a negligible jump error for the original range.

**Original target and priority.** [Engländer–Volkov, *Impatient Random Walk*](https://link.springer.com/article/10.1007/s10959-019-00901-4), [arXiv:1709.05421](https://arxiv.org/abs/1709.05421) (2017; journal 2019), §6 Problem 4 asks for the modified arcsine law of line SRW when excursions have infinite mean, with no regular-variation hypothesis. Their Theorem 8 already proves uniformity in the infinitely impatient case \(s_j=0\) for \(j\ge1\). Their Lemma 1 and the \(d=1\) example explain infinite mean of a fresh excursion: the number of distinct edges in the excursion has tail \(1/m\), and each new edge costs one. The new conclusions concern general clocks, exact beta interpolation, and counterexamples to universal convergence. This is a time change of the *unmodified simple walk*, not a walk with reinforced or excited transition probabilities, nor the ordinary occupation of a fixed Markov diffusion. Targeted searches for same-model beta laws and Brownian local-time-power clock occupation did not locate this result. The ordinary local-time invariance and Ray–Knight theorems below are classical. The range part also answers a one-dimensional regular-variation scope of their Problem 3.

## 1. Discrete clocks converge jointly

With \(N_x(k)\) the number of crossings of the edge \([x,x+1]\) by step \(k\), its actual cost so far is \(C(N_x(k))\). Sum separately over \(x\ge0\) and \(x<0\), giving clocks \(T^+(k),T^-(k)\); interpolate them by assigning each incomplete crossing to the same side as its edge. A position-based occupation convention at zero differs from the edge-side convention only on the two edges meeting zero.

The scaled simple walk and its two-parameter **site** local time converge jointly to \((B,L)\), locally uniformly after interpolation. One can use the stronger simultaneous coupling of [Révész 1981, as stated by the author with Csáki, Csörgő and Földes, Theorem J](https://www.math.csi.cuny.edu/~foldes/pdf/82.pdf#page=16), giving the uniform-in-site \(O(n^{1/4+\epsilon})\) error and the corresponding walk error, and Brownian scaling and continuity. For the edge fields compare the right departures from \(x\) to half its site time, and the left departures from \(x+1\) to half its site time. Each discrepancy is a martingale with increments bounded by one and bracket at most the site count. Stop the bracket upon reaching \(K\sqrt n\); the martingale exponential bound at fluctuation \(\epsilon\sqrt n\) is \(2\exp(-c_{\epsilon,K}\sqrt n)\), uniformly up to a fixed multiple of \(n\). A union bound over the \(O(n)\) sites deterministically reachable on that horizon, followed by tightness of the site-time maximum divided by \(\sqrt n\), shows that both errors are \(o_{\mathbb P}(\sqrt n)\) uniformly. Adjacent rescaled site times have the same continuous limit. Thus the edge count field \(N_{\lfloor x\sqrt n\rfloor}(\lfloor nu\rfloor)/\sqrt n\) has the same joint limit \(L_u(x)\).

Work in a Skorokhod realization of this joint convergence on compact sets. For each fixed rational \(u>0\) the visited edges have bounded rescaled support, and on \(L_u(x)>0\) their normalized costs tend to \(L_u(x)^\rho\), by regular variation with arguments bounded away from zero locally. For \(\rho>0\) and \(L_u(x)=0\), monotonicity and comparison to \(C(\lfloor\eta\sqrt n\rfloor)\) followed by \(\eta\downarrow0\) give limit zero. For \(\rho=0\), almost every \(x\) interior to the Brownian range has \(L_u(x)>0\): for a fixed \(x\), on strict prior hitting of \(x\), strong Markov and positivity at positive times of local time for Brownian motion started there give this fact, and Fubini gives it for almost every level. Outside the Brownian range the edge count is eventually zero. Therefore the cost profile converges almost everywhere to the indicator of the range interior in this case. In all cases it is bounded by \(C(\lfloor K\sqrt n\rfloor)/C(\lfloor\sqrt n\rfloor)\) on a bounded random spatial interval with finite \(K\) on the convergent realization. Integrate the step field separately on each side. Dominated convergence gives \(T^\pm(nu)/h_n\to A^\pm(u)\); the monotonicity in \(u\) and continuity of \(A^\pm\) give local uniform convergence. The two origin-edge costs are \(O_{\mathbb P}(C(\lfloor\sqrt n\rfloor))\) on a compact ordinary-time horizon, hence negligible relative to \(h_n\).

The limiting total clock starts at zero, is continuous, and tends to infinity almost surely. For \(\rho>0\) it is strictly increasing: on any positive ordinary-time interval the nonnegative local-time increment has positive spatial integral. For each fixed level the local time tends to infinity almost surely; Fubini on a fixed spatial interval and Fatou give unboundedness; for \(\rho=0\) use the growing Brownian range. The inverse clock therefore stays in a tight ordinary-time window on a bounded actual-time interval. For \(\rho>0\) its convergence on such intervals follows from strict increase. For \(\rho=0\), any limit point of inverse times at levels \(u_n\to u\) lies in the fiber \(\{v:A(v)=u\}\). Both running range and \(A^+\) are constant on each fiber, since they are nondecreasing and (in this case) their increments are bounded by those of \(A\). This yields the stated local uniform convergence of the two observable compositions also in this case, by sequential compactness on the tight windows. The origin-edge error remains negligible there. Because \(h_n\) is eventually increasing with \(h_{n+1}/h_n\to1\), a marginal occupation limit at \(h_n\) is equivalent to the limit at arbitrary deterministic actual \(t\) (use the 1-Lipschitz actual occupation clock). This proves (2) and reduces (1) to the Brownian claim.

## 2. Brownian occupation and a Ray–Knight resolvent

Write \(V(u)=A^+(\tau(u))\). Brownian scaling makes \(V(u)/u\) identically distributed for all \(u>0\); denote a variable with this law by \(W_\rho\). If \(\rho=0\), for \(0<x<u\) Brownian motion hits either \(+x\) or \(-(u-x)\) before reaching range \(u\), and a.s. strictly overshoots the first boundary reached before it could hit the other. Thus \(W_0\le x/u\) exactly when the negative boundary is hit first, up to null events. The gambler's-ruin probability \(x/u\) proves uniformity.

Suppose \(0<\rho\le1\). For \(a,b>0\), integrate in \(u\) and use scale invariance to obtain
\[
 \mathbb E\frac1{aW_\rho+b(1-W_\rho)}
 =\mathbb E\int_0^\infty \exp[-a A^+(t)-b A^-(t)]\,dA(t).                    \tag{3}
\]
We compute the two contributions from \(dA^+\) and \(dA^-\). For fixed \(x\), \(\rho\ell^{\rho-1}d\ell\) is the Stieltjes measure of \(\ell^\rho\). By Tonelli and change to local-time level, the \(dA^+\) contribution is the integral over \(x>0,\ell>0\) of
\(\rho\ell^{\rho-1}\mathbb E[\exp(-aA^+(\tau_\ell^x)-bA^-(\tau_\ell^x))]\),
where \(\tau_\ell^x\) is Brownian inverse local time at \(x\). Either standard inverse convention gives this integral: levels with a nontrivial flat are countable for each fixed local-time path.

Use squared Bessel processes with generator \(\mathcal L_\delta=2y\partial_y^2+\delta\partial_y\), and dimension zero absorbed at \(0\). At \(\tau_\ell^x\) for \(x>0\), the profile to the right of \(x\) is BESQ\(^{0}\) from \(\ell\), independent of the profile to the left. To the left it is BESQ\(^{2}\) from \(\ell\) for spatial length \(x\), followed by BESQ\(^{0}\) at the terminal value beyond zero. Explicitly, first stop at the hit of \(x\): Ray–Knight gives a left profile of dimensions \(2\) then \(0\) from initial zero, and no right profile. By strong Markov the added field is independent and consists of two independent BESQ\(^{0}\) profiles from \(\ell\); BESQ additivity on both successive intervals gives the asserted law, with conditional continuation at spatial location zero. This uses the standard first/second Ray–Knight and additivity theorems, in the above occupation normalization (see [Pitman–Winkel](https://www.stats.ox.ac.uk/~winkel/PitmanWinkel2018.pdf) for the inverse-local-time normalization and BESQ additivity).

Put \(f_a(y)=\mathbb E_y^{(0)}\exp(-a\int_0^\infty Y_v^\rho\,dv)\) and, for BESQ\(^{2}\),
\[
 (R_a g)(y)=\mathbb E_y^{(2)}\int_0^\infty
            e^{-a\int_0^vY_r^\rho dr}\,g(Y_v)\,dv.
\]
The right-side integral gives \(f_a(\ell)\), the spatial segment \((0,x)\) gives the tilted BESQ\(^{2}\) semigroup, and the negative-side portion gives \(f_b(Y_x)\). Integrating in \(x,\ell\) shows that the \(dA^+\) contribution in (3) is
\[
                       I_+(a,b)=\int_0^\infty
                     \rho y^{\rho-1} f_a(y) (R_a f_b)(y)\,dy.              \tag{4}
\]
The \(dA^-\) contribution is \(I_+(b,a)\).

## 3. Evaluation, including the boundary at zero

Let \(p=1+\rho\), \(\nu=1/p\), and \(G_\nu\) have a gamma law of shape \(\nu\) and rate one. We claim
\[
              f_a(y)=\mathbb E\exp\left(-\frac{a y^p}{2p^2 G_\nu}\right).     \tag{5}
\]
For \(F(z)=\Gamma(\nu)^{-1}\int_0^\infty r^{\nu-1}e^{-r-z/r}\,dr\), differentiating and integrating by parts in \(r\) gives \(zF''=(\nu-1)F'+F\). Substituting \(z=a y^p/(2p^2)\) yields \(2y f_a''=a y^\rho f_a\) for the proposed right side, with limits \(f_a(0)=1,f_a(\infty)=0\). Itô's formula killed at zero gives the stated expectation: localize away from zero and infinity, and then use boundedness and the almost-sure finite absorption time of BESQ\(^{0}\), with continuous paths. Thus this verification needs no special-function asymptotics. Since \(f_a''=(a/2)y^{\rho-1}f_a\) and \(\rho>0\), the derivative has a finite limit at zero. It is negative and increasing to zero.

Differentiate the differential equation to see that \(g=-f_a'/a\), a bounded nonnegative function, satisfies
\[
 (a y^\rho-\mathcal L_2)g(y)=\rho y^{\rho-1} f_a(y),\qquad y>0.
\]
For BESQ\(^{2}\) started at \(y>0\), apply the stopped Itô/Feynman–Kac identity on \((1/K,K)\), then let \(K\to\infty\) at fixed time. The process does not hit zero and has no finite-time explosion, so the localized identity passes by bounded convergence for the terminal term and monotone convergence for the nonnegative integrated source. Finally \(e^{-a\int_0^t Y_r^\rho dr}\to0\) a.s. Indeed \(Y\) is the squared norm of planar Brownian motion started at \((\sqrt y,0)\), and \(t^{-(1+\rho)}\int_0^tY_r^\rho dr\) converges in law, by scaling, to a strictly positive variable; the unscaled integral is nondecreasing. Hence \(g=R_a(\rho y^{\rho-1}f_a)\). The resolvent is symmetric for Lebesgue measure \(dy\): the radial part of planar area is a constant multiple of \(dy\), and the Brownian Feynman–Kac semigroup with radial potential is symmetric. Tonelli and monotone truncation allow the source singularity at zero. Thus (4) becomes
\[
               I_+(a,b)=-a^{-1}\int_0^\infty f_a'(y) f_b(y)\,dy.        \tag{6}
\]

By (5), \(f_a\) is the survival function of \(U_a=(2p^2G_\nu E/a)^\nu\), with \(E\) an independent unit exponential. For independent \(U_a,U_b\), the integral in (6) equals \(\mathbb P(U_a<U_b)/a\). Conditional on iid gamma variables \(G,G'\), this probability is \(aG'/(bG+aG')\), by comparing independent exponentials. Adding (6) and its swapped counterpart therefore gives
\[
             \mathbb E\frac{G+G'}{bG+aG'}
                 =\mathbb E\frac1{a Z+b(1-Z)},\qquad
                  Z=\frac{G'}{G+G'}\sim\operatorname{Beta}(\nu,\nu).
\]
These transforms determine the distribution on \([0,1]\) (expand around \(a=b=1\) to obtain the moments). This proves (1).

## 4. A single weak schedule can alternate between uniform and arcsine limits

The proof of §1 needs only convergence of the normalized cost profile along the scale used: \(C(\lfloor u_j x\rfloor)/C(u_j)\to x^\rho\) for every \(x>0\). Construct a deterministic schedule in successive long blocks. Start a block at integer \(N_j\ge1\), with \(D_j=C(N_j)>0\), and choose a height \(a_j>0\) at most \(D_j/(j^4 N_j)\) and at most half the last height. Over the block let the costs lie between \((1-1/j)a_j\) and \(a_j\), decreasing strictly (start with \(j\ge2\)). Take \(u_j=j^2 N_j\), \(v_j=\lceil j^2 D_j/a_j\rceil\), and choose the next block start \(N_{j+1}\ge j^2 v_j\); an arbitrarily small affine slope throughout the block implements the displayed bounds. Thus \(u_j/N_j\to\infty,\ a_j u_j/D_j\to0\), whereas \(a_j v_j/D_j\to\infty\) and \(N_{j+1}/v_j\to\infty\). For fixed \(x>0\) the profiles at \(u_j\) tend to the constant \(1\), while at \(v_j\) they tend to \(x\). These same choices force cumulative cost to diverge and the costs to tend to zero. Apply the functional argument with \(n=u_j^2\) and \(n=v_j^2\) and the corresponding actual horizons \(h_n\). The two occupation fractions tend to the uniform and classical arcsine laws, respectively. Consequently Question 4 does not have a schedule-free limit assertion.
