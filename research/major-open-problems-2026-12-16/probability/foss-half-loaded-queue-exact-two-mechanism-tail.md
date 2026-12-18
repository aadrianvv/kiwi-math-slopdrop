# The exact two-mechanism waiting tail in the finite-variance half-loaded queue

Research companion, 18 December 2026. This is the finite-variance counterpart to [the exact stable tail](foss-half-loaded-queue-exact-stable-tail.md), using the same regenerative notation. It resolves the regularly varying finite-variance subcase of [Foss’s 2009 problem (i), p. 4](https://old.math.nsc.ru/LBRT/v1/foss/Open_Erlang_Revised.pdf#page=4), where [Blanchet–Murthy 2015, Theorem 1, equation (6)](https://arxiv.org/pdf/1502.04431#page=4) had the sum of two orders up to constant factors. We use their small-workload entrance estimate and identify both coefficients, with no assumption about which summand dominates.

**Theorem.** In the stationary FCFS \(M/G/2\) queue of arrival rate one, unit-speed servers, and iid independent service times \(B\) with \(EB=1\), suppose \(\overline F(b)=P(B>b)\) is regularly varying of exponent \(-\alpha\), \(\alpha>2\). Let \(W\) be the stationary waiting time and \(\sigma^2=\operatorname{Var}(B)+1\). Then
\[
 \begin{split}
 P(W>b)
 &= C_{\rm G}\,b^2\overline F(b^2)
    + C_2\,b^2\overline F(b)^2
    +o\big(b^2\overline F(b^2)+b^2\overline F(b)^2\big),\\
 C_{\rm G}&=\frac{E(\sigma|Z|)^{2(\alpha-1)}}{\alpha-1},
 \qquad Z\sim N(0,1),\\
 C_2&=\frac{1}{(\alpha-1)(\alpha-2)}+\frac{1}{(\alpha-1)^2}.
 \end{split}
 \tag{1}
\]
Thus the coefficients of both the critical diffusive pulse and the two overlapping ordinary-size pulses are exact, including cases with comparable or oscillating relative weight. We make no claim at \(\alpha=2\).

Write \(H_b=b^2\overline F(b)\), so that the two normalizations in (1) are \(J_2(b)=\overline F(b)H_b\) and \(J_{\rm G}(b)=b^2\overline F(b^2)\).

## 1. Uniform bounds needed to separate the two scales

Use the sorted arrival-epoch workload \(Q_k=(U_k,V_k^{\max})\), with service mark \(B_k\) and following exponential gap \(T_{k+1}\). From zero let \(\tau\) be the first return time, and let \({\cal R}_b(u,v)\) be the expected number of prearrival states with smaller workload \(>b\) before entrance to zero from \((u,v)\), including time zero. At zero use a return rather than an entrance. As in §§1–2 of the stable-tail note, the linear expected return bound \(C(1+v)\), the regenerative ratio, and the deterministic comparisons with the critical one-server walk of increments \(B_{k-1}-T_k\) hold unchanged. Write \(S_k\) for this walk, \(N(v)\) for the Poisson arrival count up to \(v\), and \(Z(v)=\max_{j\le N(v)+1}|S_j|\). The fixed end horizon analogue is denoted \(Z_n=\max_{j\le n}|S_j|\). For each fixed \(c>0\) and integer \(r>\alpha+1\), uniformly for \(v\ge0\), large \(b\),
\[
 \begin{split}
 P(Z(v)>cb)&\le C_r\big[(v+1)\overline F(b)+(v+1)^r b^{-2r}\big],\\
 E[Z(v);Z(v)>cb]&\le C_r\big[(v+1)b\overline F(b)+(v+1)^r b^{1-2r}\big].
 \end{split}
 \tag{2}
\]
Indeed for a deterministic \(n\), truncate the centered services at \(x/R\) where \(R\) is a sufficiently large fixed multiple of \(r\), charge the removed observations by \(C_R n\overline F(x)\), and apply the exponential maximal Bennett bound to the centered truncated increments. When \(n>x^2\) increase the constant and use the trivial bound one. Otherwise their mean correction is \(O(n x\overline F(x))=o(x)\), and the Bennett exponent with jump bound \(O(x/R)\) and total variance \(O(n)\) gives \(C_r(n/x^2)^r\) (its exponent grows at least \(r\log(x^2/n)-O_r(1)\)). The same proof bounds the two signs. The service walk is independent of \(N(v)\), whose \((N(v)+1)^r\) moment is \(O_r((v+1)^r)\). For the centered gap walk use the Poisson martingale up to \(v\) and the exponential forward gap, as in the stable note; its maximal \(2r\)-moment is \(O_r((v+1)^r)\) by Doob and the centered Poisson moments. Summing the bounds gives (2) after integrating over \(x\ge cb\) (regular variation for the first term). Also \(E Z_n=O(\sqrt n)\) by \(L^2\) maximal inequality.

We record three consequences, with enough detail to check that the scales do not mix.

* **Small initial workload.** For \(0\le u\le v\le3b/8\),
\[
 {\cal R}_b(u,v)\le C(v+1)b\overline F(b).
 \tag{3}
\]
The maximum must first cross \(b\) before any such reward. The chance of this before zero is at most \(C(v+1)\overline F(b)\) by Blanchet–Murthy Lemma 16 with parameter \(7/16<1/2\). By their Lemma 2 and Karamata the crossing overshoot has conditional mean \(O(b)\); apply the linear expected return bound at the crossing. This proves (3) uniformly including the endpoint \(v=3b/8\).

* **First pulse and intermediate cutoff.** Let \(d_-=1/8,d=1/4,d_+=3/8\). Define \(\sigma_b\) to be the first cycle index with larger workload \(>d_-b\). On \(\sigma_b<\tau\) write \(Q_{\sigma_b}=(u,v)\), so \(u\le d_-b\), \(v\le d_-b+B_{\sigma_b-1}\), and there is no prior reward. The expected number of possible triggering arrivals \(i<\sigma_b\wedge\tau\) is at most \(E_0\tau\) and tends to \(E_0\tau\). At such an index \(B_i,T_{i+1}\) are fresh. Split the rest of the cycle according as its larger workload first falls to \(\le d_+b\) before (or at) the first smaller-workload crossing of \(db\), or not. In the former case condition at the reset and use (3), bounding the expected subsequent reward by \(C H_b\). In the latter case \(v>d_+b\), and the proof of (6) in the stable note gives the conditional upper bound
\[
 C\,E[(1+v+Z(v)){\bf1}_{Z(v)>c b}] +C(v+1)^2 e^{-c b}
 \tag{4}
\]
for the expected reward on this event. Namely, until crossing \(db\) or an exponential gap of length \(\ge(d_+-d)b\), the initial larger server remains the larger one and the earlier index is at most \(N(v)+1\). Apply the return bound at the crossing; for a long gap coming first, sum its independent exponential probability over the predictable pre-gap indices. This proves (4) for both laws without assuming the order of those stops after the reset. In particular (2)–(4) give
\[
 {\cal R}_b(u,v)\le C_{M_0} H_b
 \quad\big(u\le d_-b,\ d_- b<v\le M_0 b\big),
 \tag{5}
\]
since \(r>\alpha+1\) makes the polynomial terms negligible on this scale. The same inequalities give
\[
 \limsup_{b\to\infty}
 \frac{ E_0[\text{cycle reward};\,M_0 b<v<\eta b^2,\ \sigma_b<\tau]}
 {J_2(b)+J_{\rm G}(b)}
 \le C\big(M_0^{2-\alpha}+\eta^{r+1-\alpha}\big)
 \tag{6}
\]
for fixed \(M_0\ge2,\,0<\eta<1\). For the reset part, (3) costs \(C H_b\), and a first trigger into this band needs \(B_i>(M_0-d_-)b\), giving \(O(M_0^{-\alpha}J_2(b))\). For (4) use (2). The single-jump terms use \(v+1\le C(1+B_i)\), \(B_i>(M_0-d_-)b\). The terms \((v+1)^2\overline F(b)\) and \((v+1)b\overline F(b)\) have trigger expectations of order at most \(C M_0^{2-\alpha}J_2(b)\), by the upper truncated-tail first and second moments. The power terms use \(v+1\le C\min(B_i,\eta b^2)\) and Karamata for moments \(r+1,r>\alpha\); they cost at most \(C\eta^{r+1-\alpha}J_{\rm G}(b)\) and \(O_\eta(b\overline F(b^2))\), respectively. The exponential term is negligible. All these bounds absorb the constant \(E_0\tau\) from the predictable number of opportunities. For \(v>A b^2\), the expected reward is at most the linear return bound integrated over \(B_i>A b^2-d_-b\); its limsup divided by \(J_{\rm G}(b)\) is \(O(A^{1-\alpha})\).

* **Diffusive compact band.** For fixed \(0<\eta<A<\infty\) and \(K<\infty\), the proof of §3 in the stable note, with ordinary Brownian functional CLT and time scale \(b^2\), gives uniformly for \(u\le K,\ \eta\le v/b^2\le A\)
\[
 b^{-2}{\cal R}_b(u,v)-G_{\rm G}(v/b^2)\longrightarrow0,
 \qquad G_{\rm G}(t)=\int_0^t P(\sigma\sup_{r\le s}B^{\rm BM}_r>1)\,ds .
 \tag{7}
\]
Here \(B^{\rm BM}\) is standard Brownian motion. Explicitly, stop at deterministic index \(\lfloor (v/b^2-\delta)b^2\rfloor\), \(\delta>0\); before it the initially blocked workload remains \(\ge\delta b^2/2\) with high probability, so the other workload is exactly the one-server Lindley path there. The \(L^2\) bound just proved and the fact that the largest new service over \(O(b^2)\) slots is \(o_P(b^2)\) give this coupling. The residual expected occupation is \(O(\delta b^2)+o(b^2)\) by the return bound, applying the deterministic walk maximum on bad events. One-time Lindley reflection has the law of the reversed-walk maximum, giving (7) by convergence on fixed times and integration. Let \(\delta\downarrow0\). The averaging over fresh first-trigger marks from bounded \(K\), followed by \(K\to\infty\), is exactly the compact-band argument in the stable note: the normalized trigger measure is \(\alpha t^{-\alpha-1}dt\) and the opportunities have limiting expected count \(E_0\tau\). For unbounded prearrival states (still \(\le d_-b\)), use the linear return bound \(O_A(b^2)\) after triggering and the independent tail requirement \(B_i>\eta b^2-d_-b\). Thus this band contributes, after division by \(E_0\tau\), the coefficient \(\int_\eta^A G_{\rm G}(t)\alpha t^{-\alpha-1}dt\) times \(J_{\rm G}(b)\), with \(o(J_{\rm G}(b))\) error.

## 2. Exact two ordinary-size pulses

The remaining kernel for every fixed \(K,M_0\) is
\[
 \lim_{b\to\infty}
 \sup_{\substack{0\le u\le K\\ d_-\le x=v/b\le M_0}}
 \left|\frac{{\cal R}_b(u,v)}{H_b}-G_2(x)\right|=0,
 \quad
 G_2(x)=\int_0^\infty\!\!\int_0^\infty
 {\bf1}_{\{(x-t)_+>1,\,y>1\}}\big((x-t)_++y-2\big)\alpha y^{-1-\alpha}\,dy\,dt .
 \tag{8}
\]
We prove it explicitly, splitting the possible second pulse by the number of \(B_i>\varepsilon b\) in a deterministic horizon \(n=\lceil Hb\rceil\). Fix \(R>M_0+2\), \(H=M_0+R+2\). The contribution of the horizon event containing a service \(>Rb\) is at most \(C(R^{2-\alpha}+o(1))H_b\), uniformly as \(b\to\infty\) with \(R\) fixed. Indeed reward up to \(n\) is at most \(n\) and expected subsequent reward from the remaining workload is at most \(C(1+v+u+\sum_{i<n}B_i)\). For the indicated event, a union bound and independence give at most
\[
 C\big[(n+v+u+1)n\overline F(Rb)
       + n E[B;B>Rb]+n^2 EB\,\overline F(Rb)\big].
\]
After division by \(H_b\) this is \(O(H^2R^{-\alpha}+H R^{1-\alpha})=O(R^{2-\alpha})\). The same bound cut by the event of at least two services \(>\varepsilon b\) costs \(O_{\varepsilon,H}(b^3\overline F(b)^2)=o(H_b)\): for the expectation of the sum of service times, use \(E[B;B>\varepsilon b]\) times the chance of at least one other large mark, plus \(EB\) times the chance of two other large marks. The probability term has the corresponding two-mark union bound. Both arguments may count a horizon event after the true first return; this is used only for upper bounds.

With no service \(>\varepsilon b\) in the horizon, fix a small tolerance \(\delta>0\) and take \(\varepsilon\ll\delta\) fixed. On this no-jump event, outside probability \(O(b^{-m})\), we have \(\max_{k\le n}|S_k|\le\delta b\) and \(\max_{k\le n}|\sum_{i\le k}T_i-k|\le\delta b\). Here \(m\) is any prescribed fixed exponent on taking \(\varepsilon\) small enough; the gap estimate in particular gives \(\sum_{i\le n}T_i>v\). To verify the stronger walk estimate, apply exponential maximal Bennett to the centered services truncated at \(\varepsilon b\); on this event the truncated walk is the actual one except for the deterministic removed mean, \(O(n\varepsilon b\overline F(\varepsilon b))=o(b)\). With variance \(O_H(b)\) and jump bound \(\varepsilon b\), the Bennett exponent for threshold \(\delta b/3\) is at least \((\delta/(4\varepsilon))\log b-O_{\delta,\varepsilon,H}(1)\). The centered exponential gaps have exponentially small deviation probability on this horizon. On failure with no large service the total workload is deterministically \(O_H(b^2)\); thus the linear mean return and the first \(n\) rewards make its cost \(o(H_b)\) on choosing \(m>\alpha+2\). On good paths the smaller workload is at most \(u+2\delta b\) so there is no reward. The larger workload after \(n\) is also at most \(u+2\delta b\): the update bounds it by the maximum of \((v-\sum_{i\le n} T_i)^+\) and the previous one-server candidate values (each such alternative can subsequently only decrease until another candidate replaces it). Thus (3) bounds the expected remaining reward by \(O(\delta H_b)+o(H_b)\). If the cycle already ended there is no further contribution.

It remains to calculate the reward given exactly one new mark \(B_i/b=y\in[\varepsilon,R]\) at time \(i/b=t\in[0,H]\), with all other service marks \(\le\varepsilon b\). Along every sequence of such conditional states with \(v/b\to x\in[d_-,M_0]\) and \(u\le K\), the scaled reward converges in conditional mean to
\[
 \Phi(x,t,y)= {\bf1}_{\{r>1,\ y>1\}}\,(r+y-2),\qquad r=(x-t)_+ ,
 \tag{9}
\]
whenever \(r\ne1,\ y\ne1\). Here is the fluid calculation and the late-time justification. The other service marks are independent with the truncated conditional law, whose mean tends to one and variances are uniformly bounded. The entire centered partial sums and gaps divided by \(b\) tend to zero uniformly in probability over \(Hb\) steps, and the maximum other mark and gap divided by \(b\) also vanish (use \(O(b)\overline F(c b)\to0\)). Before the new mark the deterministic comparisons yield smaller workload \(o_P(b)\) and larger workload \(b(x-s)_++o_P(b)\) uniformly at arrival times \(s=k/b\). A lower bound for the latter is \((v-\sum_{i\le k}T_i)^+\), and the upper bound is its maximum with the one-server candidate maximum. The second mark therefore creates the fluid workload pair \((\min(r,y),\max(r,y))\). At macroscopic times afterward with positive smaller workload the normalized total decreases at speed one. The difference decreases at speed one until reaching zero, then stays zero: before clipping, the discrete difference updates by \(D\mapsto|D-B_j|\); while above the maximum other mark it decreases by \(B_j\), and afterward stays within the maximum other mark. Along any compact interval on which the indicated fluid smaller workload is positive these two equations are exact up to the vanishing uniform centered-path errors. Indeed a first clipping step cannot occur there since the deterministic fluid smaller workload stays bounded from zero and the largest gap divided by \(b\) vanishes. After the positive fluid pair drains, start the deterministic bounds slightly before the drain; they keep both workloads arbitrarily small in fluid units throughout the rest of the horizon. If \(r=0\), the same one-pulse bounds directly keep the smaller workload \(o_P(b)\). The fluid smaller workload following the mark is constant at \(\min(r,y)\) until equalization and then decreases at speed \(1/2\). Its duration above 1 is consequently (9). When \(r>0\), the new mark is before the initial larger workload empties, and the actual queue cannot return to zero beforehand; if \(r=0\), the postmark fluid delay is zero even if a true cycle is still running. For \(r>0\) the postmark drain is before \(H\), since \(t+r+y=x+y<H\).

For completeness the expected residual after the deterministic horizon contributes \(o(b)\) under these conditional paths. When \(r>0\) this follows from workloads \(o_P(b)\) at time \(n\), the linear return estimate and uniform integrability of the workload divided by \(b\). The latter follows from the bound by \(u+v+yb+\sum_{j\ne i}B_j\), whose normalized square is uniformly bounded. When \(r=0\) the smaller workload differs from zero by \(o_P(b)\) but a new large residual can remain. Uniformly for \(w_1=o(b),\,w_2=O(b)\) with fresh independent future arrivals, \({\cal R}_b(w_1,w_2)=o(b)\): run a further deterministic \(O(b)\) slots past the maximal initial residual, use the ordinary uniform law of large numbers to make the prelimit smaller workload \(o_P(b)\) and both workloads \(o_P(b)\) at the end, and apply the linear return estimate as before. This argument is uniform by subsequences over bounded \(w_2/b\); the coarser linear bound and uniform integrability handle exceptions at time \(n\). This covers late marks as well as cycles already finished. The reward limited to the horizon is bounded by \(Hb\), and the fluid trace spends zero time exactly at level one if \(r\ne1,y\ne1\); hence its normalized occupation converges in mean. These facts prove (9).

Averaging over the independent exact-one positions and marks, the factor \((1-\overline F(\varepsilon b))^{n-1}\to1\). The normalized count measure of positions is \(dt\) and the service measure \(P(B/b\in dy)/\overline F(b)\) converges vaguely to \(\alpha y^{-1-\alpha}dy\). The convergence in (9) is sequentially uniform away from the two boundary sets, and conditional mean reward divided by \(b\) is uniformly bounded on these compact integration ranges by the return estimate and finite truncated-service means. Excluding arbitrarily small neighborhoods of the boundaries (zero limiting \(dt\,dy\)-measure) therefore gives the integral of \(\Phi\) for \(t\in[0,H]\), \(y\in[\varepsilon,R]\). In particular the leading term does not depend on \(\varepsilon<1\). Let \(\delta\downarrow0\), taking \(\varepsilon\) sufficiently small at each choice, and then \(R\uparrow\infty\). The errors from zero, multiple and oversized second marks just bounded show (8), uniformly by the same subsequence argument in \(x\).

## 3. Combining the bands and identifying the constants

Choose \(d_0=3/16\), strictly between \(d_-\) and \(d\). For \(v/b\in[d_0,M_0]\), (8) averages over the first-trigger opportunities in the same way as (7), but the service mark is scaled by \(b\). A fresh mark \(B_i/b\) in this interval, away from the endpoints, gives \(v/b=B_i/b+o(1)\) and the first trigger, conditional on bounded prior workload and gap \(\le\sqrt b\). Conversely on that gap event a trigger in this band has \(B_i/b=v/b+o(1)\), and endpoint discrepancies have vanishing relative mass by regular variation. The exceptional gap has exponentially small probability (times the linear return from bounded \(v/b\)). For discarded prearrival workloads \(>K\) use the independent requirement \(B_i>(d_0-d_-)b\) and (5); the error after division by \(J_2(b)\) is bounded by a constant times their expected opportunity count, tending to zero as \(K\uparrow\infty\) by the finite mean cycle. After dividing by \(E_0\tau\), the coefficient for this band is \(\int_{d_0}^{M_0}G_2(x)\alpha x^{-1-\alpha}dx\).

The below-threshold band \(d_-b<v<d_0b\) contributes \(o(J_2(b))\). In fact \(P_0(\sigma_b<\tau)=O(\overline F(b))\) by Blanchet–Murthy Lemma 16 from zero with target \(d_-b\), and we show \({\cal R}_b(u,v)=o(H_b)\) uniformly for \(u\le d_-b,\ v<d_0b\). Repeat the mark split of §2. The multiple and oversized mark bounds, and the failed no-mark truncation bound, are unchanged. On a successful no-mark truncation the maximal workload before \(n\) is \(v+2\delta b<b\). Moreover both workloads are \(O(\delta b+1)\) at \(n\). To check this last assertion, all gaps are at most \(2\delta b+1\) by the uniform gap-sum estimate. Until the smaller first becomes \(\le2\delta b+1\) there is no clipping, and the workload sum has declined by \(k+O(\delta b)\) after \(k\) steps. Thus that first small workload occurs by \(u+v+O(\delta b+1)\) steps. Restart there. The smaller now stays \(O(\delta b+1)\) by the deterministic one-server bound, and the larger is bounded by the maximum of the restarted smaller-server candidates and its initial value less elapsed time. It is therefore \(O(\delta b+1)\) after another \(d_0b+O(\delta b+1)\) steps. Equation (3) gives the same \(O(\delta H_b)+o(H_b)\) residual error.

For exactly one new mark in \([\varepsilon b,Rb]\), before it the maximal workload is at most \((d_0+o_P(1))b\) by (2) and the conditional uniform law of large numbers; immediately afterward the smaller is thus at most \((d_0+o_P(1))b\). With no other new macroscopic mark the smaller stays at most \((d_0+o_P(1))b\) by the restarted one-server bound, so conditional occupation on the horizon is \(o(b)\). For the conditional residual after the horizon, if the new mark comes by step \(b\), the sum/difference fluid formulas of §2 drain any positive pair before \(H b\); there is ample time since its initial total is at most \((R+2d_0+o_P(1))b\). If its initial smaller workload is \(o_P(b)\), use the one-pulse argument of §2 instead. If the new mark comes later than step \(b\), applying the preceding successful-truncation deterministic drain with errors \(o_P(b)\) before that mark shows that the old workloads had already shrunk to \(o_P(b)\). Hence its postmark smaller is \(o_P(b)\) and the same one-pulse argument gives \(o(b)\) residual. The uniform integrability justification is the one in §2. Thus a single new mark contributes \(o(H_b)\) after averaging, and letting \(\delta\downarrow0\) and \(R\uparrow\infty\) proves the uniform claim. Consistently \(G_2(x)=0\) for \(x\le1\).

Use (6), the large-\(v\) cutoff, \(M_0\to\infty,\eta\downarrow0,A\to\infty\), and the two compact equivalent coefficients to get (1). In the diffusive band,
\[
 \int_0^\infty G_{\rm G}(t)\alpha t^{-1-\alpha}dt
 =\frac{E(\sigma|Z|)^{2(\alpha-1)}}{\alpha-1}
\]
by Tonelli, scaling, and the Brownian reflection principle. In the two-pulse band, substituting \(r=x-t>1\) and integrating over \(x\ge r\) gives
\[
 \int_0^\infty G_2(x)\alpha x^{-1-\alpha}\,dx
 =\int_1^\infty r^{-\alpha}
       \int_1^\infty(r+y-2)\alpha y^{-1-\alpha}\,dy\,dr
 =\frac{1}{(\alpha-1)(\alpha-2)}+\frac{1}{(\alpha-1)^2}.
\]
These integrals are finite in their stated range. The normalization by the expected regenerative length cancels the same factor in each predictable count. This proves (1).
