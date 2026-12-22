# Almost-sure condensation in the unbalanced Aldous–Huang city process

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

In the city-founding process of [Aldous and Huang, *A Spatial Model of City Growth and Formation* (2012), §2 and §3, equation (9)](https://arxiv.org/pdf/1209.5120v1#page=2), an immigrant arrives at a uniform point \(y\) of the unit square. At population \(t\), a city at \(x_i\) of size \(N_i(t)\) exerts influence \(c_0 N_i(t)^\alpha/|y-x_i|^\beta\). Write \(I_t(y)\) for the maximum influence. The immigrant founds a city at \(y\) with probability \(1/(1+I_t(y))\), and otherwise joins the winner. Start with one uniform city. Use the same definition on the unit cube \(D=[0,1]^d\), and put \(p=d\alpha/\beta\).

**Theorem.** For every \(c_0,\alpha,\beta>0\) with \(p>1\), almost surely there is a nonempty finite set of cities \(S_+\) such that
\[
 \left(N_i(t)/t\right)_i\longrightarrow (z_i)_i \quad\text{in }\ell^1,
 \qquad \operatorname{supp}z=S_+ .
\]
Birth-order labels not yet present are assigned zero population. The cities outside \(S_+\) have a finite common upper bound on their populations, which may depend on the realization. The positive limit weights satisfy the area-balance equation for the multiplicatively weighted Voronoi cells on \(S_+\): the Lebesgue volume of city \(i\)'s winning cell at weights \(z\) is \(z_i\). In particular \(N_{(1)}(t)/t\to\max_i z_i>0\). 

Let \(M_t\) count all cities, set \(J(y)=c_0\max_{i\in S_+}z_i^\alpha |y-x_i|^{-\beta}\), and let \(a_t=\sum_{s=1}^{t-1}s^{-\alpha}\). For \(0<\alpha\le1\), almost surely for every continuous \(h\) on \(D\),
\[
 \frac{1}{a_t}\sum_{\text{cities }i\text{ born by }t}h(x_i)
       \longrightarrow \int_D h(y)J(y)^{-1}\,dy .
\]
Thus \(M_t\sim(\int J^{-1})t^{1-\alpha}/(1-\alpha)\) for \(\alpha<1\) and \(M_t\sim(\int J^{-1})\log t\) for \(\alpha=1\), with strictly positive, finite random coefficients. For \(\alpha>1\) only finitely many cities are born in this regime.

**Original scope.** In the square, [Aldous's 2007 notes, printed pp. 8 and 11–14, Theorem 2(b), Lemmas 7–8 and Remark (ii)](https://www.stat.berkeley.edu/~aldous/Research/OP/cities-notes.pdf#page=8) obtained \(N_{(1)}(t)=t^{1-o_{\mathbb P}(1)}\) for \(\beta<2\alpha\), and explicitly asked for almost-sure growth of that order. The stronger positive limiting share above answers that question. [Aldous–Huang 2012, §4, pp. 9–10 and equation (10)](https://arxiv.org/pdf/1209.5120v1#page=9) ask whether for \(\alpha=1\) the ranked population vector has the Chinese-restaurant-type limit with every coordinate positive. For \(0<\beta<2\) it instead has an almost-sure **finite** support limit even though there are infinitely many births. We do not classify the law or number of limiting positive weights, prove monopoly, or settle the regime \(\beta\ge 2\alpha\). [Ferudun, 14 October 2026, §§2–3 and 8](https://eulersolve.org/papers/amr-096-0023/) already obtained the packing bound below on the square, proved finite births for \(\alpha>1\) for all \(\beta>0\), and gave two-city nonmonopoly examples on part of the unbalanced regime. The log influence and geometric large-city implication below are Aldous's. The improvements are the summable drift comparison, finite reduction with continuing births, and a perturbed-gradient argument proving actual population convergence.

## 1. The log influence has only a summable negative drift

We use \(M_t=O(t^\theta)\) almost surely, with \(\theta=d/(\beta+d)<1\). Here is the packing-plus-count argument of Ferudun, extended directly to the cube. Fix a horizon \(T\) and a threshold \(L=T^{1-\theta}\). The subset of births through \(T\) at positions of then influence at most \(L\) is pairwise \((c_0/L)^{1/\beta}\)-separated: the older site already exerts at least \(c_0 r^{-\beta}\) at distance \(r\). Its cardinality is \(O(1+L^{d/\beta})=O(T^\theta)\). At each step the conditional probability of a birth at influence greater than \(L\) is at most \(1/L\). Iteration of the conditional moment-generating-function inequality bounds the exponential moment of their count at parameter one by \(\exp((e-1)T/L)\). Thus with exception probability \(\exp(-c T^\theta)\) the latter count is \(O(T^\theta)\) as well. Take dyadic \(T\) and interpolate by monotonicity.

Let \(A_i(t)\) be the volume of a city's full winning cell and \(b_t=\inf_{y\in D}I_t(y)\), both measurable from the history \(\mathcal F_t\). Cells partition up to null ties because the sites are almost surely distinct, and each pairwise equality set is a sphere or hyperplane. The largest city gives \(b_t\ge c (t/M_t)^\alpha\) by the cube diameter. Put \(V_t=\int_D\log I_t(y)\,dy\). If immigrant \(t+1\) joins city \(i\), then on its old cell the log influence increases by exactly \(\alpha\log(1+1/N_i(t))\), and it never decreases elsewhere. Given \(\mathcal F_t\), the probability of this event is at least \(A_i(t)b_t/(1+b_t)\). The sharp elementary correction is \(\log(1+1/N)\ge1/(N+1)\), so Cauchy–Schwarz with every city included yields
\[
 E[V_{t+1}-V_t\mid\mathcal F_t]
 \ge \alpha\,\frac{b_t}{1+b_t}\sum_i\frac{A_i(t)^2}{N_i(t)+1}
 \ge\alpha\,\frac{b_t}{1+b_t}\frac1{t+M_t}.
\]
Accordingly \(\Phi_t=V_t-\alpha\log t\) has conditional drift at least \(-e_t\), where
\[
 e_t=\alpha\left(\frac{M_t}{t^2}+\frac1{t(1+b_t)}\right),
 \qquad \sum_t e_t<\infty \quad\text{a.s.}
\]
The latter follows from the packing bound and \(b_t\ge c(t/M_t)^\alpha\).

A union bound by influence balls gives, for \(u>0\),
\[
 \operatorname{vol}\{I_t/t^\alpha>u\}
 \le D_t u^{-d/\beta},\qquad
 D_t=\omega_d c_0^{d/\beta}\sum_i (N_i(t)/t)^p ,
\]
where \(\omega_d\) is unit-ball volume. Apply this to \(I_t/(t^\alpha D_t^{\beta/d})\), and integrate its positive log part. It follows that
\[
 \Phi_t\le \frac{\beta}{d}(1+\log D_t)
       \le C+\frac{\beta}{d}(p-1)\log (N_{(1)}(t)/t).
 \tag{1}
\]
In particular \(\Phi_t\le C\) deterministically. It is also bounded below by \(C'-\alpha\log t\), since every \(I_t\ge c_0d^{-\beta/2}\). Integrability at each finite time is therefore automatic. The nonnegative process \(X_t=C-\Phi_t\) satisfies \(E[X_{t+1}\mid\mathcal F_t]\le X_t+e_t\) and hence converges to a finite real almost surely. Explicitly, if \(\tau_L=\inf\{t:\sum_{s\le t}e_s>L\}\), then \(X_{t\wedge\tau_L}+L-\sum_{s<t\wedge\tau_L}e_s\) is a nonnegative supermartingale. Its convergence gives the assertion on \(\{\sum e_t\le L\}\), and their union exhausts almost every path. Now (1) gives \(\liminf_tN_{(1)}(t)/t>0\) almost surely. This argument does not presume a unique winner city across times.

## 2. Only a finite set can supply the macroscopic populations

Whenever some city has share at least \(\eta>0\), the conditional probability of a join to city \(i\) is at most \(C_\eta(N_i(t)/t)^p\). Indeed, a point \(y\) won by \(i\) satisfies \(|y-x_i|\le\sqrt d\,(N_i(t)/(\eta t))^{\alpha/\beta}\) by comparison to that city. The estimate also covers the large city itself with a larger \(C_\eta\).

Fix an integer \(K\ge2\) with \((p-1)(K-1)>1\). For fixed integer \(T\) and rational \(\eta>0\), stop if the largest share drops below \(\eta\) at any time from \(T\). A city born at time \(m\ge T\) can reach \(K\) before stopping only if it receives \(K-1\) successive joins at population times \(m\le t_1<\cdots<t_{K-1}\). Until the \(K\)-th resident its probability of such a next join at time \(t\) is at most \(C_\eta K^p t^{-p}\). For each ordered tuple, conditional iteration bounds the probability of these being the first \(K-1\) such joins and preceding the stop by the product of the bounds: impose the prior conditions of no stop and no \(K\)-th resident at each time, which are measurable before its arrival. The birth at \(m\) is also known before any of those arrivals. Summation over the tuples gives an upper bound \(C_{\eta,K} m^{-(p-1)(K-1)}\). This is summable in \(m\), even without an additional birth-probability factor. Borel–Cantelli and the countable union of events on which the stop is never reached show that only finitely many cities ever hit \(K\).

Thus almost surely there is a finite set \(S\) of such cities, observed by some finite time, with all others forever below \(K\). Their combined population is at most \(K M_t=o(t)\), so \(\sum_{i\in S}N_i(t)/t\to1\). The next step requires convergence within the finite set, not just compactness.

## 3. The finite winners converge despite the other arrivals

We first record the geometric potential used for these fixed sites, also used for the deterministic area equation [in the separate fixed-city note](../s0504-aldous-fixed-city-multistability/aldous-fixed-city-balanced-dependent-limits.md). Put \(\gamma=\alpha/\beta\). For a real vector \(q\ne0\) on the labels of \(S\), let \(A_i(q)\) denote the cell volumes for weights \(|q_i|^{2\gamma}\) compared by \(|q_i|^{2\gamma}/|y-x_i|\); a zero weight has volume zero. Then
\[
 H_0(q)=\frac{1}{4\gamma}\int_D
       \log\max_{i\in S}\frac{|q_i|^{2\gamma}}{|y-x_i|}\,dy
           -\frac14|q|^2,\qquad
 G_i(q)=\partial_i H_0(q)=\frac12\left(\frac{A_i(q)}{q_i}-q_i\right)
 \tag{2}
\]
with the ratio set to zero at \(q_i=0\). For nonzero coordinates, dominated differentiation away from the null ties gives the displayed derivative. On any compact annulus away from \(q=0\), comparison with a site having weight bounded below gives \(A_i(q)\le C|q_i|^{2p}\) for small \(q_i\), and indeed on the whole annulus after increasing \(C\). The log integral is continuous by domination using the finitely many integrable log singularities, so the estimate \(A_i(q)/|q_i|\le C|q_i|^{2p-1}\) gives the derivative at zero by the one-coordinate mean value theorem. The areas are continuous by dominance off ties. To see definability, before integrating introduce the independent variables \(v_i=|q_i|^{4\gamma}\). The maximum of \(v_i/|y-x_i|^2\) is positive semialgebraic off a finite null set; its logarithm times the indicator of \(D\) is an integrable constructible function of \((v,y)\), with arbitrary values on the null set. Its integral is constructible by [Cluckers–Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373#page=3), and the real powers can then be substituted definably in \(\mathbb R_{\mathrm{an},\exp}\).

In fact \(G\) is Hölder on each such compact annulus. Here are elementary details needed for the rate, not just continuity. For distinct \(x_i,x_j\), the normalized comparison polynomial \(u_j|y-x_i|^2-u_i|y-x_j|^2\), \(u_i+u_j=1,\ u_i,u_j\ge0\), has a slab of width \(h\) about zero of volume \(O(\sqrt h)\), uniformly over \(u\). If \(|u_i-u_j|\) is bounded below, integrate a one-dimensional quadratic with that leading coefficient along a coordinate. Otherwise the directional derivative along the line of the sites is bounded away from zero throughout the cube, on choosing the threshold sufficiently small, and Fubini gives even \(O(h)\). For \(\delta=|q-q'|\) and \(b=\min(1,4\gamma)\), the unnormalized comparison changes by \(O(\delta^b)\). Ignore cells whose winning coordinate has modulus at most \(\epsilon\) in the relevant configuration, losing area \(O(\epsilon^{2p})\). For every remaining winner change, the comparison in \(q\) between the old and new winners has \(v_i+v_j\ge\epsilon^{4\gamma}\) because at least the old winner has that modulus. The normalized slab estimate bounds the remainder by \(O(\delta^{b/2}\epsilon^{-2\gamma})\), after summing finitely many pairs. Take \(\epsilon=\delta^{b/(8\gamma)}\). This proves some Hölder exponent \(b'>0\) for the \(A_i\). To divide by \(q_i\), separate \(\min(|q_i|,|q_i'|)\le2\epsilon'\), when both ratios are \(O((\epsilon')^{2p-1})\) for \(\delta<\epsilon'\), from the complement, where their difference is \(O(\delta^{b'}/\epsilon'+\delta/(\epsilon')^2)\); take \(b'\le1\) and \(\epsilon'=\delta^{b'/4}\). This gives the claimed Hölder bound including zero coordinates.

For the stochastic step, the set \(S\) need not be known in advance. For each deterministic integer \(T\), select \(S_T=\{i:N_i(T)\ge K\}\) from \(\mathcal F_T\). Fix rational \(\eta>0\) and integer \(C_1\), and stop at the first \(t\ge T\) where some outsider hits \(K\), \(S_T\) has no city with share at least \(\eta\), or \(M_t>C_1 t^\theta\). The events of never stopping cover almost every path by §§1–2 as \(T,\eta,C_1\) range over a countable family. Work with \(S_T\) and this predictable pre-arrival restriction (further stopping all martingale increments after the stop), and on a never-stopped path abbreviate \(S_T\) to \(S\). Let \(q_{t,i}=\sqrt{N_i(t)/t}\) for \(i\in S\). This vector stays in a compact annulus, and \(|q_t|\to1\). 

If \(P_{t,i}\) is the actual conditional join probability of \(i\in S\), then \(0\le P_{t,i}\le A_i(q_t)\le Cq_{t,i}^{2p}\). A birth has chance \(O(t^{-\alpha})\) since \(S\) contains a current macro; the whole region where outsiders win has area \(O(M_t t^{-p})\) by the individual area bound and \(N_i(t)<K\) for outsiders. Consequently
\[
 0\le A_i(q_t)-P_{t,i}\le \min(C q_{t,i}^{2p},C t^{-\nu}),\qquad
 \nu=\min(\alpha,p-\theta)>0.
\]
In particular its ratio to \(q_{t,i}\) is \(O(t^{-\nu(1-1/(2p))})\). The randomness of \(q_{t+1,i}-q_{t,i}\) is a Bernoulli of mean \(P_{t,i}\) times
\[
 \frac{1}{\sqrt{t+1}\,(\sqrt{N_i(t)+1}+\sqrt{N_i(t)})}
       =\frac1{2t q_{t,i}}+O\!\left(\frac1{t^2 q_{t,i}^3}\right).
\]
Its other term is \(q_{t,i}((1+1/t)^{-1/2}-1)\). Using \(q_{t,i}\ge t^{-1/2}\), \(p>1\), and multiplying the displayed error by \(P_{t,i}\le C q_{t,i}^{2p}\), we have
\[
 E[q_{t+1}-q_t\mid\mathcal F_t]=t^{-1}G(q_t)+O(t^{-1-\rho}),
 \quad E[|q_{t+1}-q_t-E[q_{t+1}-q_t\mid\mathcal F_t]|^2\mid\mathcal F_t]
       \le Ct^{-2}
 \tag{3}
\]
for some \(\rho>0\). The variance bound follows from \(P_{t,i}/(t q_{t,i})^2\le Ct^{-2}\); constants can depend on the stopped family. Actual step size is \(O(t^{-1/2})\).

Let \(B_t\) be the sum through step \(t-1\) of the centered stopped increments. The bound in (3), Doob's \(L^2\) inequality on dyadic tails and Borel–Cantelli give \(B_t\to B_\infty\), with \(|B_t-B_\infty|=O(t^{-1/4})\) almost surely. In logarithmic time \(s_t=\sum_{j=T}^{t-1}1/j\), linearly interpolate both \(q_t\) and \(B_t\). On a never-stopped path put \(u=q^{\rm lin}+B_\infty-B^{\rm lin}\); subtracting the noise in (3), then using the Hölder bound and the step-size bound, yields for almost every sufficiently large \(s\)
\[
 \dot u(s)=G(u(s))+e(s),\qquad |e(s)|\le C e^{-c s},\qquad
 |u(s)-q^{\rm lin}(s)|\longrightarrow0
 \tag{4}
\]
for a deterministic \(c>0\) or a smaller positive pathwise choice. \(u\) remains in an annulus; its coordinates are not required positive because (2) was extended across zero.

For completeness, the general gradient conclusion from (4) needs no isolated stationary points or power form of a Łojasiewicz inequality. Set \(r=e^{-cs}\), and augment the **ascending** potential by \(\widetilde H(u,r)=H_0(u)-Lr^2\). For large fixed \(L\),
\[
 \frac{d}{ds}\widetilde H
    \ge \tfrac12 |G(u)|^2+(2Lc-C^2/2)r^2
    \ge c_1\|\nabla\widetilde H\|^2,\qquad
 \|(\dot u,\dot r)\|\le c_2\|\nabla\widetilde H\|.
\]
The first inequality is from \(G\cdot e\ge-|G|^2/2-C^2r^2/2\), and the second uses \(\partial_r\widetilde H=-2Lr\). The pair path is bounded and eventually Lipschitz, its energy increases to a finite limit \(\ell\), and its gradient tends to zero since it is uniformly continuous along the path and has square integrable norm. At an accumulation point apply the [Kurdyka–Łojasiewicz gradient inequality for \(C^1\) definable functions](https://www.numdam.org/item/AIF_1998__48_3_769_0/) to \(-\widetilde H\), using energy gap \(\ell-\widetilde H\). If \(\psi\) is its desingularizing function, the two displayed estimates bound length up to first exit from the local neighborhood by \((c_2/c_1)\psi(\ell-\widetilde H)\) at entry: differentiate \(-\psi(\ell-\widetilde H)\), using \(\psi'\|\nabla\widetilde H\|\ge1\). Choosing entry near the accumulation point at an arbitrarily small gap prevents exit and yields convergence. Thus \(q_t\) converges to a nonnegative unit vector \(q_*\) with \(G(q_*)=0\). Its positive squares solve the area equation, and mass outside \(S\) is \(o(t)\), proving the stated \(\ell^1\) convergence.

Each city in \(S\) with limiting share zero in fact stops growing. For any \(\kappa>0\), once that share is sufficiently small and the large-city lower bound holds, its actual conditional join probability is at most \(\kappa N_i(t)/t\) by \(p>1\). Localize by stopping at failure of those conditions from each deterministic start. Then \(N_i(t)/\prod_{s=T}^{t-1}(1+\kappa/s)\), stopped at that time, is a nonnegative supermartingale. Its convergence on the eventually-small paths gives \(N_i(t)=O(t^\kappa)\) almost surely on them. Choose \(0<\kappa<1-1/p\); the conditional join probabilities are then summable, so conditional Borel–Cantelli proves finitely many joins on those paths. This holds simultaneously over the countable birth labels. Together with the outside cap \(K-1\), this proves the common finite bound away from the positive support.

## 4. Founding rate and locations

The normalized influence from cities outside \(S_+\) tends to zero in Lebesgue measure on almost every path: if their common cap is \(K_*\), the set where their influence divided by \(t^\alpha\) exceeds fixed \(u>0\) has volume at most \(C u^{-d/\beta}M_t(K_*/t)^p\to0\). For \(S_+\) the influence converges pointwise away from its sites to \(J(y)\). A surviving large city gives a positive lower bound for \(I_t/t^\alpha\) uniformly in \(y\) eventually on each path. Hence
\[
 \frac{t^\alpha}{1+I_t(\,\cdot\,)}\longrightarrow J^{-1}
           \quad\text{in }L^1(D)\quad\text{a.s.}
\]
The value of \(J^{-1}\) at its finitely many sites can be set to zero. It is positive almost everywhere and bounded above. For bounded continuous \(h\), if \(Y_{t+1}\) is \(h(y)\) on a birth at the next immigrant's position and zero otherwise, its conditional expectation divided by \(t^{-\alpha}\) therefore tends to \(\int hJ^{-1}\). Its conditional variance is \(O_\omega(t^{-\alpha})\) eventually by the same macroscopic lower bound. For \(\alpha\le1\), \(\sum t^{-\alpha}/a_{t+1}^2<\infty\), so the weighted martingale series of centered increments divided by \(a_{t+1}\) converges a.s. (localize the cumulative predictable variance), and Kronecker's lemma removes this normalization inside the sum. Ordinary weighted averaging gives the result. A countable dense family in \(C(D)\), including \(1\), and the resulting bound on \(M_t/a_t\) make it simultaneous for all continuous \(h\). For \(\alpha>1\) the conditional birth probabilities themselves are summable, giving the last assertion.