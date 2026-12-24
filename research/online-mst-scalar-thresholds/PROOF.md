# The sharp scalar-threshold cost of an online spanning tree

Research manuscript, December 2026. The unrestricted existence result is prior work, not a novelty claim.

## 1. The result and earlier work

The graph is the complete graph on \(n\) vertices, initially without purchased edges. In the **single-offer model**, every pair is offered once in a uniform random order, with independent \(\mathrm{Uniform}[0,1]\) edge weights. In the **Poisson model**, every pair independently has offers \((t,w)\) from a Poisson process of intensity \(dt\,dw\) on \([0,1]\times [0,\infty)\). An online algorithm purchases only edges currently crossing its components and must finish with a spanning tree. State \(b\) below means the number of components minus one.

A **scalar-threshold algorithm** chooses a common predictable nonnegative cutoff \(\theta_t\); it purchases a crossing offer precisely when its weight is at most \(\theta_t\). The cutoff can use all past offers, states, and private randomness, as well as the time, but cannot be tailored to the pair or weight of the current offer. If edge order rather than continuous timestamps is supplied in the single-offer model, independent uniform order statistics can be privately simulated in sequence. There we allow the following single exception to the scalar cutoff: if rejecting the current edge would disconnect the graph given by the purchased forest and the edges still unseen after this offer, purchase it. This compulsory-edge safeguard only relaxes the threshold, and is needed to rule out a nonzero failure probability. The rule can always change to the common threshold \(1\) in that model. Let \(A_n^{\rm S}, A_n^{\rm P}\) be the infima of the expected costs over these scalar classes, respectively, subject to completing a tree.

**Theorem.** Let \(\mathsf G=\sum_{j=0}^{\infty}(-1)^j/(2j+1)^2\) be Catalan's constant. Then
\[
\lim_{n\to\infty} A_n^{\rm S}=\lim_{n\to\infty} A_n^{\rm P}
=\left(\mathsf G+\frac{\pi}{4}\log 2\right)^2
=2.132657512\ldots .
\tag{1}
\]
In particular, the unrestricted optimal expected costs in both models have limit superior at most (1).

The question of existence and value for the **unrestricted** cost starts with [Aldous, Angel and Berestycki, June 2008](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf) and is stated on [Aldous's open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html). Their upper bound \(4\) uses a crude comparison and their §4 uses threshold completion. [Frieze–Pegden, Theorem 1.6, §7.1.1](https://www.math.cmu.edu/~af1p/Texfiles/Purchasing.pdf#page=19) give an unrestricted single-offer upper bound below \(2.31\) by an initial fixed-threshold Erdős–Rényi forest then type-dependent joining of small trees to its giant. [Zhangsong Li, public draft posted December 4, 2026](https://github.com/Zhangsong-Li/Zhangsong-Li.github.io/commit/4eab93dfc3597e771f7695af068025ea027f45dc), [pinned TeX](https://github.com/Zhangsong-Li/Zhangsong-Li.github.io/blob/fefa8430d67a8055913d7504d5db103507135d07/Vibe%20Mathing/Online_MST.tex), proves the common unrestricted limit via finite component penalties and obtains \(2\log^2(1+\sqrt 2)\le C\le4\), without evaluating it. [Matthias Irlbeck](https://github.com/MatthiasIrlbeck/online-mst-lean/blob/d190e321ef333ecfffd75db40caf1d1ba4c246c9/paper/Convergence_of_the_Random_Order_Online_MST_Model.tex) also establishes convergence and gives a deterministic characterization for the unrestricted uniform single-offer model. Our scalar theorem and better unrestricted upper bound below require none of those results. In particular (1) is **not** claimed to equal the unrestricted optimum. The novelty distinction is exact optimality under a common cutoff, even allowing history dependence, plus the improved general-purpose upper bound. Targeted searches for this constant and rule in arXiv, aiXiv, repository and competitor indexes found no match, not an exhaustive priority guarantee.

Put \(\rho(s)=0\) on \(0\le s\le1\), and for \(s>1\) let it be the positive root of \(1-\rho=e^{-s\rho}\). Write
\[
I_S=\int_0^S\sqrt{1-\rho(s)^2}\,ds,\qquad I=\lim_{S\to\infty} I_S .
\]
The first probabilistic step proves the common scalar optimum to be \(I^2/4\).

## 2. Two elementary control inputs

In the single-offer model assign independent uniform timestamps to all pairs, independent of their weights. Their order statistics are independent of the ordered list of pair identities and weights; generating the next simulated time given the past is permissible without changing the infimum. Given the complete observed past (but not future simulated times), each unseen edge has hazard \(1/(1-t)\), with independent uniform weight. In the Poisson model each pair has fresh mark intensity \(dt\,dw\) in this same sense.

We use two uniform estimates on the unseen graph \(H_t\) of the single-offer model. First, there is an absolute \(D\) such that with probability \(1-O(e^{-c n})\), for all times, all disjoint \(B,C\), and all \(B\) internally,
\[
\left|e_{H_t}(B,C)-(1-t)|B||C|\right|\le Dn^{3/2},\qquad
\left|e_{H_t}(B)-(1-t)\binom{|B|}{2}\right|\le Dn^{3/2}.
\tag{2}
\]
At a fixed time Hoeffding applies to the independent unseen indicators. A union bound over at most \(3^n+2^n\) choices of sets and a uniform time grid of mesh \(n^{-2}\), followed by monotonic interpolation, proves (2). The expectation changes by at most one between adjacent grid times. Second, simultaneously for every \(t\le t_*=1-n^{-1/2}\) and all nontrivial cuts \(B\),
\[
|\partial_{H_t}B|\ge (1-t)|B|(n-|B|)/4
\tag{3}
\]
with probability at least \(1-\epsilon_n,\ \epsilon_n=O(e^{-c'\sqrt n})\). At a fixed dyadic remaining time \(p=1-t\ge(2\sqrt n)^{-1}\), the cut with smaller side \(k\) has mean at least \(p n k/2\), and the probability of falling below half the mean is at most \(e^{-c_0\sqrt n\,k}\). Union over the at most \(2n^k\) cuts and over dyadic \(p\) then interpolate with the next smaller \(p\) (at least half the intervening value). Both estimates hold for adaptive sets because they hold simultaneously for all sets. In particular no compulsory edge occurs before \(t_*\) on (3), because the still-unseen graph after each current offer is connected.

We also record a uniform completion bound. If the remaining time is \(\delta=1-h>0\), from any online prefix through \(h\) one can finish with expected extra cost at most
\[
4\,\mathbb E b_h/(n\delta)\quad\hbox{in the Poisson model},
\qquad
64\,\mathbb E b_h/(n\delta)+o(1)\quad\hbox{in the single-offer model}.
\tag{4}
\]
The single-offer statement permits wrapping the prefix in the compulsory-edge safeguard and includes the cost change of the prefix in the \(o(1)\), uniform for fixed \(\delta\). Both completions are scalar. Here and below, whenever the threshold exceeds the support in the single-offer model it is equivalent to \(1\).

For a partition with \(b+1\) blocks, the number \(M\) of complete-graph pairs crossing the blocks is at least \(nb/2\): the sum of the squared block sizes is maximized at \(n-b,1,\ldots,1\). In the Poisson model use \(\theta_t=4/[n(1-t)]\). The merger rate is at least \(2b/(1-t)\), so the expected residual at \(t\) conditional at \(h\) is at most \(b_h((1-t)/\delta)^2\). This proves eventual completion almost surely, since the residual is integer and nonincreasing. For purchase times \(\tau\in(h,t_0]\), integration by parts gives
\[
\sum_\tau\theta_\tau=\theta_h b_h-\theta_{t_0} b_{t_0}+\int_h^{t_0}\theta'_t b_t\,dt .
\tag{5}
\]
The expected payment is one-half the expected sum, by integrating the uniform weight mark under the threshold in the predictable compensator. Let \(t_0\uparrow1\), dropping the nonpositive middle term. The residual estimate then gives the first half of (4).

In the single-offer model put the compulsory-edge safeguard on from time 0, switching to buying all crossing edges if it is ever activated. The accepted forest plus the still-unseen edges remains connected pathwise, since a forced acceptance retains the edge that would have been deleted. Therefore buy-all at the end succeeds. The probability of any activation before \(t_*\) is at most \(\epsilon_n\) by (3), so this wrapper changes expected prefix cost by at most \(n\epsilon_n\) and the residual expectation by at most \(n\epsilon_n\). From \(h\) to \(t_*\) use \(\theta_t=32/[n(1-t)]\) except when already buying every crossing edge, and buy all afterwards. When the current predictable mask satisfies (3), summing it over current blocks gives at least \((1-t)nb/8\) unseen crossing pairs. Multiplying by time hazard and threshold yields instantaneous merger rate at least \(4b/(1-t)\). At any fixed \(t\le t_*\), the chance of a current bad mask is at most \(\epsilon_n\). Thus the unconditional residual mean satisfies
\[
\mu'(t)\le -4(\mu(t)-n\epsilon_n)/(1-t),\qquad
\mu(t)\le \mu(h)((1-t)/\delta)^4+n\epsilon_n .
\tag{6}
\]
There is no conditioning on a future-good mask. The final buy-all costs at most \(\mu(t_*)=o(1)\) in expectation, since \(b_h\le n\). On (3), the payments through \(t_*\) after \(h\) are at most the sum in (5); on the exceptional event the total is at most \(n\). Use the unconditional nonnegative sum in (5) to upper bound the good-event expectation, (6) for its integral, and \(32(1+1/3)<64\). This proves the other half of (4).

A further lower bound valid for every online spanning policy is
\[
\frac{\mathbb E b_h}{n}\le \sqrt{(1-h)\,\mathbb E[\text{total paid cost}]} .
\tag{7}
\]
Indeed exactly \(b_h\) edges must be bought after \(h\). The mean measure of all paid late weights is dominated by \((1-h)\binom n2\,dw\), the mean measure of all late offers (restricted to \([0,1]\) in the single-offer case). Among measures of a fixed mass \(m\) under this density bound, filling the lowest weights first minimizes the first moment, which is then \(m^2/[2(1-h)\binom n2]\). Applying this to \(m=\mathbb E b_h\) proves (7). This argument allows arbitrary history dependence.

## 3. Upper bound with a common deterministic clock

Fix \(S>0\), \(0<h<1\), and let
\[
t=h\, I_S^{-1}\int_0^{s(t)}\sqrt{1-\rho(v)^2}\,dv \quad(0\le t\le h),
\qquad r(t)=s'(t).
\]
Through \(h\) buy a crossing edge if its weight does not exceed \(r(t)/n\). The function \(r\) is bounded for fixed \(S,h\). In the single-offer model temporarily ignore the compulsory-edge safeguard and reinstate it using (4) at the end of the comparison. The components of the purchased forest equal those of the graph of all qualifying offers. At time \(t\) this graph is \(G(n,1-e^{-s(t)/n})\) in the Poisson model, and \(G(n,s(t)/n)\) in the single-offer model for all sufficiently large \(n\): for an individual pair, qualification before \(t\) has probability \(\int_0^t r(v)\,dv/n\), and all pairs are independent.

The [Erdős–Rényi giant component theorem](https://www.renyi.hu/~p_erdos/1960-10.pdf) implies that at any fixed effort \(s\), the squared component masses sum to \(\rho(s)^2+o_{\mathsf P}(1)\). Below criticality all component masses tend uniformly to zero, and above it only the first has a positive limit. The point \(s=1\) may also be included by monotonic comparison to \(s=1+\varepsilon\); it has zero effect in the integrals. The theorem for the uniform random graph with \(m\sim sn/2\) gives the binomial-edge forms used here by conditioning on the edge count. The variables are bounded, so this is also convergence of expectations.

In the Poisson model the expected instantaneous cost rate is \(r(t)^2/(2n^2)\) times the expected number of crossing pairs. In the single-offer model, condition on the arriving pair \(e=\{u,v\}\) at time \(t\). The other pairs are jointly \(G(n,s(t)/n)\) without \(e\); the pair is eligible if \(u,v\) are in distinct components. Deleting \(e\) changes this probability by at most \(s(t)/n\) by coupling. Summing the pair integrals \(\int_0^{r(t)/n}w\,dw\) therefore gives the same limiting expected cost rate. Its integrand is uniformly bounded on \([0,h]\), so the expected prefix cost in both models tends to
\[
\frac14\int_0^h r(t)^2(1-\rho(s(t))^2)\,dt=\frac{I_S^2}{4h}.
\tag{8}
\]
At time \(h\), \(b_h/n\) is at most one minus the largest component mass, so \(\limsup_n \mathbb E b_h/n\le1-\rho(S)\). Apply (4); first let \(n\to\infty\) for the chosen \(S,h\), then let \(S\to\infty\) with \(1-h=\sqrt{1-\rho(S)}\). The extra cost tends to zero. This proves the upper bound \(\limsup A_n^M\le I^2/4\) in each model (the finiteness of \(I\) also follows in §5).

## 4. Lower bound for arbitrary predictable scalar cutoffs

Let such a policy have uniformly bounded expected cost \(B\). After completion set its cutoff to zero. In the single-offer model use \(\theta_t\le1\) without loss of generality; in the Poisson model all arguments below are stopped at bounded operational effort, and a finite-cost threshold has locally integrable accumulated effort while incomplete (the positive crossing count makes its cost compensator dominate a positive constant times \(\int r(t)^2dt\), for fixed \(n\)). Write
\[
r(t)=n\theta_t,\qquad s(t)=\int_0^t r(v)\,dv .
\]
In the single-offer model define an auxiliary forest by accepting its crossing offers under exactly the same scalar cutoff as the real policy but omitting all compulsory exceptions. The policy's cutoff is a predictable input to this auxiliary forest, computed from the actual algorithm's history, so admissible for the comparisons below. When the actual and auxiliary forests are equal and there is no compulsory edge they stay equal. In particular, they coincide through every fixed \(h<1\) except on the event of probability \(\epsilon_n\) in (3), for \(n\) sufficiently large. The auxiliary process is used so that no predictable intensity calculation conditions on having no exception.

Fix finite \(K\ge2,S>0,h<1\). Stop at \(T=h\wedge\inf\{t:s(t)\ge S\}\). Track the densities \(x_i\) of auxiliary components of size \(i<K\) (the actual forest in the Poisson model). Put \(m_i=i x_i\), \(m_0=1-\sum_{i<K}m_i\); this lumps the mass of *all* components of size at least \(K\) only for purposes of measurement. The finite component moves and ideal pair coefficients are
\[
v_{ij}=-e_i-e_j+\mathbf1_{\{i+j<K\}}e_{i+j},\quad
a_{ij}=m_i m_j\ (i<j),\quad a_{ii}=m_i^2/2;\qquad
v_{0i}=-e_i,\quad a_{0i}=m_0m_i ,
\tag{9}
\]
with \(i,j\in[1,K-1]\); again the unneeded \(e_{i+j}\) is omitted. Moves between two large components do not affect \(x\). Its compensator drift is \(\sum_\alpha a_{\alpha,n}(t)r(t)v_\alpha\), where \(a_{\alpha,n}\) is the number of pairs of that type in distinct components, divided by \(n^2\) in the Poisson model; in the single-offer model count only unseen pairs and divide by \(n^2(1-t)\). Formula (2), including the within-class count and then excluding at most \(n(K-1)/2\) pairs internal to one small component, gives
\[
\sup_{t\le h}\max_\alpha |a_{\alpha,n}(t)-a_\alpha(x(t-))|=o_{\mathsf P}(1)
\tag{10}
\]
uniformly in the policy for fixed \(K,h\). In the Poisson model the only such correction is bounded deterministically by \(K/n\).

On \([0,T]\), the coordinate martingales obtained by subtracting the drift have expected total quadratic variation \(O_K(1/n)\). Indeed each jump is \(O(1/n)\), and there are at most \(n-1\) purchased joins of the auxiliary forest or the Poisson forest, so the assertion follows from the expected sum of squared jumps. The compensated integrals are justified on the stopped interval: for the finite \(h<1\) each coefficient is bounded and \(\int_0^T r\le S\). The \(L^2\) maximal inequality now gives a uniform \(o_{\mathsf P}(1)\) approximation of \(x(t)\) by the deterministic solution \(z(s(t))\) of \(z'=\sum_\alpha a_\alpha(z)v_\alpha\), \(z(0)=e_1\), through \(T\). This follows by Gronwall in the measure \(r(t)\,dt\), whose total through \(T\) is at most \(S\): the integrated coefficient error in (10) is at most \(S\) times the supremum there, and the finite polynomial drift is Lipschitz on the compact invariant mass simplex. This proof does not require the cutoff or operational effort to be independent of the forest.

Explicitly,
\[
z_i(s)=\frac{i^{i-2}}{i!}s^{i-1}e^{-is}\qquad(1\le i<K),
\tag{11}
\]
where \(z_1=e^{-s}\). The ODE for each coordinate is \(z_i'=\frac12\sum_{a+b=i}az_a bz_b-i z_i\). Substitution of (11) uses
\(\sum_{a=1}^{i-1}\binom ia a^{a-1}(i-a)^{i-a-1}=2(i-1)i^{i-2}\), counting the two orientations of each edge of a labeled tree by cutting it into two rooted trees. The mass limit satisfies
\[
\lim_{K\to\infty}\sum_{i<K}i z_i(s)=1-\rho(s).
\tag{12}
\]
For example, \((i z_i(s))_i\) is the total finite progeny law in a Galton–Watson process of offspring \(\mathrm{Poisson}(s)\). Its generating function \(Q(u)=u \exp(s(Q(u)-1))\) gives these coefficients by Lagrange inversion and its total mass is the least root in \([0,1]\) of \(q=e^{s(q-1)}\).

The full actual crossing coefficient \(a_n^{\rm all}(t)\) is the number of crossing pairs divided by \(n^2\) (Poisson), or the number of unseen crossing pairs divided by \(n^2(1-t)\) (single offer). The expected total cost is at least
\[
\frac12\,\mathbb E\int_0^T a_n^{\rm all}(t) r(t)^2\,dt.
\tag{13}
\]
This is the predictable compensator for scalar purchases, ignoring any extra compulsory purchases. At every time on which the actual forest agrees with the one being tracked, \(a_n^{\rm all}\ge\sum_\alpha a_{\alpha,n}\), ignoring large-large pairs. By (10), (11) and the path estimate, with error \(o_{\mathsf P}(1)\) uniform through \(T\), we have
\[
a_n^{\rm all}(t)\ \ge\ c_K(s(t))-o_{\mathsf P}(1),\qquad
c_K(s)=\frac12\left[1-\left(1-\sum_{i<K}i z_i(s)\right)^2\right].
\tag{14}
\]
The actual and auxiliary forests agree on the high-probability event in (3); this is used only in this pathwise comparison and **not** to condition the expectation or compensators.

The probability that \(s(h)<S\) is at most \(2e^S\sqrt{(1-h)B}+o(1)\): on that event \(T=h\), and by the path estimate and \(z_1(s(h))\ge e^{-S}\), outside another event of probability \(o(1)\) the actual singleton density is at least \(3e^{-S}/4\). For large \(n\) this gives \(b_h/n\ge e^{-S}/2\); apply (7). In particular, for each fixed \(S\) the exceptional probability can be made arbitrarily small by taking \(h\uparrow1\) after \(n\to\infty\).

Finally by Cauchy–Schwarz on the physical interval of length at most one,
\[
\int_0^T a_n^{\rm all}(t) r(t)^2\,dt
\ \ge\
\left(\int_0^T\sqrt{a_n^{\rm all}(t)}\,r(t)\,dt\right)^2 .
\]
On \(s(h)\ge S\), formula (14) and the change \(ds=r(t)\,dt\) make the right side at least \((\int_0^S\sqrt{c_K(s)}\,ds-o_{\mathsf P}(1))_+^2\), apart from the disappearing exception probabilities. For example an error \(\varepsilon\) in (14) incurs integral error at most \(S\sqrt{\varepsilon}\). Use the lower estimate on these events in (13), let \(n\to\infty\) and then \(h\uparrow1\) at fixed \(K,S\). Next send \(K\to\infty\) by (12) and bounded monotone convergence on \([0,S]\), and finally \(S\to\infty\). This yields \(\liminf \mathbb E[\text{total paid cost}]\ge I^2/4\). The bound \(B\) is available for near-minimizing policies by §3, so this proves the matching liminf for both scalar classes.

## 5. Closed form and certification of the decimal

For \(s>1\), put \(u=\rho(s)\); then \(s=-\log(1-u)/u\). Integration by parts on \(0<u<1\), using \(\sqrt{1-u^2}\,s(u)\to0\) as \(u\uparrow1\) and \(s(0)=1\), gives
\[
I=1+\int_1^\infty\sqrt{1-\rho(s)^2}\,ds
=\int_0^1\frac{-\log(1-u)}{\sqrt{1-u^2}}\,du
=-\int_0^{\pi/2}\log(1-\sin\vartheta)\,d\vartheta .
\]
Substitute \(1-\sin\vartheta=2\sin^2((\pi/2-\vartheta)/2)\). The Fourier expansion of \(\log(2\sin x)\) yields
\[
\int_0^{\pi/4}\log\sin x\,dx
=-\frac{\pi}{4}\log2-\frac12\sum_{m\ge1}\frac{\sin(m\pi/2)}{m^2}
=-\frac{\pi}{4}\log2-\frac{\mathsf G}{2}.
\]
For justification, use \(\log|1-a e^{2\mathrm i x}|\) with \(a<1\) first, then dominated convergence as \(a\uparrow1\); for \(a\ge1/2\) the integrand is bounded by a constant plus \(|\log x|\) in absolute value on this interval. The integrated series is absolutely summable. Therefore \(I=(\pi/2)\log2+2\mathsf G\), proving (1). The decimal can be certified from 20,000 alternating terms of the series for \(\mathsf G\), 30 terms of \(\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)\), and 30 terms of each arctangent in Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\), for example \(2.13265751<I^2/4<2.13265752\) by the usual alternating and geometric remainders.
