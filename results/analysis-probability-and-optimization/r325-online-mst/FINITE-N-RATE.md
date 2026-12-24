# A polynomial finite-size bound for the optimal online spanning-tree cost

Research manuscript, December 2026. The unrestricted existence and the deterministic finite-component approximation at infinite population size are prior work.

## 1. Statement and scope

Consider the complete graph online spanning-tree problem of [Aldous–Angel–Berestycki (2008)](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf), including a free deterministic starting forest. In the uniform single-offer model, pair identities are shown once in independent uniform random order, with independent uniform \([0,1]\) weights; in the exponential single-offer model the weights are instead independent mean-one exponentials. In the Poisson model each unordered pair independently has offers \((t,w)\) of intensity \(dt\,dw\) on \([0,1]\times [0,\infty)\). Decisions are irrevocable, a purchase must join two current components, and a tree must be completed by time 1. Let \(C_n^M\) denote the optimal expected total paid cost for model \(M\).

For the starting forest let \(y_i^{(n)}\) be the fraction of vertices in components of size \(i\). There is a common limiting value function \(C(y)\) on \(\mathcal D=\{y_i\ge0,\ \sum_i y_i\le1\}\) with coordinatewise topology; it is characterized in §3. In particular \(C(e_1)\) is the original singleton-start limiting cost. **There is an absolute \(A\) such that for all \(n\ge2\), all three models and all deterministic starting forests,**
\[
\left|C_n^M-C(y^{(n)})\right|\le A n^{-1/9}.
\tag{1}
\]
The exponent here is sufficient, not claimed optimal. The result gives a polynomial population-size error, not a convergence guarantee for a specific finite-\(n\) strategy under a different model.

**Priority.** [Zhangsong Li's public December 4, 2026 draft](https://github.com/Zhangsong-Li/Zhangsong-Li.github.io/blob/fefa8430d67a8055913d7504d5db103507135d07/Vibe%20Mathing/Online_MST.tex) already proves the common singleton-start limit in all three models by finite-component penalization, and gives an explicit error as a function of the deterministic cutoff **after** taking \(n\to\infty\). [Matthias Irlbeck](https://github.com/MatthiasIrlbeck/online-mst-lean/blob/d190e321ef333ecfffd75db40caf1d1ba4c246c9/paper/Convergence_of_the_Random_Order_Online_MST_Model.tex) also proves convergence in the unrestricted uniform single-offer model. Neither work states the population-size bound (1). This manuscript's contribution is a joint quantitative bound as \(n,R,K\) vary, yielding the polynomial error (1), even uniformly over initial forests. The distinct convergence question in AAB §2.3 for general initial profiles follows along the way. We do not claim novelty for qualitative singleton-start convergence or for finite-component fluid limits with fixed parameters. Exact searches for finite-population rate variants, including Li's text and related repositories, did not locate (1). The scalar-threshold constant in the [scalar-threshold note](../r583-online-mst-scalar-thresholds/PROOF.md) is not needed for this manuscript except that both use the elementary completion calculation repeated here.

## 2. Penalized virtual processes and deterministic controls

Fix \(R>0\), an integer \(K\ge2\), and a horizon \(H\le1\). Minimize expected cost through \(H\) plus \((R/n)b_H\), with \(b\) the number of components minus one. Denote this value \(P_n^M(R,H)\). Accepting weights \(>R/n\) is unnecessary: simulate the original policy but omit each such purchase in the actual forest. Because it is a subset of the simulated forest, the omission replaces exactly one weight by \(R/n\) in the final penalty. Observation of heavy offers is still allowed. In a Poisson mark space use its usual history on bounded mark windows, with all observed information through the current time and independent private coins.

Next use a virtual reservoir. At time zero put all blocks of size at least \(K\) in one reservoir block. Whenever a new component reaches size \(K\), identify it for free with the reservoir or create that block if it did not exist. Pay normally for edges crossing distinct virtual components, still with cap \(R/n\) imposed by definition. Use terminal penalty \(R\sum_{i<K}x_i(H)\), where \(n x_i\) is the number of finite blocks of size \(i\). Call the value \(W_n^{M,K}(R,H)\). Then
\[
W_n^{M,K}-R/n\ \le\ P_n^{M}\ \le\ W_n^{M,K}+R/K .
\tag{2}
\]
To see this, if the terminal penalty is defined using virtual \(b_H\), virtual coarsening can only decrease the penalized value by simulating real capped purchases and skipping those already internal. Conversely, execute the virtual purchases in the real forest while skipping all free gluing; every purchased edge is valid. There are at most \(n/K\) initial and subsequent free identifications, as each absorbed block comprises at least \(K\) distinct vertices not previously in the reservoir. Virtual \(b/n\) differs from \(\sum x_i\) by either 0 or \(-1/n\). In particular we do not assert that \(R/n\) is an optimal cap for the virtual objective if the cap is removed; two small blocks can disappear in one step there.

The deterministic initial profile is \(x_i(0)=y_i/i\) for \(i<K\) and \(m_0=1-\sum_{i<K}i x_i\). For \(1\le i\le j<K\) and \((0,i)\) use jumps and pair intensities
\[
v_{ij}=-e_i-e_j+\mathbf1_{\{i+j<K\}}e_{i+j},\
a_{ij}=m_i m_j\ (i<j),\ a_{ii}=m_i^2/2,\
v_{0i}=-e_i,\ a_{0i}=m_0m_i,\qquad m_i=i x_i .
\tag{3}
\]
The unused out-of-range \(e_{i+j}\) is omitted. Write
\[
f(x,r)=\sum_\alpha a_\alpha(x)r_\alpha v_\alpha,\qquad
\ell(x,r)=\tfrac12\sum_\alpha a_\alpha(x)r_\alpha^2,\quad r_\alpha\in[0,R].
\]
Consider \(x'=f(x,r)\) with bounded measurable deterministic controls and define \(V_{K,R}(H;y)\) to be the infimum of \(\int_0^H\ell\,dt+R\sum x_i(H)\). The state simplex \(\sum i x_i\le1\), \(x_i\ge0\), is invariant: every negative coordinate term contains that coordinate, and loss of finite mass is exactly gain in coordinate \(m_0\); one can append \(m_0\) and use positivity of the standard mass-action integral dynamics. Existence and uniqueness on this compact simplex follow from uniform Lipschitz continuity. In unweighted \(\ell^1\) of \(x\), the Lipschitz constants of \(f,\ell\) in the state are \(O(RK)\) and \(O(R^2K)\), with absolute implied constants: \(\sum_{i\ge0}|m_i-m_i'|\le2K\|x-x'\|_1\) and \(\sum_\alpha |a_\alpha(x)-a_\alpha(x')|\le 2\sum_i|m_i-m_i'|\) by expanding differences of products and each total mass equal to one. The jumps satisfy \(\|v_\alpha\|_1\le3\).

The **value** itself has no \(K\) loss in this norm:
\[
|V(t,x)-V(t,x')|\le R\|x-x'\|_1\quad(0\le t\le H),
\tag{4}
\]
where \(V(t,x)\) is the same deterministic future value for remaining interval \([t,H]\), starting at \(x\). Here is the relevant comparison. First use a capped virtual finite-\(n\) Poisson problem, permitting any designated initial reservoir, of any size, or none, and retaining the small-block terminal penalty. Poisson symmetry makes its value depend only on the integer profile. Relabel two initial partitions so all possible blocks of each small size on their common lists agree. The leftover set \(D\) consists in each model of its initial reservoir and its unmatched finite blocks. Pool all of \(D\) into the reservoir in a reference model. Comparing either original with this common reference:
- In the reference, simulate any fine policy and buy only its purchases still crossing reference blocks. At all times reference finite blocks are exactly shared fine blocks, and all other fine blocks partition the reference reservoir. The assertion persists after a purchase within the reference reservoir, a crossing purchase, or a free identification (a shared newly large block is absorbed in both). Payments and the small-block penalty do not increase.
- Conversely, in the fine forest execute every actual purchase of a simulated reference policy. A purchase within the common finite sector creates the same finite or absorbed block in both. A purchase from the reference reservoir to a common finite block uses an endpoint in a fine reservoir block or an unmatched fine finite block. In the latter case the resulting finite block, if still small, **replaces** that unmatched block, rather than creating an additional unmatched block. Thus the number of fine finite blocks not shared with the reference never rises above the initial count, and the terminal cost difference is at most \(R/n\) times that count. There is no charge for differing reservoir indicators, because this penalty counts only small blocks.

Both values lie between the common reference value and that value plus their respective residual penalties, so the difference is at most \(R\|x-x'\|_1\). For fixed \(R,K\), pass to the deterministic value using the elementary fixed-parameter fluid approximation: the finite Poisson jump intensities are \(n a_\alpha(x)\,du\,dt\) at scaled mark \(u=nw\in[0,R]\) up to uniform \(O_K(1/n)\) errors in \(a\); jumps are \(v_\alpha/n\); a policy's acceptance fraction \(g_\alpha(u)\) has integral \(r_\alpha\) and its first moment is at least \(r_\alpha^2/2\), attained at the threshold \(u\le r_\alpha\). The compensated martingale tends to zero uniformly in the bounded horizon by its \(O_{K,R}(1/n)\) expected quadratic variation. Gronwall for fixed \(K,R\) compares the state to the ODE with the realized controls, permitting arbitrary feedback for the lower bound and deterministic thresholds for the upper. Every \(x\) of the limiting simplex can be approximated by integer profiles and a designated reservoir (including a reservoir of size below \(K\)), so the finite comparison passes to all \(x,x'\) and proves (4). No rate is borrowed from this qualitative argument.

## 3. Basic identification of the value function

For reference we specify \(C(y)\) self-containedly. The fixed-parameter Poisson fluid result in §2 and (2), first taking \(n\to\infty\) along any sequence of initial profiles tending coordinatewise to \(y\), then \(K\to\infty\), show
\[
P(R,H;y)=\lim_n P_n^{\rm P}(R,H),\qquad
0\le P(R,H;y)-V_{K,R}(H;y)\le R/K .
\tag{5}
\]
The left minus sign here is exact in the limit; the \(R/n\) term in (2) vanishes. To show existence, compare any two limsup/liminf along profile sequences: both lie within \(R/K\) of the same \(V_{K,R}(H;y)\) for every fixed \(K\), since its initial finite coordinates converge. Every \(y\) is attainable by taking \(\lfloor ny_i/i\rfloor\) components for \(i\) up to a cutoff growing to infinity and one block of leftover vertices. Poisson scaling \(t'=t/H,\ w'=Hw\) gives \(P(R,H;y)=H^{-1}P(HR,1;y)\). For any horizon, \(P\) is nondecreasing in the penalty parameter and nonincreasing in the horizon.

The following elementary Poisson completion is sufficient. If \(t=H=1-\delta\), buy every crossing offer below \(4/[n(1-t)]\) from \(H\) onward. A current forest with \(b+1\) blocks has at least \(nb/2\) crossing pairs, since the sum of squared block sizes is maximized at \(n-b,1,\dots,1\). Expected residual is thus at most \(b_H((1-t)/\delta)^2\) conditional at \(H\). It tends to zero, so the nonincreasing integer residual vanishes almost surely. Integration by parts as in (11) below gives expected cost at most \(4 b_H/(n\delta)\), using conditional mean weight one-half the threshold. In particular \(P(R,1;y)\le4\). The same completion with penalty \(R'=4/(1-H)\) gives the sandwich between \(P(R,1;y)\) and \((1+4/R)P(R,1;y)\) for limiting Poisson spanning-tree cost, using \(H=R/(R+4)\). Thus
\[
C(y):=\sup_{R>0}P(R,1;y),\qquad
0\le C(y)-P(R,1;y)\le16/R,
\tag{6}
\]
and the Poisson full costs converge along every coordinatewise-convergent sequence of profiles to \(C(y)\). Together (4)–(6) also prove continuity for the coordinatewise topology by uniform approximation through finitely many coordinates. These convergences are stated for perspective, not as new singleton-start results.

## 4. Quantitative Bellman consistency

We give the error in (2) before taking \(n\to\infty\), with growing \(K,R\). For a single-offer model introduce independent simulated uniform timestamps for each pair. Their order statistics are independent of the revealed order and the weights, so this is the same online model for the spanning-tree objective. Given observed history, the time hazard of each unseen pair at \(t<1\) is \(1/p\) with \(p=1-t\), and its weight is fresh. For scaled weight \(u=nw\), the density factor relative to \(du/n\) is \(1\) for uniform when \(R\le n\), \(e^{-u/n}\) for exponential, and \(1\) in Poisson. Let \(a_{\alpha,n}\) count pairs of type \(\alpha\) currently in distinct virtual components, divided by \(n^2\) in Poisson and counting only unseen pairs divided by \(p n^2\) in either single-offer model. Denote the total absolute coefficient error by \(D_n(t)=\sum_\alpha |a_{\alpha,n}(t)-a_\alpha(x_n(t-))|\).

For either single-offer model, with an unconditional expectation uniform over policies and initial states at each deterministic \(t\),
\[
\mathbb E D_n(t)\le
A\left(\frac{\sqrt L}{n\sqrt p}+\frac{L}{n^2p}+\frac{K}{np}\right),
\quad L=n\log K+K^2 .
\tag{7}
\]
To verify this, temporarily count every pair inside the same finite size class, including within the same finite block. For any fixed assignment of its \(K\) vertex classes (including the reservoir), the sum of absolute centered errors over pair types equals the maximum over signs assigned to the categories of the corresponding signed centered sum over all pairs. The weights of this sum are \(0,+1,-1\) (ignore reservoir-reservoir); the independent Bernoulli indicators have parameter \(p\), so total variance is at most \(n^2 p\). There are at most \(K^n 2^{K(K+1)/2}\) assignments and sign vectors. Bernstein's inequality and a union bound give expected maximum \(O(n\sqrt{p L}+L)\). For clarity, the tail at \(C(n\sqrt{p(L+u)}+L+u)\) is bounded by \(2e^{-u}\) for \(u\ge0\), so integration yields this expectation. The deterministic same-finite-block deletion changes the centered counts in absolute aggregate by at most \(Kn/2\). The complete-graph coefficients also have aggregate difference \(O(K/n)\) from the \(a_\alpha(x)\) of (3); only the equal-size categories need it. Divide by \(p n^2\) to obtain (7). The maximum includes all possible adaptive class assignments; knowledge of prejudiced unseen masks is not excluded. In Poisson the aggregate coefficient error is deterministically \(O(K/n)\).

For each predictable past, let \(g_{\alpha,n}(t,u)\in[0,1]\) be the policy's acceptance fraction averaged over the pairs of its eligible type, with \(r_\alpha(t)=\int_0^R g_{\alpha,n}(t,u)\,du\). In models with mark density factor one, the state drift has coefficients \(r_\alpha a_{\alpha,n}\), and the expected running payment is \(\sum_\alpha a_{\alpha,n}\int_0^R u g_{\alpha,n}\,du\). The latter is bounded below by \(\sum_\alpha a_{\alpha,n} r_\alpha^2/2\); equality holds for the threshold \(u\le r_\alpha\). In exponential weights, replacing \(e^{-u/n}\) by one in these expressions incurs pointwise errors bounded in drift norm by \(3 R (R/n)\sum_\alpha a_{\alpha,n}\), and for cost by \(R^2(R/n)\sum_\alpha a_{\alpha,n}\). Thus set \(\widetilde D_n=D_n+(R/n)\sum_\alpha a_{\alpha,n}\) for exponential weights and \(\widetilde D_n=D_n\) for uniform and Poisson. For single offers \(\mathbb E\sum_\alpha a_{\alpha,n}\le1/2\) at each \(t\), by bounding the sum by the total unseen edge count divided by \(n^2 p\). The Poisson bound is deterministic. Write \(E_D=\int_0^H\mathbb E\widetilde D_n(t)\,dt\). For \(\delta=1-H>0\), (7) yields
\[
E_D\le A\left[\frac{\sqrt L}{n}+
          \left(\frac{L}{n^2}+\frac{K}{n}\right)\log(1/\delta)+\frac{R}{n}\right]
\tag{8}
\]
in single-offer models. In Poisson \(E_D=O(K/n)\) also at \(H=1\).

Use a deterministic time grid with \(J=\lceil A_0 R K\rceil+1\) equal intervals \(I_j=[t_j,t_{j+1}]\), with \(A_0\) a sufficiently large absolute constant. Thus \(RK|I_j|\) is bounded. On each interval, given the realized controls, solve the deterministic path \(z_j\) from the *actual* starting state \(x_n(t_j)\), with those controls only in this interval. Let \(M(t)\) be the vector of compensated coordinate jumps of the virtual stochastic process. The integral equations and local Gronwall imply
\[
\sup_{t\in I_j}\|x_n(t)-z_j(t)\|_1
\le A \left(\sup_{t\in I_j}\|M(t)-M(t_j)\|_1+R\int_{I_j}\widetilde D_n(t)\,dt\right).
\tag{9}
\]
The absolute constant uses \(\operatorname{Lip} f=O(RK)\) and the interval length. The difference in cost from the state mismatch is bounded by \(O(R^2K|I_j|)\) times the left side of (9); the deterministic future value at \(t_{j+1}\) differs by at most \(R\) times the same error by (4). In addition, the coefficient and mark discrepancy costs \(O(R^2\int_{I_j}\widetilde D_n)\).

For the lower bound apply the deterministic dynamic programming inequality on the realized controls in each block: its deterministic block cost plus \(V(t_{j+1},z_j(t_{j+1}))\) is at least \(V(t_j,x_n(t_j))\). This is a pointwise deterministic inequality for each realized function of time, so randomized adaptive controls are allowed on the stochastic side. Replace the block costs by the expected payment compensators and the terminal values by those at \(x_n(t_{j+1})\), with the errors just estimated; they telescope from initial to terminal value. Conversely, for each possible block starting profile (there are finitely many for fixed \(n\)), choose a deterministic block control with cost plus deterministic future value within \(n^{-2}/J\) of its infimum, and apply these choices as mark thresholds \(u\le r_\alpha(t)\) when the block is reached. The upper comparison is the same with equality for a flat mark density, and the preceding exponential mark error if applicable. No measurable selection over an uncountable stochastic state is required. Terminal \(V\) is exactly \(R\sum x_i\).

Importantly the sum of martingale square jumps over *all blocks* and coordinates has expectation \(O(1/n)\) with an absolute constant: a jump \(v_\alpha/n\) has sum of coordinate squares at most \(5/n^2\), and the total number of purchased mergers throughout the horizon never exceeds \(n-1\). For any deterministic block, Doob's inequality and Cauchy–Schwarz over its coordinates bound the expected \(\ell^1\) martingale maximum by \(2\sqrt K\) times the square root of that block's expected sum of squared jumps. Cauchy–Schwarz over blocks bounds the sum by \(O(\sqrt{KJ/n})\), not \(J\) times a whole-horizon error. Combining with (9) and (2) gives the two-sided comparison
\[
|P_n^M(R,H)-V_{K,R}(H;y^{(n)})|
\le A\left(R/K+R/n+R^2 E_D+R\sqrt{K(1+RK)/n}\right).
\tag{10}
\]
The constants are absolute, for \(R\le n\) and \(H<1\) in single-offer models; Poisson allows \(H=1\). Square integrability follows on the bounded cap and horizon from compensators and the finite expected squared jumps. This repeated-local-comparison step avoids a factor exponential in \(RK\).

## 5. Uniform completion for a shrinking fractional reserve

The Poisson completion in §3 is exact as stated even for a reserve \(\delta\) depending on \(n\). The single-offer completion uses the same online feasibility safeguard: keep the union of purchased and unseen edges connected by accepting any offer whose rejection would break this invariant, and switch permanently thereafter to accepting every crossing edge. This modification can be made during any prefix. For \(t\le t_*=1-n^{-1/2}\), uniformly all cuts in the unseen graph have at least \(p|S|(n-|S|)/4\) unseen pairs, except on an arrival-only event of probability \(\epsilon_n=O(e^{-c\sqrt n})\). This follows by Chernoff on dyadic \(p\) down to \((2\sqrt n)^{-1}\), a union bound over cuts with \(s\) vertices on their smaller side (at most \(2n^s\) and mean at least \(pns/2\)), and monotone interpolation. On that event the unseen graph after each offer is connected, so the feasibility safeguard has not changed the prefix. The exceptional cost of modifications through \(t_*\) is at most \(\epsilon_n n\) for uniform, and \(\epsilon_n\binom n2\) for exponential since the event depends only on arrival times and every policy cost is at most the sum of all edge weights. The expected prefix residual changes by at most \(n\epsilon_n\).

From \(H=1-\delta\le t_*\) until \(t_*\) use threshold \(\theta_t=64/[n(1-t)]\) unless in the buy-all mode; buy all crossing pairs afterwards. In either single-offer model \(\mathbb P(w\le\theta)\ge\theta/2\) for \(0\le\theta\le1\), and this threshold is at most 1 before \(t_*\) for sufficiently large \(n\). On a currently good predictable mask, the number of unseen crossing pairs for the actual adaptive forest is at least \(pnb/8\) by summing its block cuts. The accepted merger rate is at least \(4b/p\). Using the unconditional bad-mask probability bound gives
\(\mathbb E b_t\le\mathbb E b_H ((1-t)/\delta)^4+n\epsilon_n\); this is the integrated differential inequality \(\mu'\le-4(\mu-n\epsilon_n)/(1-t)\), not a conditioning on the future mask. On the good full-path event the threshold bounds each payment, while on the bad event all payments before \(t_*\) can be bounded as just described. In either case apply the nonnegative sum identity
\[
\sum_{\tau\in(H,t_*]}\theta_\tau
=\theta_H b_H-\theta_{t_*}b_{t_*}+\int_H^{t_*}\theta'_t b_t\,dt
\tag{11}
\]
to all mergers and drop the negative term in expectation. The final buy-all stage has expected cost \(\mathbb E b_{t_*}\) in the exponential model and at most \(\mathbb E b_{t_*}\) in the uniform model: conditional on history and later pair order it does not inspect future weights to decide, and those weights are still independent with mean at most one. Consequently the completion, including possible modification of the prefix, adds at most
\[
\frac{128}{n\delta}\mathbb E b_H
    +A\left[n^{-1}\delta^{-4}+n^2 e^{-c\sqrt n}\right]
\tag{12}
\]
to the expected prefix cost, with \(b_H\) for the original prefix. In (11) the coefficient of \(\mathbb E b_H/(n\delta)\) is at most \(64+64/3<128\); the difference of residual expectation between old and modified prefix contributes at most \(O(\epsilon_n/\delta)\), already covered for \(\delta\ge n^{-1/2}\). This construction is feasible on every realization, including the arrival-only exception.

## 6. Choosing the scales

Set \(R=n^{1/9}\), \(K=\lceil R^2\rceil\); constants for finitely many small \(n\) are harmless: the Poisson completion in §3 costs at most 4, and buying all crossing offers in either single-offer model costs at most \(n-1\) in expectation. In (10) for horizons with \(1-H\) an inverse power of \(R\) or comparable to \(R^{-1}\), (8) gives \(R^2 E_D=O(n^{-1/9})\): the largest terms are \(O(n^{-5/18}\sqrt{\log n})\) from \(\sqrt L/n\) and \(O(n^{-5/9}\log n)\) from \(K/n\). Also
\[
R/K+R/n+R\sqrt{K(1+RK)/n}=O(n^{-1/9}).
\]
The same estimates hold if the penalty and cap \(R\) are replaced by \(R+128\) (or \(R+4\)) while keeping \(K=\lceil R^2\rceil\).

For the lower bound use \(H_-=1-R^{-3}\). By restriction of a capped time-one penalty policy to \(H_-\), the terminal penalty can increase by at most \(R/n\) per low late offer, whose expected count is at most \((1-H_-)\binom n2 R/n\) in every model. Thus \(P_n^M(R,1)\ge P_n^M(R,H_-)-O(R^{-1})\); also \(C_n^M\ge P_n^M(R,1)\). Estimate the truncated value by (10), then use \(V_{K,R}(H_-;y^{(n)})\ge P(R,H_-;y^{(n)})-R/K\) by (5), horizon monotonicity, and (6). We obtain
\[
C_n^M\ge C(y^{(n)})-O(n^{-1/9}).
\]

For the upper bound let \(B_M=128\) for single offers and \(B_M=4\) for Poisson. Put \(R'=R+B_M\) and \(H_+=R/(R+B_M)\). The penalty \(R'/n=B_M/[n(1-H_+)]\) pays for online completion from a near-optimal penalty prefix. In (12) the extra error is \(O(n^{-1}R^4+n^2e^{-c\sqrt n})=O(n^{-1/9})\), and \(1-H_+\ge n^{-1/2}\) for large \(n\). By (10) and (5),
\[
C_n^M\le P_n^M(R',H_+)+O(n^{-1/9})
\le P(R',H_+;y^{(n)})+O(n^{-1/9})
=(1+B_M/R)P(R,1;y^{(n)})+O(n^{-1/9}).
\]
The Poisson scaling identity for the common deterministic reference, and \(P(R,1;y^{(n)})\le C(y^{(n)})\le4\), complete the upper bound. All comparisons use the *current exact finite initial profile* in the deterministic value, so no uniform rate of convergence of external initial profiles is assumed. This proves (1).
