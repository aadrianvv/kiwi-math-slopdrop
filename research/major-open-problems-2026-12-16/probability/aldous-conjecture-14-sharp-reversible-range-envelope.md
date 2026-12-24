# Aldous Conjecture 14: a sharp coupon-collector range envelope for every symmetric chain

Research proof, 19 December 2026. Finite symmetric **discrete-time** Markov chains, with holding allowed and arbitrary initial states. Reducibility is allowed.

**Theorem.** Let \(R_i=|\{X_0,\ldots,X_{i-1}\}|\) for an arbitrary symmetric transition matrix on \(n\) states. For every fixed \(T<\infty\) and \(\varepsilon>0\) there are \(c,C>0\) depending only on \(T,\varepsilon\) such that, uniformly over the transition matrix and initial law,
\[
 {\mathbb P}\left(\exists 1\le i\le Tn:\ 
 R_i>n(1-e^{-i/n}+\varepsilon)\right)\le C e^{-cn}.
 \tag{1}
\]
Consequently,
\[
 {\mathbb P}\left(\exists i\ge1:\ R_i>(1+\varepsilon)n(1-e^{-i/n})\right)
 \le C_\varepsilon e^{-c_\varepsilon n}.
 \tag{2}
\]
The curve is asymptotically attained by uniform independent draws, and also by ordinary complete-graph walk. Thus (2) answers the literal **Conjecture 14** of [Aldous, The Random Walk Construction of Uniform Spanning Trees and Uniform Labelled Trees, SIAM J. Discrete Math. 3 (1990), 450–465, manuscript PDF p. 16](https://www.cs.cmu.edu/~15859n/RelatedWork/AldousRandomTrees.pdf#page=16) (quoted there with \(r\) states and \(C_i\) distinct states in the first \(i-1\) steps). No mixing, transitivity, or stationarity assumption is imposed.

## 1. Sharp coupon bound when almost all targets are diffuse

We first prove a separate statement that does not require reversibility. Fix \(T_0>0\) and \(0<\xi<1\). There is \(\delta>0\) such that the following holds for every \(N\)-state chain \(Y\) with transition matrix \(P\), every target set \(W\) satisfying \(P(x,y)\le\delta\) whenever \(y\in W,\ x\ne y\), every initial law and every integer \(s\le T_0N\):
\[
 \mathbb P\!\left(U_W(s)<|W|e^{-s/|W|}-\xi N\right)
 \le C e^{-cN},
 \qquad
 U_W(s)=\big|W\setminus\{Y_0,\ldots,Y_s\}\big|.
 \tag{3}
\]
The right-hand side inside the event is interpreted as \(-\xi N\) if \(W=\varnothing\). Constants in (3) depend only on \(T_0,\xi\).

Write \(p'(x,y)=P(x,y)\mathbf1_{x\ne y}\) for \(y\in W\), \(H_y(j)=\sum_{b=0}^{j-1}p'(Y_b,y)\), and let \(T_y=\inf\{b\ge0:Y_b=y\}\). For a real stop threshold \(K>0\), set \(\sigma_y=\inf\{j:H_y(j)>K\}\). The stopped reciprocal-survival variables
\[
 M_y(j)=
 \frac{\mathbf1_{\{T_y>j\wedge\sigma_y\}}}
 {\prod_{b<j\wedge\sigma_y}(1-p'(Y_b,y))}
 \tag{4}
\]
are martingales. Before stopping or hitting \(y\), \(Y_b\ne y\), and the factor \(1-p'(Y_b,y)\) is exactly the conditional probability of preserving the numerator at the next step. The martingale starts at 1 except for \(Y_0=y\), where it starts at 0. For \(\delta\le1/2\), (4) is at most \(C_K=e^{2(K+1)}\), since the overshoot in \(H_y\) is at most \(\delta\). For any deterministic weights \(0\le w_y\le1\), the martingale \(\sum w_y M_y(j)\) has increments bounded by \(3C_K\) in absolute value: one target at most can be newly hit and drop by at most \(C_K\); all active weights that increase do so by at most \(C_K p'(Y_{j-1},y)/(1-\delta)\) in total over targets, and the sum of these transition probabilities is at most 1. Azuma consequently yields, for any fixed \(\zeta>0\),
\[
 \mathbb P\!\left(\sum_{y\in W}w_y M_y(s)
 <\sum_{y\in W}w_y-1-\zeta N\right)
 \le \exp\big(-c_0(T_0,K,\zeta)N\big).
 \tag{5}
\]
This is the classical avoidance martingale, in the stopped form also used by Dubroff–Kahn. The next step is to use it for the **sharp fraction**, even though the cumulative hazard profile is chosen by the path.

**A small deterministic catalogue of profiles.** Fix \(\beta\in(0,1)\), let \(k=\lceil\beta N\rceil\), and let the catalogue consist of the vectors
\[
 q_y=\frac{s}{k}\sum_{a=1}^k p'(x_a,y),\qquad y\in W,
 \tag{6}
\]
for all \(k\)-element multisets of states. Its size is at most \(\binom{N+k-1}{k}\), whose normalized log has limsup at most \(\beta\log(e(1+\beta)/\beta)\). For every realized nonempty path prefix of \(s\) departure steps, sample \(k\) times independently and uniformly from its \(s\) indices to choose the multiset. The resulting \(q_y\) is unbiased for \(H_y(s)\), with variance at most \(s\delta H_y(s)/k\), since the entries are in \([0,\delta]\). Cauchy–Schwarz and \(\sum_y H_y(s)\le s\) show that the conditional expected \(\ell_1\) error is at most \(s\sqrt{N\delta/k}\le T_0N\sqrt{\delta/\beta}\). Thus on **every** path some catalogue vector satisfies
\[
 \|q-H(s)\|_1\le e_0 N,\qquad e_0:=T_0\sqrt{\delta/\beta}.
 \tag{7}
\]
For \(s=0\) use the zero profile. The catalogue depends on \(P,W,N,s\) but not on the path.

Take \(K=K_0+1\) and use (5) with \(w_y=e^{-q_y}\mathbf1_{\{q_y\le K_0\}}\) for each catalogue vector. After choosing \(K_0,\zeta\), choose \(\beta\) so small that the catalogue exponent is below \(c_0/2\). Except on an event bounded by \(C e^{-cN}\), (5)'s lower bound then holds for all catalogue weights. On that event choose a profile satisfying (7). Fix \(a\in(0,1)\). At most \(e_0N/a\) coordinates have \(|H_y-q_y|>a\), contributing at most \(C_K e_0N/a\) to the weighted martingale. At all remaining coordinates with \(w_y>0\), \(H_y(s)\le K\) so stopping has not occurred; also \(-\log(1-p)\le p+(\delta/(1-\delta))p\) for \(0\le p\le\delta\). Therefore their contribution is bounded above by
\(e^{a+\delta K/(1-\delta)}\mathbf1_{\{T_y>s\}}\). On the other hand
\[
 \sum_{y\in W}w_y\ge \sum_{y\in W}e^{-H_y(s)}-(e_0+e^{-K_0})N
 \ge |W|e^{-s/|W|}-(e_0+e^{-K_0})N.
 \tag{8}
\]
The first inequality uses the Lipschitz bound for \(e^{-u}\) on \(u\ge0\), and \(e^{-q}\le e^{-K_0}\) on omitted coordinates. The second uses Jensen and the total hazard budget. Combining (5), (7) and (8) bounds \(U_W(s)\) from below by
\[
 e^{-a-\delta K/(1-\delta)}
 \left[|W|e^{-s/|W|}-\big(e_0(1+C_K/a)+e^{-K_0}+\zeta\big)N-1\right].
\]
First take \(K_0\) large and \(a,\zeta\) small depending on \(\xi\), then take \(\beta\) as required for the catalogue union bound, finally take \(\delta\) sufficiently small. Since \(|W|e^{-s/|W|}\le N\), this proves (3) for all large \(N\), with finite smaller sizes absorbed by the constants. The diagonal entries \(P(y,y)\) are genuinely unrestricted; removing them in the hazard ledger is important for sparse traces.

## 2. A uniformly positive thinning scale with diffuse trace targets

For a deterministic subset \(A\) and \(x,y\in A\), let \(P^A(x,y)\) be the distribution of the next visit to \(A\) after time 0 from \(x\), on strict positive time. This is a stochastic symmetric matrix. Indeed a finite symmetric chain decomposes into closed recurrent components, so eventual return to the start's component of \(A\) is certain; and path reversal of each term with endpoints \(x,y\) and internal vertices outside \(A\) proves symmetry. For \(B\subset A\), tracing \(P^A\) further to \(B\) equals \(P^B\), by the strong Markov property. In particular for \(x\in B\),
\[
 P^B(x,x)\ \ge\ P^A(x,x)+\sum_{y\in A\setminus B}P^A(x,y)^2.
 \tag{9}
\]
Use the direct one-step return and the two-step excursions \(x\to y\to x\) through deleted \(y\); they are disjoint trace events. This is where ordinary symmetry, not only a row budget, is essential.

Now take nested Bernoulli sets \(A_j\), retaining each state at each stage independently with probability \(1/2\), starting with \(A_0\) the whole space. Put
\[
 d_j=\frac1n\sum_x\mathbb E[P^{A_j}(x,x)\mid x\in A_j],\qquad
 b_j=\frac1n\sum_x\mathbb E\!\left[
   \sum_{\substack{y\in A_j\\y\ne x}}P^{A_j}(x,y)^2\ \middle|\ x\in A_j
 \right].
\]
On conditioning that \(x\) survives to stage \(j+1\), the distribution of \(A_j\) is unchanged relative to conditioning that it survives to stage \(j\); other retained states are independently deleted with probability \(1/2\) at the next stage. Thus (9) gives \(d_{j+1}-d_j\ge b_j/2\). Since all \(d_j\) are in \([0,1]\), for any fixed integer \(J\ge1\) one can choose a deterministic \(j\in\{0,\ldots,J-1\}\) (depending on \(P,n\), not the path) with \(b_j\le2/J\). Set \(\alpha=2^{-j}\) and sample \(A=A_j\) independently of the walk. Its state indicators are independent Bernoulli\((\alpha)\) and \(\alpha\ge2^{-(J-1)}\).

For each chosen \(A\), let \(W\) consist of those \(y\in A\) whose off-diagonal squared trace-row sum is at most \(\delta^2\). Each \(y\in W\) has all off-diagonal **incoming** probabilities at most \(\delta\), by symmetry. The definition of \(b_j\) gives \(\mathbb E|A\setminus W|\le 2\alpha n/(J\delta^2)\). Hence for any fixed \(\rho,q_*>0\) and large enough \(J=J(\rho,q_*,\delta)\), with probability at least \(1-q_*-o(1)\),
\[
 (1-\rho)\alpha n\le |A|\le(1+\rho)\alpha n,\qquad |W|\ge(1-2\rho)\alpha n .
 \tag{10}
\]
The first assertion is binomial concentration, uniform because the minimum possible \(\alpha\) is a positive constant; the second is Markov on the discarded count \(|A\setminus W|\). Both statements depend only on \(A\) and \(P\), not on the walk. No induction assuming the trace is diffuse on all pairs is needed.

## 3. Recover the full range from its thinned trace

Fix \(T>0,\varepsilon>0\). Choose \(0<\rho<1/4,\eta\in(0,1)\) and \(0<\xi<1\) sufficiently small that for all \(u\in[0,T]\),
\[
 1+\rho-(1-2\rho)e^{-(u+\eta)/(1-2\rho)}+\xi(1+\rho)
 <1-e^{-u}+\varepsilon-\rho.
 \tag{11}
\]
Such choices follow by uniform continuity in the parameters at zero. Apply (3) with \(T_0=2(T+1)\) and \(\xi\) to obtain \(\delta\). Set \(q_*<\eta/(4(T+\eta))\), then use §2 to choose a thinning scale with (10). All these parameters, including the minimum allowed \(\alpha\), depend only on \(T,\varepsilon\).

For a fixed \(1\le i\le Tn\) with \(u=i/n\) let
\[
 J_i=\sum_{b=0}^{i-1}\mathbf1_{\{X_b\in A\}},\qquad
 R_i^A=\big|A\cap\{X_0,\ldots,X_{i-1}\}\big|,\qquad
 \ell=\lfloor\alpha(i+\eta n)\rfloor .
\]
Conditional on any original path prefix, \(R_i^A\) is binomial with mean \(\alpha R_i\). Hence \(R_i^A\ge\alpha(R_i-\rho n)\) with conditional probability \(1-o(1)\), uniformly over paths and over the finitely many allowed scales. Conditional on the same path one has \(\mathbb E_A J_i=\alpha i\). Markov's inequality alone gives
\[
 \mathbb P_A(J_i\le\ell)\ge \frac{\eta n}{i+\eta n}\ge\frac{\eta}{T+\eta}.
 \tag{12}
\]
This is sufficient even with very large local times, because one needs only a fixed positive probability of an accurate witness; no concentration of the sampled clock is asserted. Together with (10), independence of \(A\) from the path, and the binomial range calibration, these events hold simultaneously with conditional probability at least \(\eta/[2(T+\eta)]\) for every path prefix and all sufficiently large \(n\).

If \(R_i>n(1-e^{-u}+\varepsilon)\) and these events occur, (11) gives
\[
 R_i^A>|A|-|W|e^{-\ell/|W|}+\xi |A|.
 \tag{13}
\]
Indeed \(w e^{-\ell/w}\) increases in \(w>0\), \(\ell\le\alpha n(u+\eta)\), and (10) bounds the right-hand side divided by \(\alpha n\) by the left-hand side of (11). Meanwhile \(J_i\le\ell\) means that these thinned discoveries are contained in the first \(\ell+1\) positions of the \(P^A\) trace. If there is no visit to \(A\), (13) is impossible by its nonnegative right-hand side. Conditional on fixed \(A\), at the first visit to \(A\) the strong Markov property starts a trace chain with some initial distribution, for which (3) is uniform. On a good \(A\), \(\ell\le T_0|A|\). Consequently for every such \(A\), the probability of (13) together with \(J_i\le\ell\) is at most \(C e^{-c|A|}\le C e^{-c'n}\). Averaging over \(A\) and using the lower conditional probability in (12) proves the pointwise additive exponential bound, with constants uniform in \(i\le Tn\). A union bound over these integers yields (1), absorbing a linear prefactor by reducing \(c\).

Finally, if \(i/n\) is below a small fixed \(a_\varepsilon>0\), then \(i\le(1+\varepsilon)n(1-e^{-i/n})\) and \(R_i\le i\); if \(i/n\) is above a large fixed \(T_\varepsilon\), then \(n\le(1+\varepsilon)n(1-e^{-i/n})\). Between these values any multiplicative excess in (2) implies additive excess \(\varepsilon(1-e^{-a_\varepsilon})n\), and (1) applies. For uniform independent draws, elementary occupancy uses vacancy marginals \((1-1/n)^i\) and nonpositive pairwise covariance of vacancy indicators to get \(R_{\lfloor un\rfloor}/n\to1-e^{-u}\) in probability for fixed \(u>0\). Complete-graph walk can be coupled by skipping draws equal to its current vertex in the iid stream; during \(O(n)\) steps the number skipped is \(O_{\mathbb P}(1)\), and the initial vertex changes at most one discovery. This proves sharpness of the curve.

## 4. Prior scope

Aldous's 1990 Conjecture 14 concerns the whole coupon curve, not merely the event of complete coverage by \(Cn\). [Dubroff–Kahn, Linear cover time is exponentially unlikely, Ann. Probab. 53 (2025), 1–22](https://doi.org/10.1214/24-AOP1699) establish the latter exponential statement, including the symmetric-chain case by their reversible extension; [preprint Theorems 1.2 and 1.7 and §3](https://arxiv.org/pdf/2109.01237#page=5) already supply the small-transition full-target estimate and the stopped reciprocal-survival martingales, and use sparse submultisets to build a catalogue of witnesses to full coverage. Their method is explicitly credited here. The distinctions are the absolute \(\ell_1\) hazard-profile catalogue to recover the sharp **fraction**, and the diagonal-increment thinning argument (9) plus clock calibration (12) to transfer that sharp fraction to every symmetric chain. A targeted search for the range conjecture and sharp coupon envelope did not locate (1)–(2) in the literature. This is distinct from Aldous–Fill's expected stationary full-cover-time extremal problem and from the UST-degree Conjecture 13.
