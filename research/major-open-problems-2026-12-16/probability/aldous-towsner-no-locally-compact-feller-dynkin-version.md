# A reversible Aldous–Towsner limit with no locally compact Feller–Dynkin version

**Theorem.** A sequence of finite connected, uniformly stationary, reversible weighted networks, normalized by \(\operatorname{tr}P_1=2\) and with traces bounded at every fixed positive time, has a limiting density array for which there is no locally compact metrizable \(C_0\)-Feller realization. The exclusion allows adding arbitrary zero-stationary-mass points, changing labels, and starting from any version of the same sampled density array. In particular there is no compact metrizable realization with weakly continuous kernels at positive times and stochastic continuity at zero.

This complements the positive Polish heat-row result for [Aldous's 2018 question, slide 5](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5): the general Polish weak-kernel Feller property does not imply, and cannot always be replaced by, the locally compact Feller–Dynkin property. The mechanism is the classical branch-point phenomenon of Ray compactification (see [Getoor–Sharpe, 1975](https://www.numdam.org/articles/10.5802/aif.580/) and [Williams, 1976, Part 2](https://www.numdam.org/item/SPS_1976__10__216_0.pdf#page=5)). The assertion here rules out **every** locally compact Feller–Dynkin realization of a reversible normalized finite-network limit, not just one natural compactification.

## 1. A two-hub reversible chain

The states are hubs \(a,b\) and leaves \(k\ge1\). Assign masses \(\pi_a=1/3\), \(\pi_b=1/2\), \(\pi_k=2^{-k}/6\), totaling one, all distinct. A leaf \(k\) jumps to each hub at rate \(k/2\); from hub \(h\) the reverse rate is \(k\pi_k/(2\pi_h)\). There are no other transitions. The hub exit rates are finite, at most \(1/2\), since \(\sum k\pi_k=1/3\). A jump path alternates between hubs and leaves. Hub holding times stochastically dominate iid exponentials of rate \(1/2\) by using independent holding-time uniforms, so there is no explosion. The kernels \(P_t\) are continuous in total variation as functions of \(t\) at each start, by coupling at the same path and using the absence of jumps at any fixed deterministic time. Detailed balance with \(\pi\) follows either by path reversal or the finite truncations below; in particular \(\pi\) is stationary.

The positive-time entrance law of remote leaves has the explicit limit
\[
 P_t(k,\cdot)=e^{-kt}\delta_k+\int_0^t k e^{-ks}
           \frac{P_{t-s}(a,\cdot)+P_{t-s}(b,\cdot)}2\,ds
 \ \xrightarrow[k\to\infty]{\mathrm{TV}}\
 \frac{P_t(a,\cdot)+P_t(b,\cdot)}2. \tag{1}
\]
Indeed the exponential first-jump time tends to zero, its missed mass is \(e^{-kt}\), and the hub laws are TV-continuous at time \(t>0\). The same statement holds after any fixed positive rescaling of time.

## 2. Bounded finite networks and convergence of the normalization

Let \(S_N=\{a,b,1,\dots,N\}\), and remove jumps to all other leaves. The invariant law \(\pi^{(N)}\) is the normalized restriction of \(\pi\) by balance. The finite and infinite paths from each fixed old state can run together until the infinite path takes a discarded hub exit. Using shared clocks at hubs and leaves, the probability of such a divergence up to time \(T\) is at most \(T\max_{h=a,b}\sum_{k>N}k\pi_k/(2\pi_h)\). This tends to zero. For any \(k\le N\) the return probability is bounded by the no-first-jump probability plus the probability that a jump to \(k\) occurs by time \(t\). Hence for fixed constants \(0<u<v\),
\[
 \sup_{u\le t\le v} P_t^{(N)}(k,k)
 \le e^{-ku}+C v\, k\pi_k . \tag{2}
\]
The bound follows by the integrated jump-rate upper bound from the two hubs, and holds for the infinite chain as well. In particular the trace \(G(t)=\sum_x P_t(x,x)\) is finite and continuous for \(t>0\), and \(G_N(t)=\operatorname{tr}P_t^{(N)}\to G(t)\) uniformly on compact positive-time intervals. Indeed the common trace tail in (2) is summable, and convergence for every fixed diagonal entry is uniform over bounded times by the path coupling. The normalized density will then satisfy the Towsner positive-time \(L^2\) continuity since, by reversibility and the semigroup,
\(\langle p_s,p_t\rangle_{L^2(\pi^2)}=G(s+t)\).

To check the unique normalization time, the nonzero finite generator eigenvalues are uniformly bounded below. Set
\[
 \mathcal E_N(f,f)=\sum_{k\le N}\frac{k\pi_k^{(N)}}2
       \bigl((f(k)-f(a))^2+(f(k)-f(b))^2\bigr)
\]
for the Dirichlet form. Bound the variance by \(\sum_x\pi_x^{(N)}(f(x)-f(a))^2\). The leaf terms are at most \(2\mathcal E_N\). Compare \(b\) to \(a\) through leaf \(1\), using \((f(b)-f(a))^2\le2((f(b)-f(1))^2+(f(1)-f(a))^2)\); its weighted term is at most \(4(\pi_b/\pi_1)\mathcal E_N=24\mathcal E_N\). Thus the first nonzero eigenvalue is at least \(1/26\). Testing with the indicator of \(a\) bounds that eigenvalue above by \(\frac{1/2}{1-\pi_a^{(N)}}<1\). For any \(0<s<t\), the difference \(G_N(s)-G_N(t)\) is therefore at least \(\min_{1/26\le\lambda\le1}(e^{-s\lambda}-e^{-t\lambda})>0\), so \(G\) is strictly decreasing. The first three hold-in-place probabilities bound \(G(t)>2\) for small positive \(t\). The uniform gap gives \(G_N(t)-1\le e^{-(t-1)/26}(G_N(1)-1)\) for \(t\ge1\), and the right hand side tends uniformly to zero by (2). There is consequently a unique \(\tau>0\) with \(G(\tau)=2\).

For uniform stationarity replace each base point \(x\in S_N\) by \(b_x=M_N\pi_x^{(N)}\) labels, taking a common integer denominator \(M_N\). Send each macro jump to a uniformly chosen label in its destination block, and refresh uniformly inside the present block at rate \(M_N^2\) (self-refreshes can be ignored). Each pair of labels across two blocks has symmetric rate by balance and proportionate block sizes; rates inside each block are also symmetric. Block-constant functions see the base chain, and the zero-sum subspace on block \(x\) has decay rate \(M_N^2+\lambda_x^{(N)}\), where \(\lambda_x^{(N)}\) is its macro exit rate. Thus the extra trace is at most \(M_Ne^{-M_N^2t}\). The cloned trace converges uniformly to \(G\) on compact positive-time intervals. It is continuous strictly decreasing to one, so its unique level-two normalization time \(\tau_N\) tends to \(\tau\); bracket the root by any two nearby times on opposite sides of \(\tau\). At each fixed normalized positive time, (2) and the extra trace bound give uniform boundedness.

Finally, the clone transition density at time \(t\) differs from the base block density \(P_t^{(N)}(x,y)/\pi_y^{(N)}\) by at most \(M_Ne^{-M_N^2t}\) uniformly including on the diagonal, by the zero-sum block evolution just described. Under uniform iid sampling of clone labels the sampled blocks have law \(\pi^{(N)}\to\pi\) in total variation. On any fixed set of sampled block states the finite transition probabilities at time \(\tau_N t\) tend to \(P_{\tau t}(x,y)\), by the path coupling and time continuity. Therefore the sequence of normalized uniformly stationary networks has exactly the density array of \(P_{\tau t}\) as its limit, for every finite list of times and indices.

## 3. Intrinsic recovery of the positive-mass states

The following argument avoids assuming any correspondence of zero-mass states between realizations. Suppose a second metrizable stationary realization with the same density array has kernels \(Q_t\), stationary law \(\mu\), and satisfies \(Q_q f\to f\) pointwise as rational \(q\downarrow0\) on a class of bounded continuous functions separating its points. Let \(V_i\) be its iid stationary samples, and write \(D_{ij}(q)=h_q(V_i,V_j)\) for a positive rational-time transition density. For each fixed \(i,j,q\) the conditional strong law over independent samples with indices \(\ell\notin\{i,j\}\) recovers from the array the value
\[
 \lim_{n\to\infty}\frac1n\sum_{\substack{\ell\le n\\\ell\notin\{i,j\}}}
   |D_{i\ell}(q)-D_{j\ell}(q)|
   =\|h_q(V_i,\cdot)-h_q(V_j,\cdot)\|_{L^1(\mu)} .
\]
This holds simultaneously for the countable set of tests. Two samples have zero distance for every rational \(q>0\) if and only if they are the same state: the nontrivial direction follows by testing the equal transition laws on the separating functions and letting \(q\downarrow0\). The same holds for the original countable chain by its TV continuity at zero at each fixed state. Thus equality of sample states is an array-measurable relation. Frequencies of its classes, again by the conditional strong law, are the respective stationary masses of their labels.

Every state of the original chain has a distinct positive mass and is sampled eventually almost surely. By equality of array laws, each corresponding positive mass labels a unique atom in the second realization, and there is no leftover stationary mass because the recovered masses sum to one. For each pair of these labels and each rational \(q>0\), choose the first sample in each of their classes. Their array entry times the destination mass is the deterministic transition probability between the original states, and has the identical value in the second realization. This identifies all positive rational-time rows from atoms, as probability measures on the recovered countable support. No information about dynamics started at null points is inferred or needed.

## 4. No locally compact extension with the Feller–Dynkin property

Suppose now that \(Q_t:C_0(E)\to C_0(E)\) is a Feller–Dynkin semigroup on a locally compact metrizable space, strongly continuous at zero. The separating tests of §3 include \(C_0(E)\), so denote the recovered atoms by \(a,b,k\) again. Let \(f\in C_c(E)\) be nonnegative and equal to one at \(a\). For any fixed rational \(t>0\), (1) and array recovery imply \(Q_t f(k)\to\frac12(Q_t f(a)+Q_t f(b))>0\): the positive holding probability at \(a\) suffices for positivity. Since \(Q_t f\in C_0(E)\), a positive superlevel set is compact and contains the tail of the leaf sequence. Some subsequence \(k_j\) converges to \(x\in E\).

For every positive rational \(q\) and every \(g\in C_0(E)\), continuity in the start and (1) imply
\[
 Q_q g(x)=\lim_j Q_q g(k_j)=\tfrac12\bigl(Q_qg(a)+Q_qg(b)\bigr).
\]
Let \(q\downarrow0\). Then \(g(x)=\tfrac12(g(a)+g(b))\) for every \(g\in C_0(E)\), which is impossible since these functions separate the Dirac probability at \(x\) from the nontrivial two-point mixture. This conclusion covers \(x\) of zero stationary mass as well. On a compact metrizable space the same proof needs only weak continuity at positive times and stochastic continuity at zero, because all continuous functions belong to \(C_0(E)\) and the leaf sequence already has a convergent subsequence. The obstruction is not an impossibility of a Polish or a càdlàg realization: the original countable chain has both, and its discrete kernel is strong Feller in the weak-kernel convention.
