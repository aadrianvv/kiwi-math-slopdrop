# The optimal co-adapted coupling exponent of a finite continuous-time Markov chain

18 December 2026. Research draft.

Burdzy and Kendall, [*Efficient Markovian couplings: examples and counterexamples*, Ann. Appl. Probab. 10 (2000), Remark after Example 2.12](https://projecteuclid.org/journals/annals-of-applied-probability/volume-10/issue-2/Efficient-Markovian-couplings-examples-and-counterexamples/10.1214/aoap/1019487348.pdf#page=18), ask for a criterion directly from the rates for an efficient coupling, and a calculation of the deficit of the best coupling exponent from the spectral gap. Here is an exact finite linear-feasibility test for the optimal exponential rate. It is attained by a stationary Markovian coupling, even when the optimization allows arbitrary co-adapted histories. Section 3 gives a separate exact criterion for the literal endpoint bound with a fixed prefactor: a history-dependent coupling can attain that bound if and only if some single stationary extreme-row coupling can.

Let \(Q=(q(x,y))_{x,y\in D}\) be the generator of an irreducible finite-state continuous-time Markov chain with at least two states; no symmetry is required initially. A co-adapted coupling means both coordinate processes have the original Markov transition law conditional on the joint past. We may make them stick at their first meeting \(\tau\). Let
\[
 \beta_*=\sup_{\mathcal C}\ \min_{x\ne y}
   \liminf_{t\to\infty}-\frac1t\log {\mathbb P}^{\mathcal C}_{x,y}(\tau>t),
 \tag{1}
\]
where the supremum permits history-dependent co-adapted rules and choices specialized to the initial pair. Write \(\mathcal S=\{\{x,y\}:x\ne y\}\) for the unordered live states, \(\Lambda>2\max_x(-q(x,x))\), and \(P=I+Q/\Lambda\). For a vector \(v\) indexed by \(\mathcal S\), set \(v_{\{k,k\}}=0\). For each unordered pair \(s=\{x,y\}\), fix one ordering \((x,y)\), and denote by \(\Gamma_s\) the transportation polytope of couplings of the two probability vectors \(P_{x,\cdot},P_{y,\cdot}\). Define
\[
 T(v)_s=\min_{\gamma\in\Gamma_s}\sum_{k,l\in D}\gamma_{kl}v_{\{k,l\}}.
 \tag{2}
\]

**Theorem.** For \(\pi\) choosing an extreme transport row at each \(s\), let \(M_\pi\) be the corresponding substochastic live transition matrix (sum the two orientations of each unordered target; drop diagonal targets). Then
\[
 r_*=\min_{\pi}\rho(M_\pi),\qquad
 \beta_*=\Lambda(1-r_*).
 \tag{3}
\]
A minimizing \(\pi\) gives a transposition-invariant, time-homogeneous Markovian coupling attaining (1). For a given \(r\in[0,1]\), the inequality \(r\le r_*\) holds if and only if the following finite linear program is feasible:
\[
\begin{split}
 & v_s\ge0,\qquad \sum_s v_s=1;\\
 & u^s_k+w^s_l\le v_{\{k,l\}}\quad(s=\{x,y\}\in\mathcal S,\ k,l\in D);\\
 & \sum_k P_{xk}u^s_k+\sum_l P_{yl}w^s_l\ge r v_s\quad(s=\{x,y\}\in\mathcal S).
\end{split}
\tag{4}
\]
The transport dual variables \(u^s,w^s\) are real and unrestricted in sign. Thus bisection and LP give the optimal deficit to any prescribed precision, with polynomial size at each evaluation, without enumerating policies. Formula (3) is the exact finite algebraic criterion. In the symmetric setting of the source, \(\beta_*\le\mu_2\) by the usual coupling inequality, and equality in (3) with \(\mu_2\) characterizes efficiency in exponential-rate sense.

## 1. Uniformization and the optimal Perron vector

Condition at any off-diagonal ordered state \((x,y)\) before \(\tau\). Its joint jump intensities \(c_{kl}\) for \((k,l)\ne(x,y)\) are nonnegative and have margin sums
\(\sum_l c_{kl}=q(x,k)\) for \(k\ne x\), and \(\sum_k c_{kl}=q(y,l)\) for \(l\ne y\). This remains true for common-filtration adapted intensities. Indeed each coordinate jump counter has its standard predictable rate by the coordinate Markov property, and the compensator of a joint jump type is dominated by the sum of the two coordinate jump compensators. It is therefore absolutely continuous, and adding joint types gives the stated marginal rate identities. The total joint rate is at most \(2\max_x(-q(x,x))\). Divide by \(\Lambda\) and add the holding probability at \((x,y)\) to get exactly an element of \(\Gamma_{\{x,y\}}\) (swap coordinates when the ordering is reversed). Conversely any such transport row defines feasible joint rates by multiplying all its nonholding probabilities by \(\Lambda\). At diagonal states use synchronous evolution of the single common chain. Taking identical swapped choices at the two ordered realizations of each \(s\) gives a transposition-invariant stationary coupling with killed live generator \(K_\pi=\Lambda(M_\pi-I)\). Its marginals are \(Q\)-chains relative to the full joint filtration by the row margin identities. More generally every co-adapted coupling has, for test functions depending only on its unordered premeeting state, instantaneous killed generator row \(\Lambda(M(a)-I)\) for a feasible transport action \(a\), even if this action varies with its ordered history.

Here is a short proof of the necessary nonlinear Perron fact, including reducible cases. On the simplex \(\{v\ge0:\sum v_s=1\}\), let
\(T_\epsilon(v)=T(v)+\epsilon(\sum_s v_s)\mathbf1\) and normalize this map by its component sum. It is continuous and strictly positive, so Brouwer gives a fixed point \(v_\epsilon>0\), hence \(T_\epsilon(v_\epsilon)=r_\epsilon v_\epsilon\). Choose for each row an extreme transport minimizer in (2) at \(v_\epsilon\); this gives \((M_{\pi_\epsilon}+\epsilon J)v_\epsilon=r_\epsilon v_\epsilon\), with \(J\) the all-ones matrix. Perron–Frobenius gives \(r_\epsilon=\rho(M_{\pi_\epsilon}+\epsilon J)\). For every stationary choice \(\pi\) of feasible rows, even nonextreme ones, \((M_\pi+\epsilon J)v_\epsilon\ge r_\epsilon v_\epsilon\); a positive left Perron vector gives \(\rho(M_\pi+\epsilon J)\ge r_\epsilon\). Let \(\epsilon\downarrow0\) along a subsequence with \(v_\epsilon\to v\) and \(\pi_\epsilon\) fixed (the extreme choices are finite). Spectral-radius continuity and \(T\)'s continuity prove
\[
 T(v)=r_*v,\qquad v\ge0,\quad\sum v_s=1,\qquad
 r_*=\min_\pi\rho(M_\pi)
 \tag{5}
\]
with the value attained at an extreme choice and the same minimum even if allowing all rows. No strict positivity of the limiting \(v\) is needed.

An irreducible finite \(Q\) permits a finite uniform-time positive chance of meeting by independent clocks, uniformly in the starting pair, so an admissible policy has \(r<1\); a bounded-rate holding probability gives \(r_*>0\). For the minimizing policy, the spectral abscissa of \(K_\pi\) is \(\Lambda(r_*-1)\): \(r_*\) is an eigenvalue of the nonnegative \(M_\pi\), and every other eigenvalue has real part at most \(r_*\). Its matrix exponential therefore gives \(P_{x,y}^\pi(\tau>t)\le C(1+t)^{|\mathcal S|-1}e^{-\Lambda(1-r_*)t}\) for all starts. This proves the lower bound on (1).

Conversely (5) implies \((K(a)v)_s\ge-\Lambda(1-r_*)v_s\) at every allowed row, even if chosen adaptively; \(v\) is zero upon meeting. By the compensator argument the process \(e^{\Lambda(1-r_*)t}v(Z_t)\), where \(Z_t\) is the killed unordered state, is a submartingale on each finite time interval for every co-adapted policy. Thus for any starting state \(s\) with \(v_s=\|v\|_\infty>0\) all these policies satisfy
\[
 {\mathbb P}_s(\tau>t)\ \ge\ e^{-\Lambda(1-r_*)t}.
 \tag{6}
\]
The same worst-start lower bound works despite arbitrary histories and policy selection depending on the starting pair. It proves (3). All the statements concern logarithmic decay unless an explicit prefactor is stated.

## 2. A transportation LP from the original rates

If \(r\le r_*\), the vector in (5) gives \(T(v)\ge rv\). Conversely this inequality implies \(M_\pi v\ge rv\) for every stationary policy; iterating a nonnegative matrix on \(v\ne0\) yields \(\rho(M_\pi)\ge r\). Thus \(r\le r_*\) is exactly the feasibility of \(T(v)\ge rv,\ v\ge0,\sum v=1\), not requiring a strictly positive vector. For each row separately, the standard finite transportation LP dual expresses its minimum in (2) as the attained maximum of
\(\sum_k P_{xk}u^s_k+\sum_l P_{yl}w^s_l\) subject to \(u^s_k+w^s_l\le v_{\{k,l\}}\). This is (4) and has \(O(|D|^3)\) variables and \(O(|D|^4)\) explicit constraints. For rational input rates and a rational threshold \(r\) it is an ordinary rational LP. Taking the supremum of its feasible \(r\), or the finite eigenvalue calculation (3), determines the exact real value. In a symmetric chain a real gap eigenfunction \(f\) gives at any pair on which \(f\) differs
\[
 {\mathbb P}_{x,y}(\tau>t)\ge
 \frac{|f(x)-f(y)|}{2\|f\|_\infty}e^{-\mu_2 t},
\]
by taking the coupled expectation of \(f\). This bounds \(\beta_*\) by \(\mu_2\), and turns the foregoing test into the stated criterion for zero deficit. The same argument and algorithm apply to reversible \(Q\) with arbitrary strictly positive stationary weights; uniformization uses no special weights.

## 3. Literal endpoint constants and reducible pair chains

It is important not to derive two-sided constant-times-exponential bounds across all live states just from Perron–Frobenius, as asserted before (2.2) in the source. For a stationary policy \(K\) with killed generator on \(\mathcal S\), let \(\alpha_C\) be the spectral abscissa of its diagonal block for a strongly connected component \(C\) of the live transition graph. For a starting state \(s\), put \(\alpha_s=\max_{C\ {\rm reachable\ from}\ s}\alpha_C\), and let \(h_s\) be the largest number of components with \(\alpha_C=\alpha_s\) on one directed component path reachable from \(s\). Then the exact elementary replacement is
\[
 {\mathbb P}_s(\tau>t)\ \asymp_s\ (1+t)^{h_s-1}e^{\alpha_s t}.
 \tag{7}
\]
Indeed, each irreducible diagonal block has all its semigroup entries bounded above by a constant times \(e^{\alpha_C t}\), and bounded below by a positive constant times it for \(t\ge1\), by the positive Perron eigenvectors and the continuous-time spectral gap from the other block eigenvalues (singletons are immediate). The block upper-triangular Duhamel expansion of \(e^{tK}\) is a finite sum over directed component paths. On a path, integrate the product of the corresponding exponential block bounds over the simplex of nonnegative residence times with sum \(t\). Every component with smaller abscissa than \(\alpha_s\) has an integrable factor after dividing out \(e^{\alpha_s t}\); the critical components contribute at most a polynomial of degree number-critical minus one. A path of only faster components is exponentially smaller even after the simplex polynomial. For the lower bound choose a path with \(h_s\) critical components, use specified positive connecting edges, restrict each faster residence time to \([1,2]\), and every critical residence time to at least one. The remaining simplex volume is bounded below by a constant times \(t^{h_s-1}\) for \(t\) large, and all matrices used have nonnegative entries, so there is no cancellation. This proves (7).

Thus a particular stationary policy has the literal bound \(O(e^{-\beta_*t})\), uniformly in the starts, exactly when:
- every component abscissa is at most \(-\beta_*\);
- no directed component path contains two distinct blocks with abscissa exactly \(-\beta_*\).

**An adaptive endpoint cannot improve on the stationary endpoint.** The following argument is useful because the positive Perron witness in §1 does not control a polynomial prefactor. For \(0\le\lambda<\beta_*\), consider the exponentially weighted occupation value
\[
 W_\lambda(s)=\inf_{\mathcal C}\mathbb E_s^{\mathcal C}
                    \int_0^\tau e^{\lambda t}\,dt.
 \tag{8}
\]
This infimum is finite by a rate-optimal stationary policy from §1. To obtain an actual optimizer simultaneously for all \(s\), iterate
\[
 w^{(0)}=0,\qquad
 w^{(k+1)}
   =\frac{\Lambda^{-1}\mathbf 1+T(w^{(k)})}{1-\lambda/\Lambda}.
 \tag{9}
\]
The denominator is positive since \(\beta_*<\Lambda\). The iteration is monotone and bounded above by the occupation vector of a rate-optimal stationary policy. Indeed that finite vector solves the linear version of (9) for its particular matrix \(M_\pi\), by integrating \(e^{(K_\pi+\lambda I)t}\mathbf 1\), and \(T\le M_\pi\) on every vector. The limit \(w\) thus satisfies
\[
 1+\lambda w_s+\min_a [K(a)w]_s=0,\qquad s\in\mathcal S.
\]
At \(w\), choose a minimizing extreme row at each state. Extend \(w\) by zero on the cemetery. The product rule and §1's jump compensators show that
\[
 e^{\lambda t}w(Z_t)+\int_0^{t\wedge\tau}e^{\lambda u}\,du
\]
is a submartingale for every co-adapted policy and a martingale for the chosen stationary extreme policy, on finite deterministic time intervals. For the latter policy, dropping the nonnegative terminal term and increasing \(t\) shows its infinite-horizon occupation cost is finite and at most \(w_s\). For any policy whose occupation cost is finite, the terminal expectation tends to zero: the tail \(S(t)=\mathbb P_s(\tau>t)\) is nonincreasing, and
\(e^{\lambda t}S(t)\le e^\lambda\int_{t-1}^{t} e^{\lambda u}S(u)\,du\) for \(t\ge1\). Taking limits shows every such policy has cost at least \(w_s\), with equality for the stationary choice; a policy of infinite cost cannot do better. Thus \(w=W_\lambda\), with a single extreme stationary policy attaining (8) for all starting pairs.

Suppose now some adaptive co-adapted coupling gives \(\mathbb P_s(\tau>t)\le C_s e^{-\beta_*t}\) for every \(s\); one may even choose a different adaptive policy for each starting pair. Then \(W_\lambda(s)\le C_s/(\beta_*-\lambda)\). Along some sequence \(\lambda_j\uparrow\beta_*\) the same extreme stationary policy minimizes (8), because there are finitely many such policies. Its \(\alpha_s\) in (7) cannot exceed \(-\beta_*\), since the occupation cost would be infinite for \(\lambda_j\) sufficiently close to \(\beta_*\). If \(\alpha_s=-\beta_*\) and \(h_s\ge2\), (7) would give occupation cost at least \(c_s(\beta_*-\lambda_j)^{-h_s}\) for all large \(j\), by integrating the tail over an interval of times of order \((\beta_*-\lambda_j)^{-1}\). That contradicts the bound from the adaptive rule. The repeated stationary extreme policy therefore satisfies the two component conditions and gives the literal endpoint for every \(s\). The converse is immediate.

To test literal gap-efficient coupling in the symmetric or reversible setting, first test \(\beta_*=\mu_2\), then check the two component conditions among the finite extreme policies from (3). The same finite test at \(\beta_*\) applies without reversibility. In particular this distinguishes rate equality from the exact endpoint and does not infer the latter just from a best spectral abscissa. The analogous per-start two-sided constants in the source are diagnosed by \(h_s=1\) in (7) for the particular stationary policy.

For an explicit difference, take the unit-rate complete three-state chain on \(1,2,3\) (gap 3). At ordered \((1,2)\) couple the jumps \(1\to2,2\to3\) simultaneously, and run \(1\to3\) and \(2\to1\) alone, all at rate 1. From an unordered pair \(\{2,3\}\), or \(\{1,3\}\), couple the two jumps to the third point simultaneously and the jumps to each other separately, at rate 1 each. Swap actions at reversed orientations. The killed chain from \(\{1,2\}\) has survival \((1+2t)e^{-3t}\), although its logarithmic rate is 3. Using only the latter three-kill rule at every pair gives a different policy with the exact endpoint, so the example demonstrates the distinction for a policy, not nonexistence of endpoint-optimal policies in this chain.

**Prior and scope.** The semigroup-rate comparison is placed in the source's co-adapted, not anticipative, convention. [Jansons and Metcalfe, *Numerically Optimized Markovian Coupling and Mixing in One-Dimensional Maps*, Mathematika 54 (2007), pp. 164–168](https://discovery.ucl.ac.uk/id/eprint/24396/1/download.5pdf.pdf#page=6) give the discrete transportation Bellman recursion and the same nonlinear eigenrelation as a computational Ansatz, explicitly without rigorous asymptotic analysis in that discussion. General spectral-radius minimization over independent row sets is an established matrix method; see [Nesterov–Protasov 2013](https://doi.org/10.1137/110850967) and [Kozyakin 2016](https://arxiv.org/abs/1507.00492). The contributions here are the exact continuous-time coupling reduction and dual rate test with a common lower witness against all co-adapted histories, and the exact component-path endpoint test plus the equivalence of adaptive and extreme stationary feasibility at the literal endpoint. The classical nonexistence example of Burdzy–Kendall and its graph-accessibility analysis furnish strict deficit cases; no new counterexample to their finite example or claim concerning reflected Brownian motion in acute triangles is made.