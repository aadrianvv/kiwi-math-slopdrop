# A reversible Markov counterexample to both Miyoshi–Rolski converses

Research proof, 18 December 2026. Not externally refereed.

**Exact target.** Miyoshi and Rolski, [*Ross type conjectures on monotonicity of queues*, §3, Remark 1, manuscript p. 8](https://math.uni.wroc.pl/~rolski/Publications/darylF2f.pdf#page=8) (published *Australian & New Zealand Journal of Statistics* **46**(1) (2004), 121–131, published p. 128), ask two converses. Does the supermodular decrease of every lag pair of a stationary discrete-time Markov process force its transition kernel to be stochastically monotone? Does full supermodular regularity force double stochastic monotonicity (forward and reversed)? The same strictly positive, reversible four-state chain answers **no** to both. The construction also works for a continuous-time Markov process, with failure of stochastic monotonicity at every positive time. The separate on–off and general semi-Markov question in the following example is not addressed here.

Use the standard product order; a real test on a product of finite ordered sets is supermodular if \(f(x\wedge y)+f(x\vee y)\ge f(x)+f(y)\). Supermodular regularity means that, for every such test of the stationary samples at times \(0,t_1,t_1+t_2,\ldots,t_1+\cdots+t_j\), increasing any single nonnegative time gap does not increase the expectation.

## 1. An independent product closure

If \(A\) and \(B\) are independent supermodular-regular processes with ordered state spaces, and \(H(a,b)\) is nondecreasing in each argument separately, then \(H(A,B)\) is supermodular regular. To lengthen a given time gap in its sample vector, first lengthen that gap only for the \(A\)-process, holding the sample times for \(B\) fixed. Conditional on the entire selected \(B\)-vector \((b_i)\), the test in the \(A\) coordinates is \(f((H(a_i,b_i))_i)\), which is supermodular because separate scalar nondecreasing maps preserve coordinatewise meets and joins. Independence allows use of \(A\)'s supermodular order with this fixed vector, so expectation cannot increase. Now similarly lengthen the gap in \(B\) alone. This proves the claim and iterates to any finite number of factors.

For completeness, a symmetric stationary binary Markov chain having nontrivial eigenvalue \(r\in[0,1]\) is supermodular regular (also a case of the authors' Theorem 1). At the two ends of the changed gap \(d\), the stationary joint probabilities are \((1+r^d)/4\) for either equal pair and \((1-r^d)/4\) for either unequal pair. At \(d=0\) take \(r^d=1\), representing the two coincident samples. Conditional on these endpoint values, the histories to the left and right are independent; by reversibility and the two endpoint transition laws, neither conditional history depends on \(d\). By common uniforms, the left conditional histories \(L_0,L_1\) from endpoint bits 0 and 1 can be coupled with \(L_0\le L_1\) coordinatewise; the same holds for the right histories \(R_0,R_1\), using independent uniforms. Include the endpoint bits in the corresponding histories. Supermodularity gives
\[
 f(L_0,R_0)+f(L_1,R_1)\ \ge\ f(L_0,R_1)+f(L_1,R_0).
\]
Averaging, the expectation for the full test is nondecreasing as a function of \(r^d\). This is the desired gap ordering. For the continuous-time symmetric bit flipping at rate \(\beta/2\), make the same argument with \(r^d\) replaced by \(e^{-\beta d}\). Coincident observations and absence of observations on either side beyond the endpoint cause no change.

## 2. Four-state chain and the exact failed order

Let \(0<a<b<1\) and take independent symmetric binary chains \(A,B\) with persistence eigenvalues \(a,b\), in stationarity. Set
\[
 X_j=2A_j+B_j\in\{0,1,2,3\}
\]
in the ordinary numerical order. The map is a bijection on the two-bit state space, so this is a stationary Markov chain, with uniform stationary law, strictly positive entries and reversibility inherited from the two symmetric kernels. It is supermodular regular by §1. Nevertheless
\[
 P(1,0)=(1+a)(1-b)/4 < (1-a)(1+b)/4=P(2,0).
\]
The test \(x\mapsto 1_{\{x\ge1\}}\) therefore has a strictly larger one-step mean from state 1 than from state 2. This contradicts stochastic monotonicity. By reversibility it also contradicts reversed stochastic monotonicity. Taking just two sample times shows bivariate supermodular lag decrease, yielding the first negative answer as well.

In continuous time let the two bits flip independently at rates \(\beta_A/2>\beta_B/2>0\). The process \(X_t=2A_t+B_t\) is again reversible and supermodular regular by §1. At every time \(d>0\), the same strict inequalities hold with \(a=e^{-\beta_A d}<e^{-\beta_B d}=b\). Thus no time skeleton restores stochastic monotonicity. The example says nothing adverse about the original paper's sufficient condition; it shows that it cannot be a characterization.

**Prior screen.** The primary paper gives these questions immediately after its monotone-Markov sufficient condition. A targeted search by the paper, authors, exact terminology and converses found the original and citations to the sufficient direction, but no published resolution of the converses by this product construction. The proof uses standard binary Markov order and is short; no broader claim about queueing monotonicity is made.
