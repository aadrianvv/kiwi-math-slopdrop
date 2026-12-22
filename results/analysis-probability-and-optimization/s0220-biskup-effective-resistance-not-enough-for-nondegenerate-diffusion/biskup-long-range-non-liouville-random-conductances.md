# Biskup's usual conductance conditions do not imply sublinear Liouville

Research draft. Biskup's 2011 Problem 4.18 is negative under its literal hypotheses: counting only a positive finite mean total conductance, irreducibility, and translation ergodicity permits stationary mixing conductances on every \(\mathbb Z^d\), \(d≥1\), with nonconstant **bounded** harmonic functions. One can use degree-seven unit networks or make every pair of distinct vertices have strictly positive conductance. In contrast, the bounded-range interpretation is affirmative, as is the case of finite annealed second jump moment. The latter is a credited consequence of the Benjamini–Duminil-Copin–Kozma–Yadin entropy method, not a new solution of their theorem.

## 1. Literal source and scope

[Biskup, *Recent progress on the Random Conductance Model*, Problem 4.18, printed p. 347](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=54), asks whether an a.e. realization satisfying the “usual conditions” admits no nonconstant sublinear harmonic functions. [Definition 3.1](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=31) refers exactly to (1)–(3) of [Proposition 2.3](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=20): \(\pi_\omega(0)>0\) a.s. and \(\mathbb E\pi_\omega(0)<\infty\), irreducibility on the lattice, and ergodicity under lattice shifts. The ambient model [§1.1](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=3) allows arbitrary conductance pairs as distinct from the specifically named nearest-neighbor model. The extra second-moment requirement (3.23) is separately imposed in Proposition 3.7, not included in the definition of the usual conditions. The paragraph after Problem 4.18 explicitly distinguishes its i.i.d. nearest-neighbor expectation from general environments. Our counterexample is genuinely long-range, not a refutation for nearest-neighbor environments. Boundedness makes it sublinear for either Euclidean or infinite graph distances where those distances tend to infinity.

## 2. Pullback of a non-Liouville walk by orbit equivalence

Let \(\Gamma=\mathbb Z_2\wr\mathbb Z^3\) and take a free ergodic Bernoulli probability-preserving \(\Gamma\)-action. It is an action of an infinite countable amenable group (a locally finite by abelian extension). By [Ornstein–Weiss, *Ergodic theory of amenable group actions I*, 1980](https://doi.org/10.1090/S0273-0979-1980-14702-3), transfer a free Bernoulli \(\mathbb Z^d\)-action \(T\) to the same probability space by an orbit equivalence. After discarding an invariant null set, these actions are free and have exactly the same orbits, and \(T\) is measure preserving and mixing, being conjugate to the Bernoulli shift. For a state \(\eta\) in this set write \(\gamma_\eta(x)\) for the unique element with \(T^x\eta=\gamma_\eta(x)\eta\). This is a measurable bijection \(\mathbb Z^d\to\Gamma\); measurability follows because each value is specified by an equality of measurable points in a standard probability space.

For any symmetric probability measure \(\mu\) on \(\Gamma\), with no mass at the identity and generating support, put
\[
  \omega^\eta_{xy}=\mu\big(\gamma_\eta(y)\gamma_\eta(x)^{-1}\big),\qquad x\ne y .
\tag{1}
\]
The graph is the \(\mu\)-weighted Cayley graph, with coordinate \(x\mapsto\gamma_\eta(x)^{-1}\) for the right-multiplication convention (symmetry of \(\mu\) takes care of inversion). In particular \(\pi_\omega(x)=1\) at every x and the walk is irreducible. Moreover
\(\gamma_{T^z\eta}(x)=\gamma_\eta(x+z)\gamma_\eta(z)^{-1}\), so
\(\omega^{T^z\eta}_{xy}=\omega^\eta_{x+z,y+z}\).
The environment law is therefore a factor of the mixing Bernoulli \(\mathbb Z^d\)-shift, and is stationary and mixing. Every such realization inherits all bounded harmonic functions of the \(\mu\)-walk on \(\Gamma\).

For the simplest choice, take \(\mu\) uniform on the six unit moves in the \(\mathbb Z^3\) base and the involution toggling the lamp at the current base position. Scaling all conductances by 7 makes them unit on a connected degree-seven graph. The base walk is a lazy transient symmetric walk on \(\mathbb Z^3\); hence the lamp at the origin has an eventual value. The probability it is eventually on, as a function of the starting lamplighter state, is bounded and harmonic by the Markov property. It is nonconstant: from a base position v sufficiently far from zero the probability to visit zero is less than \(1/2\), so starting with lamp zero off or on gives probabilities on opposite sides of \(1/2\). The decay of the base hitting probability also follows from the Green calculation below.

## 3. Strictly positive conductances between every pair

The bounded harmonic obstruction survives replacing \(\mu\) by a suitable symmetric full-support probability measure on \(\Gamma\setminus\{1\}\). Assign a positive share to the previous seven generators and distribute the remaining mass over an enumeration of inverse pairs so that
\(\sum_{\gamma=(f,t)}\mu(\gamma)|\operatorname{supp}f|<\infty\); this is possible by giving pair j mass proportional to \(2^{-j}/(1+|\operatorname{supp}f_j|)\). Inverses translate lamp support and hence do not change its size. The projected symmetric \(\mathbb Z^3\) walk still dominates a positive multiple of nearest-neighbor moves (and has holding probability at least that of the toggle). For its Fourier function \(\widehat\mu_{\rm base}\),
\(
 1-\widehat\mu_{\rm base}(\theta)\ge c\sum_{j=1}^3(1-\cos\theta_j).
\)
Thus the Green function is the Fourier coefficient of the integrable function \(1/(1-\widehat\mu_{\rm base})\) and is bounded with \(G(v)\to0\) as \(|v|\to\infty\). One may first use the discounted Green function \(1/(1-r\widehat\mu_{\rm base})\), \(r\uparrow1\); a constant times \(1+1/(1-\widehat\mu_{\rm base})\) dominates for \(r≥1/2\), so dominated convergence and then Riemann–Lebesgue apply.

From base v the expected total count of times that a right multiplication modifies lamp zero is
\(\sum_{\gamma=(f,t)}\mu(\gamma)\sum_{z\in\operatorname{supp}f}G(v+z)\).
This is finite and tends to zero as \(|v|\to\infty\) by dominated convergence. Thus again lamp zero stabilizes a.s., and from far v it is changed with probability less than \(1/2\); the same bounded harmonic function distinguishes the two starting lamp values. Formula (1) now has \(\omega_{xy}>0\) on all \(x\ne y\) with row sums 1. Measurable relabeling, not a change of the underlying walk, gives both counterexamples.

## 4. The affirmative finite-second-moment interpretation

For comparison, if the usual conditions also have \(\mathbb E\sum_y\omega_{0y}|y|^2<\infty\), there are almost surely no nonconstant harmonic \(h(x)=o(|x|)\). This includes all bounded-range conductances, with no uniform ellipticity required. The argument below is the entropy proof of [Benjamini–Duminil-Copin–Kozma–Yadin, *Disorder, entropy and harmonic functions*, Theorems 3 and 8](https://arxiv.org/abs/1111.4853), applied with the ambient displacement and its reversible bound rather than requiring a separate diffusive bound on graph distance. Their Example 2.1 already includes uniformly elliptic conductances and Example 2.2 includes supercritical percolation.

Let \(Q\) be the rate-biased stationary law of the environment seen from the walker, equivalent to the input law. Under \(Q\), stationary labeled walk segments reverse with jumps negated, by symmetry and stationarity of the conductances. With \(f(\omega)=E_0^\omega X_1\), subtracting the conditional drifts \(f\) from the forward and reversed increments gives martingales \(M_n,\widetilde M_n\) each with second moment at most \(n\mathbb E_Q|X_1|^2\). For a segment of length n the identity is
\(2X_n=M_n-\widetilde M_n+f(\omega)-f(\tau_{X_n}\omega)\).
Thus \(\mathbb E_Q|X_n|^2≤C n\), including arbitrary dependence and unbounded jump sizes satisfying the second moment (here and below \(\mathbb E_Q\) includes walk expectation when appropriate).

Write \(p_n^\omega=\mathscr L_{P_\omega^0}(X_n)\), \(H_n=\mathbb E_Q H(p_n^\omega)\), and let \(I_n(\omega)\) be the quenched mutual information between \(X_1\) and \(X_n\). The entropy chain rule and stationarity give \(\mathbb E_Q I_n=H_n-H_{n-1}\). Comparison with the probability proportional to \(\exp(-|x|^2/n)\) on the lattice gives \(H_n≤(d/2)\log n+C\) by the displacement bound (entropy is at most cross-entropy). Thus there is a deterministic \(n_j\to\infty\) for which \(n_j\mathbb E_Q I_{n_j}\) is bounded; otherwise summing the eventual harmonic lower bound for the entropy increments contradicts the logarithmic upper bound. Fatou applied to \(n_j I_{n_j}(\omega)+n_j^{-1}E_\omega^0|X_{n_j}|^2\) now gives a subsequence in almost every environment along which both terms are bounded.

For \(p=p_n^\omega\) and \(q_z=\mathscr L(X_n\mid X_1=z,\omega)\), Cauchy–Schwarz and the Hellinger–entropy bound yield
\[
 |h(0)-h(z)|^2
 \le \left(\sum_y(p+q_z)(y)h(y)^2\right)\,2D(q_z\Vert p).
\]
Here harmonicity can be iterated because the annealed second moment, then stationarity and countability, ensure the needed finite moments for all fixed lattice starts and times in a common full set. For the inequality, \(\sum(p-q_z)^2/(p+q_z)\le2\sum(\sqrt p-\sqrt{q_z})^2\le2D(q_z\Vert p)\). Averaging the square-root bound over \(z\) with one-step probabilities, and using Cauchy–Schwarz once more and \(\sum_z p_1^\omega(z)q_z=p\), gives
\[
 E^\omega_0|h(0)-h(X_1)|
    \le 2\big(I_n(\omega) E^\omega_0 h(X_n)^2\big)^{1/2}.
\]
Now \(h(y)^2≤\varepsilon |y|^2+C_\varepsilon\) for every \(\varepsilon>0\). On the good subsequence the right side is at most \(C_\omega\sqrt\varepsilon+o(1)\). Sending \(\varepsilon\downarrow0\) shows equality of h at every positive-conductance neighbor of 0. The environment event is independent of h. Intersect its translations and use connectivity to conclude.

Even the weaker assertion about bounded harmonic functions follows whenever \(\mathbb E_Q\log(1+|X_1|)<\infty\): compare entropy to a probability proportional to \((1+|x|)^{-d-1}\) instead. Then \(H_n=o(n)\), since \(\log(1+|X_n|)≤\log n+\max_{j≤n}\log(1+|X_j-X_{j-1}|)\), and the expected maximum divided by n tends to zero for identically distributed integrable nonnegative variables by truncation, without independence. The information bound then gives an a.s. subsequence with \(I_n(\omega)\to0\) and proves bounded Liouville. In particular the stationary pullbacks in Sections 2–3 necessarily lack the annealed logarithmic moment. This is a restriction on geometric jump lengths, not on outgoing total conductance.

The use of an amenable lamplighter's nontrivial boundary and the qualitative orbit-equivalence theorem is classical. For related quantitative orbit-equivalence couplings and Liouville comparisons on Cayley groups, see [Delabie–Koivisto–Le Maître–Tessera (2022), §§5.3, 6.3](https://doi.org/10.5802/ahl.155); their hypotheses and conclusions concern integrability of orbit couplings and Liouville properties of group random walks. Searches for Problem 4.18 and for a non-Liouville stationary long-range lattice conductance law obtained by this pullback did not identify an exact prior.