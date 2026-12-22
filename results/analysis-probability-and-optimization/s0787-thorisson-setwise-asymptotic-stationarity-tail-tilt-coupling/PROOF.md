# Exact tail-tilt coupling for setwise asymptotic stationarity

Research proof, 19 December 2026.

**Source/scope.** Hermann Thorisson, [*Open problems in renewal, coupling and Palm theory*, Queueing Syst. 68 (2011), 313–319, Problems 3.1–3.3](https://doi.org/10.1007/s11134-011-9241-2); [author preprint §3, PDF p. 4](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=4). Problem 3.2 asks for a coupling characterization of whole-path *setwise* convergence of shifted laws to a stationary law once total variation has been distinguished. We obtain one by an exact same-time tail coupling to a canonical tilted stationary path law, plus a weak mixing condition on its **deterministic tail factor**. A full total-variation decomposition also treats processes that are not setwise asymptotic. We give valid explicit separation in Problem 3.1, and disprove the suggested single-coupling criterion in Problem 3.3, even with convergence in probability substituted for almost sure. We do not exclude every possible alternative characterization of weak convergence. The classical exact-coupling theorem and reverse martingale convergence are prior ingredients. Thorisson's Theorem 3.1 and Corollary 3.1 in the linked paper address exact coupling or the Cesàro characterization; neither gives the non-Cesàro tail tilt below.

[Zeraoulia's 2026 SSRN author abstract](https://doi.org/10.2139/ssrn.6361341) announces a negative answer to 3.1 from independent coordinates with oscillatory densities of fixed amplitude. We only rely on the public abstract description, not on unseen manuscript details. On the full path σ-algebra the advertised independent product mechanism cannot separate setwise from total variation when the stationary limit is the iid product, as shown in §4. In particular its fixed-amplitude sine formulation gives mutually singular full path laws, not setwise convergence. The short deterministic mixing example in §3 has genuine whole-path convergence.

## 1. Canonical splitting and coupling

Let E be any standard Borel state space, \(\Omega=E^{\mathbb N_0}\), \(S\) the left shift, \(\nu\) any stationary probability on \(\Omega\), and \(\mu\) the given process law, not assumed stationary. Write \(\mu_n=(S^n)_*\mu\) and \(\mathcal F_n=S^{-n}\mathcal B(\Omega)\), \(\mathcal T=\bigcap_n\mathcal F_n\). We use raw σ-fields with conditional expectations modulo \(\nu\). Define the \(\nu\)-singular mass \(\delta_n\) of \(\mu_n\) by its Lebesgue decomposition. It decreases since pushing an absolutely continuous measure forward by the stationary shift preserves absolute continuity. Set \(a=1-\lim_n\delta_n\).

There is a canonical positive finite submeasure \(\mu^{\mathrm a}\le\mu\) of mass a, a singular residual \(\mu^{\mathrm s}=\mu-\mu^{\mathrm a}\), and a unique \(\mathcal T\)-measurable density \(g\ge0\), \(\int g\,d\nu=a\), with these properties:

* Every \((S^n)_*\mu^{\mathrm s}\perp\nu\).
* \(\mu^{\mathrm a}\) and \(g\nu\) admit an exact same-time tail coupling (normalize by a if nonzero): after a finite random time the two paths agree coordinatewise.
* \(g\,d\nu\) restricted to \(\mathcal T\) is precisely \(\mu^{\mathrm a}\) restricted to \(\mathcal T\). Hence neither the tail tilt nor the split depends on conditional-law choices.

**Construction.** For each n choose a \(\nu\)-null Borel set \(N_n\) carrying the singular part of \(\mu_n\), and set \(B_n=(S^n)^{-1}(\Omega\setminus N_n)\). The restriction of μ to \(B_n\) pushes at n to the absolutely continuous part. For \(m<n\), its counterpart \( (S^n)_*(\mu|_{B_m})\) is absolutely continuous, so \(\mu(B_m\setminus B_n)=0\). Thus \(B=\bigcup_n B_n\) has mass \(a=\lim_n\mu(B_n)\). Let \(\mu^{\mathrm a}=\mu|_B\), \(\mu^{\mathrm s}=\mu|_{B^c}\); the latter pushes to \(N_n\) at each n. The definition of each \(B_n\) is unique up to μ-null sets: any two such null carriers both contain the singular submeasure and neither contains absolutely continuous mass.

On B let \(\tau=\min\{n:\omega\in B_n\}\) and define \(f_n\nu=(S^n)_*(\mu|_{\{\tau=n\}})\). Use regular conditional laws under \(\nu\) to populate the first n coordinates of a path Y given its suffix \(S^nY=S^nX\) on \(\{\tau=n\}\). Summing n, the law of Y is \(f\nu\), with \(f=\sum_n f_n\circ S^n\) (use stationarity of \(\nu\)), and it agrees with X from \(\tau\) onwards. These are subprobability statements, or are obtained by normalizing the mass \(a\).

Let \(P\) denote transfer on \(L^1(\nu)\), \((S)_*(h\nu)=(Ph)\nu\), and set \(g=E_\nu[f\mid\mathcal T]\). The identity
\[
             (P^n h)\circ S^n=E_\nu[h\mid\mathcal F_n]                  \tag{1}
\]
holds by testing against shifted events. Reverse martingale convergence therefore gives \(\|P^n(f-g)\|_1\to0\). Consequently \(f\nu\) exact-couples to \(g\nu\). This last implication is the standard TV exact-coupling result used by Thorisson; directly, at stage n couple the maximal common mass of the shifted residual path laws and lift by regular conditional histories. Earlier matched portions cancel from the shifted difference since their full suffixes agree. After each stage the remaining mass is thus the original shifted TV difference, which tends to zero; combining the countably many matched portions is the exact coupling. Glue this to the coupling of X and Y at their common law. Agreement eventually preserves every raw tail event, giving the asserted restriction of the tilt and uniqueness. Use of completions would give the same conditional expectation modulo \(\nu\): a set measurable modulo every decreasing \(\mathcal F_n\) has an exactly tail-measurable version by taking the limsup of one version from each \(\mathcal F_n\).

## 2. Exact answer to Problem 3.2 and TV structure

The shift is invertible modulo \(\nu\) **on the tail factor**, not necessarily on the full path space. Indeed a tail function lies in \(\mathcal F_1\) and can be written \(h\circ S\); factoring it through \(S^{n+1}\) for each n and using stationarity shows h is itself \(\mathcal F_n\)-measurable modulo \(\nu\) for each n, hence tail measurable. Consequently \(P^n g\) is tail measurable and \(\|P^n g-1\|_1=\|g-1\|_1\) by (1).

For all n, the coupling of §1 bounds the difference between \(\mu_n\) and \( (P^n g)\nu+(S^n)_*\mu^{\mathrm s}\) by a quantity tending to zero in TV. The two components of the latter law are respectively absolutely continuous and singular relative to \(\nu\). With TV defined as the supremum of probability differences on events, this gives the exact limit
\[
          \lim_{n\to\infty}\|\mu_n-\nu\|_{\rm TV}
                   =\tfrac12\left[1-a+\int|g-1|\,d\nu\right].           \tag{2}
\]
The persistent singular mass cannot remain in a setwise limit equal to \(\nu\): the single set \(\bigcup_n N_n\) has \(\nu\)-measure zero, and every \(\mu_n\) gives it mass at least \(1-a\).

Thus the exact coupling characterization is:
\[
 \mu_n\longrightarrow\nu\ {\rm setwise}
 \ \Longleftrightarrow\
 \begin{cases}
  \mu\text{ exact same-time tail-couples to }g\nu\text{ for a probability density }g\in L^1(\mathcal T,\nu),\\
  \displaystyle\int g\,(\varphi\circ S^n)\,d\nu\longrightarrow \int\varphi\,d\nu
         \quad\text{for every bounded tail-measurable }\varphi .
 \end{cases}                                                          \tag{3}
\]
Necessity follows from \(a=1\), the canonical coupling and TV approximation. Sufficiency follows by replacing any bounded test of \(P^n g\) by its conditional expectation on \(\mathcal T\) (the shifted density is tail measurable) and using the TV approximation. In words, the only non-TV component of a setwise asymptotic law is an absolutely continuous tilt of the stationary deterministic tail, and this tilt must weakly mix to 1 under its automorphism. The first line of (3) uses one jointly constructed pair of processes, with the second law tilted from \(\nu\) only on the tail; it does not demand exact coupling to \(\nu\) itself. This is genuinely equivalent, unlike such an un-tilted exact coupling.

In particular, for a stationary limit with trivial one-sided tail (including iid), setwise asymptotic stationarity **always** implies TV asymptotic stationarity, for every input process. More generally if the tail has pure-point spectrum, testing (3) against its bounded eigenfunctions implies \(g=1\): a unit-circle phase cannot send a fixed nonzero Fourier coefficient of \(g-1\) to zero. Bounded eigenfunctions still span a dense subspace of L², since an eigenfunction's modulus is invariant and truncating its modulus preserves the eigenfunction property. They form a conjugation-closed multiplicative family and generate the tail mod \(\nu\) by this density. Thus the vanishing integrals of \(g-1\) against them imply vanishing on all bounded tail tests by a monotone class. No ergodicity assumption is needed in (1)–(3) or in this pure-point consequence.

## 3. Explicit separations for Problems 3.1 and 3.3

For the setwise-but-not-TV example (3.1), one can take compact state space \(E=\{-1,1\}^{\mathbb Z}\). Let \(\beta\) be fair two-sided Bernoulli measure and R its left shift. The stationary process is \(Y_k=R^kU\) with \(U\sim\beta\). The initial law of U in \(X_k=R^kU\) is tilted by \(1+\varepsilon U_0\) for fixed \(0<\varepsilon<1\). At time n the density of the shifted path law relative to the stationary one, written in terms of its initial state u, is \(1+\varepsilon u_{-n}\), since the entire path is determined by its initial state and R preserves \(\beta\). The signed term tends weakly to zero for *every* measurable test by L¹ approximation by finitely many coordinates, which are independent of \(u_{-n}\) eventually. Yet TV is identically \(\varepsilon/2\). The stationary tail here recovers the whole initial state, since R is invertible. This example may also be coded on the compact Cantor subset of [0,1] by any enumeration of the two-sided bits and ternary digits 0 and 2; no restriction to cylinder tests is involved.

For the suggested weak-convergence coupling in 3.3, let the stationary limit Y have iid fair binary coordinates. Choose independent iid binary strings \(W_j\) of lengths \(L_j\to\infty\), and form X by putting two identical adjacent copies of each \(W_j\), in order. For any fixed window length k, all sufficiently late windows of length k use distinct underlying independent bits (equal copied coordinates are separated by \(L_j\)); hence their distributions are exactly fair iid. Thus \(S^n X\) converges weakly to Y on the compact binary product. Under any single coupling to Y, for the two paired positions \(i_j,i_j+L_j\) one has \(X_{i_j}=X_{i_j+L_j}\) surely and \(P(Y_{i_j}\ne Y_{i_j+L_j})=1/2\). Therefore the two coordinate mismatch probabilities sum to at least 1/2. They cannot both go to zero, ruling out \(d(S^n X,S^n Y)\to0\) even in probability, since a discrepancy at the first coordinate in a compatible metric on the compact binary product forces a fixed positive distance. This rules out the suggested coupling, not arbitrary other formulations of weak convergence.

## 4. Why independent oscillatory coordinates cannot separate setwise and TV here

The trivial-tail consequence of (3) already rules out every separation with iid stationary limit, independent input or not. For the specific independent input advertised in the Zeraoulia abstract one can also see exactly what happens by Hellinger affinities. For independent marginal laws \(\pi_j\) and iid target marginal \(\pi\), write \(a_j=\operatorname{Aff}(\pi_j,\pi)\). Affinities multiply on finite-coordinate blocks. The elementary inequalities \(1-\operatorname{Aff}\le\mathrm{TV}\le\sqrt{1-\operatorname{Aff}^2}\), and approximation of any full path event by finite-coordinate events under the sum of the two probability measures, show: if \(\sum_j(1-a_j)=\infty\), every shifted whole-path law is singular to the target; if the sum is finite, shifted whole-path laws converge in TV (the tail products tend to one). For independent densities \(1+\varepsilon\sin(2\pi m_j x)\) with positive integer \(m_j\) and fixed \(0<\varepsilon<1\), the affinities to uniform are all \(\int_0^1\sqrt{1+\varepsilon\sin(2\pi x)}\,dx<1\), so the first case applies. Taking a countable union of the target-null carriers witnesses the failure of whole-path setwise convergence simultaneously for every shift. A Riemann–Lebesgue argument on fixed finite windows does not settle the full path σ-algebra.
## Earlier synchronized-coupling obstruction

The [October 2026 We-Solve result](https://we-solve.github.io/contributions/two-process-coupling-characterization-of-weak-convergence/attempt-1/r1/) already refutes the synchronized Question 3.3. The distinct claims here are the alternative recentering, canonical setwise criterion and binary example for 3.1, rather than a first synchronized obstruction.
