# The tail obstruction to setwise asymptotic stationarity

Research manuscript, 18 December 2026. Independently checked within the project. [Thorisson, *Some Open Probability Problems*, §3, author preprint p.4](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=4) asks whether setwise convergence of shifted one-sided path laws to a stationary law implies total variation convergence (Problem 3.1), and, if not, for a coupling characterization (Problem 3.2). Published as [*Open problems in renewal, coupling and Palm theory*, Queueing Syst. 68 (2011), 313–319](https://doi.org/10.1007/s11134-011-9241-2). We give a negative example on a **two-point state space** and give a precise weighted exact-coupling criterion, with a canonical tail density. No corresponding claim on the separate weak-convergence Problem 3.3.

## 1. The canonical criterion

Let \(E\) be standard Borel, \((\Omega,\mathcal F)=(E^{\mathbb N_0},\mathcal B(E)^{\otimes\mathbb N_0})\), let \(S\) be the left shift, and set \(\mathcal T=\bigcap_{n\ge0}S^{-n}\mathcal F\), the remote future sigma field. Let \(\pi\) be a stationary probability and \(\mu\) any probability on this path space. Total variation distance of probabilities is \(\sup_A|\mu(A)-\pi(A)|\).

**Theorem.** \(\mu S^{-n}\to\pi\) setwise if and only if both of the following hold:
1. \(\mu|_{\mathcal T}\ll\pi|_{\mathcal T}\);
2. for \(h=d(\mu|_{\mathcal T})/d(\pi|_{\mathcal T})\), the tail density iterates \(U^{-n}h\) converge to \(1\) in \(\sigma(L^1(\pi,\mathcal T),L^\infty(\pi,\mathcal T))\), where \(U f=f\circ S\) is the invertible isometry on the tail.

Whenever (1) holds, whether or not (2) does, there is an exact coupling of the law \(\mu\) to the canonical tilt \(\lambda=h\pi\), and
\[
\big\|\mu S^{-n}-(U^{-n}h)\pi\big\|_{\rm TV}\longrightarrow0,\qquad
\lim_n\big\|\mu S^{-n}-\pi\big\|_{\rm TV}=\tfrac12\|h-1\|_{L^1(\pi)} .
\tag{1}
\]
In particular, **every** initial path law, not just a Markov or independent one, upgrades from setwise to total variation convergence when the stationary limit has trivial remote tail; this covers independent stationary limits.

*Proof.* If setwise convergence holds and \(A\in\mathcal T\) is \(\pi\)-null, choose \(A_n\in\mathcal F\) with \(A=S^{-n}A_n\); \(\pi(A_n)=0\) by stationarity. The fixed set \(\bigcup_n A_n\) is \(\pi\)-null but its measure under \(\mu S^{-n}\) is at least \(\mu(A)\). Thus \(\mu(A)=0\), giving (1) of the criterion. This implication is part of the classical asymptotic-domination framework of [Gray–Kieffer (1980)](https://doi.org/10.1214/aop/1176994624); see explicitly Gray's [*Probability, Random Processes, and Ergodic Properties*, Cor. 6.3.3–4](https://ee.stanford.edu/~gray/arp.pdf#page=144). Only the assembled setwise criterion and coupling conclusion are at issue here.

On the full one-sided path space \(S\) is surjective. Thus pullback on sets is injective, so \(S^{-1}\mathcal T=\mathcal T\): if \(A\) is in every \(S^{-n-1}\mathcal F\), its \(S\)-preimage representative is unique and belongs to every \(S^{-n}\mathcal F\). Hence \(U\) is invertible on the tail \(L^1(\pi)\), preserving its norm and integrals, and its inverse preserves tails and positivity. For any \(A\in\mathcal F\), invariance of \(\pi\) gives
\[
\int_{S^{-n}A}h\,d\pi=\int_A U^{-n}h\,d\pi .
\tag{2}
\]
The two measures \(\mu\) and \(h\pi\) coincide on \(\mathcal T\), so Thorisson's own [Theorem 3.1(a), author preprint p.3](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=3) gives exact **distributional** coupling and vanishing tail-shift TV. The ordinary exact coupling also holds on the present standard Borel path space, by conditioning each full path on its shifted path and coupling time as in the stronger nondistributional version of [Thorisson, *Coupling, Stationarity and Regeneration*, Ch.4 §§6 and 9, Theorems 6.1 and 9.4](https://doi.org/10.1007/978-1-4612-1236-2). Alternatively, TV alone follows by reverse martingale convergence for the two densities with respect to \((\mu+h\pi)/2\) on the decreasing fields \(S^{-n}\mathcal F\). The general equality between the limiting shifted total variation and the total variation of the tail restrictions is already Thorisson’s book, Ch. 4, §9.4, Theorem 9.3. Here combining the preceding statements with (2) gives (1), since \(\|U^{-n}h-1\|_1=\|h-1\|_1\). Finally the iterated densities are tail measurable, so testing against an arbitrary bounded \(\mathcal F\)-function is equivalent to testing against its \(\pi\)-conditional expectation on \(\mathcal T\). This proves the equivalence.

## 2. Two-process formulation with a canonical change of measure

Equivalently, setwise convergence holds if and only if there exists a joint law \(Q\) for paths \(X,Y\) and a nonnegative variable \(H\) measurable in the remote tail of \(Y\), with \(E_QH=1\), such that:
* \(Y\) has stationary law \(\pi\) under \(Q\), and \(X\) has the prescribed nonstationary law \(\mu\) under \(dP=H\,dQ\);
* \(X,Y\) agree from a finite common time onward \(P\)-a.s.;
* \(E_Q[(H-1)f(S^nY)]\to0\) for each fixed bounded remote-tail test \(f\) on stationary path space.

The stationary process is not required to stay stationary under the changed law \(P\). The weight is uniquely \(H=h(Y)\) up to \(Q\)-null sets: eventual equality implies equality on \(\mathcal T\), so the \(P\)-law of \(Y\) on that field must be \(\mu|_{\mathcal T}\). For sufficiency, eventual equality makes shifted laws of \(X,Y\) arbitrarily close in TV under \(P\), and (2) and the last condition give setwise convergence by tail projection. For necessity, exact-couple \(\mu,h\pi\) under \(P\). Disintegrate \(X\) given \(Y\), and use the same kernel with \(Y\) drawn under \(\pi\) instead of \(h\pi\), making a joint law \(Q\) on just the two paths. On \(h=0\) the kernel can be chosen as \(X=Y\), so eventual equality can even be arranged \(Q\)-a.s. Setting \(H=h(Y)\) gives back the prescribed \(P\) and verifies the last condition by (2). This is a weighted exact coupling, not ordinary exact coupling to the unweighted stationary law.

## 3. A binary counterexample

Take \(Y=(Y_j)_{j\in\mathbb Z}\) with the stationary binary Rudin–Shapiro subshift law and let \(\pi\) be its restriction to \(j\ge0\). We use only the established facts that its sign output \(Y_j\) is balanced, \(E[Y_iY_j]=\mathbf1_{\{i=j\}}\), and the binary word complexity is polynomial, so entropy is zero. These are classical Rudin–Shapiro properties; for the exact binary sequence, its zero entropy and \(\delta_0\) autocorrelation see [Baake–Grimm, *A Comment on the Relation between Diffraction and Entropy*, Entropy 14 (2012), §3](https://www.mdpi.com/1099-4300/14/5/856), and their [*Homometric point sets and inverse problems*, §3.2](https://oro.open.ac.uk/14992/1/hps.pdf#page=5) for the stationary construction by the primitive substitution. Unique ergodicity identifies those autocorrelations with stationary expectations.

Let \(\mu\) be the law of the one-sided path under conditioning \(Y_0=1\), namely \((1+Y_0)\pi\). For every bounded Borel test \(f\) on the one-sided path, stationarity on the two-sided path gives
\[
 \int f\,d(\mu S^{-n}-\pi)
  = E\!\left[Y_{-n} f(Y_0,Y_1,\dots)\right] \longrightarrow0.
\]
Indeed \((Y_{-n})_{n\ge0}\) is an orthonormal family in \(L^2\), so Bessel bounds the sum of squared inner products. This is convergence of the full shifted path laws on every fixed Borel event, not only cylindrical convergence.

The one-sided \(Y_0\) is nevertheless remote-tail measurable up to a null set. To verify it, put \(b_k=\mathsf H(Y_0\mid Y_1,\ldots,Y_k)\). Stationarity and the entropy chain rule, in reverse order, give \(\mathsf H(Y_0,\ldots,Y_{n-1})=\sum_{k=0}^{n-1}b_k\). Polynomial word complexity makes the average tend to zero. The decreasing \(b_k\) therefore tend to zero; conditional probabilities given the entire future have entropy zero by martingale convergence and boundedness of binary entropy. Thus \(Y_j\) is a measurable function of \((Y_{j+1},Y_{j+2},\ldots)\) a.s. for each \(j\). Induct down from \(j=n-1\) to \(0\) to see that \(Y_0\) is measurable with respect to every \(S^{-n}\mathcal F\) modulo \(\pi\). Taking the limsup of corresponding versions of the event \(Y_0=1\) makes a single representative in the raw intersection \(\mathcal T\). Thus \(h=1+Y_0\) is the tail density up to \(\pi\)-null sets. In fact (2) now gives the precise distance \(\|\mu S^{-n}-\pi\|_{\rm TV}=1/2\) for **every** \(n\).

**Priority and scope.** The author explicitly anticipated the negative answer in 2011. A March 2026 [SSRN abstract, Zeraoulia 6361341](https://ssrn.com/abstract=6361341) also claims an explicit negative via independent coordinates with oscillatory densities. It is a distinct claimed construction, not the binary result or the general criterion above. In particular, if its limit is the i.i.d. law suggested by the abstract, the full-path setwise and nonvanishing-TV assertions cannot coexist by the trivial-tail implication proved above. We do not rely on this claim and did not obtain the full text. Searches for the exact §3.2 setwise criterion located the older asymptotic-domination and exact-coupling ingredients cited above, but no statement of this weighted characterization or the binary construction. The exact-coupling shifts question §2.1 was answered by [James T. Murphy III](https://arxiv.org/abs/1706.06968), and the specific unweighted path-metric proposal in §3.3 has a [separate prior counterexample](https://we-solve.github.io/contributions/two-process-coupling-characterization-of-weak-convergence/attempt-1/r1/).
