# Harmonic exit-radius uniqueness: the Barton–Ward conjecture

Research draft, December 18, 2026.

Let \(D_1,D_2\subset\mathbb R^d\), \(d\ge2\), be bounded connected open sets containing \(0\). Say they are **radially nested as a pair** if, for each \(r>0\), the two subsets \(D_1\cap\partial B(0,r)\) and \(D_2\cap\partial B(0,r)\) are comparable by inclusion; which way they are nested may depend arbitrarily on \(r\). Let \(h_D(r)\) be the distribution function of \(|B_{\tau_D}|\) for Brownian motion started at 0 and first exit from \(D\).

**Theorem.** For a radially nested pair, \(h_{D_1}=h_{D_2}\) if and only if \(D_1\mathbin{\triangle}D_2\) is Brownian-polar. In the plane this is equivalently equality up to a set of zero logarithmic capacity. In particular the assertion holds for **every** pair of bounded symmetric planar domains in Barton–Ward's sense, including multiply and infinitely connected ones.

This proves [Barton–Ward, *A new class of harmonic measure distribution functions*, J. Geom. Anal. 24 (2014), 2035–2071, Conjecture 6.1 (author's journal PDF p.16)](https://aeb019.hosted.uark.edu/docs/barton-ward-2014-hmdf.pdf#page=16), [DOI 10.1007/s12220-013-9408-7](https://doi.org/10.1007/s12220-013-9408-7), first posed in [arXiv:1204.1635, 2012, §6](https://arxiv.org/pdf/1204.1635#page=24). Their Lemma 6.2 uses monotonicity of harmonic measure for finitely many deleted concentric arcs; their Theorem 6.5 proves the simply connected case by normalized Riemann maps. Neither hypothesis is imposed here. The newer papers [Green–Arunmaran–Ward, 2025, DOI 10.1098/rspa.2024.0392](https://doi.org/10.1098/rspa.2024.0392) and [Markowsky–McDonald, arXiv:2412.05764](https://arxiv.org/abs/2412.05764) concern explicit distributions or realization, not uniqueness for radially nested pairs. Reflection symmetry alone, without the circular-arc condition, is not the hypothesis. This concerns the exit-location radius \(h\), not Stephenson’s distinct maximum-before-exit function \(g\).

## 1. A common Brownian path and two disjoint radius sets

Set
\[
 A=\{|z|:z\in D_2\setminus D_1\},\qquad
 C=\{|z|:z\in D_1\setminus D_2\}.
\]
They are disjoint by radial nesting. They are Borel: \(D_2\setminus D_1\) is the intersection of the open \(D_2\) with the closed \(D_1^c\), hence sigma-compact, and the norm is continuous; similarly for the other difference.

Run both exit times \(\tau_i=\inf\{t:B_t\notin D_i\}\) on the same Brownian trajectory \(B\), and write \(R_i=|B_{\tau_i}|\). On \(\{\tau_1<\tau_2\}\), the first exit point lies in \(D_2\setminus D_1\), so \(R_1\in A\). On \(\{\tau_2<\tau_1\}\) one has \(R_2\in C\), hence \(R_2\notin A\). If the exits are simultaneous, their radius is equal. Thus, path by path,
\[
                  {\bf1}_{R_1\in A}\ge {\bf1}_{R_2\in A}. \tag{1}
\]
The reverse-label version with \(C\) is \({\bf1}_{R_2\in C}\ge{\bf1}_{R_1\in C}\). Equal distribution functions, whether taken with open or closed balls, mean that \(R_1,R_2\) have the same law \(\rho\). Consequently both inequalities are equalities almost surely.

Suppose \(\mathbb P(\tau_1<\tau_2)>0\). On that event \(R_1\in A\), so (1) implies \(R_2\in A\) almost surely. By the strong Markov property at \(\tau_1\),
\[
 0=\mathbb P(\tau_1<\tau_2,\ R_2\notin A)
   =\mathbb E\bigl[{\bf1}_{\tau_1<\tau_2}\,u_2(B_{\tau_1})\bigr],
 \qquad
 u_2(x)=\mathbb P_x\bigl(|B_{\tau_{D_2}}|\notin A\bigr).
 \tag{2}
\]
The exit radius in \(u_2\) is still measured from \(0\), not from \(x\). The event \(\{\tau_1<\tau_2\}\) is known at time \(\tau_1\), and on it \(B_{\tau_1}\) lies inside \(D_2\). The bounded function \(u_2\) is nonnegative and harmonic in \(D_2\) by the exit-ball mean-value property, without assuming boundary regularity. If \(u_2(0)>0\), it is strictly positive at every point of the connected \(D_2\), contradicting (2). Thus \(\rho(A)=1\). By the same reasoning, \(\mathbb P(\tau_2<\tau_1)>0\) forces \(\rho(C)=1\). Since \(A\) and \(C\) are disjoint, the two strict exit orders cannot both have positive probability.

On the other hand, the bounded stopping locations and the martingale \(|B_t|^2-dt\) give
\[
                   d\,\mathbb E\tau_i=\mathbb E R_i^2.
\]
To justify it, stop at \(t\wedge\tau_i\), use boundedness of the stopped locations by a ball containing \(\overline D_i\), and pass to the limit by dominated and monotone convergence on the two sides. In particular both exit times are integrable. Equality of the radius laws yields equality of the mean exit times. Since at most one strict order has positive probability, \(\tau_1=\tau_2\) almost surely.

## 2. Capacity and the original geometric hypothesis

Brownian motion starting at \(0\) cannot hit \(D_2\setminus D_1\) before \(\tau_2\), since such a hit would imply \(\tau_1<\tau_2\). It likewise cannot hit the reverse difference before \(\tau_1\). We recall why this proves polarity, even when these sets are not compact. A sigma-compact subset \(E\) of a connected domain \(D\), disjoint from the start, that is not polar contains a nonpolar compact subset \(K\). By countable subadditivity of polarity, one can take a nonpolar compact portion \(K_0\) in a closed ball whose larger concentric ball is contained in \(D\). By the standard Brownian polarity criterion it can be hit with positive probability in the larger ball from some point of that ball outside \(K_0\). One way to see the locality of this implication is to take a positive-probability unrestricted hit of \(K_0\) and, by path continuity just before the first hit, choose a deterministic rational time at which the path lies inside the larger ball and thereafter hits \(K_0\) before leaving that ball. The Markov property gives a starting point with positive killed hitting probability. In a neighborhood of that point the probability remains bounded away from zero by interior harmonicity. Brownian motion from the original start has positive probability to reach the neighborhood before leaving \(D\), by following a thin tube along a compact polygonal path in \(D\). It either hits \(K_0\) already or then hits it with positive conditional probability. This is a contradiction. The equivalence of compact Brownian-polar sets with zero logarithmic capacity for \(d=2\) and zero Newtonian capacity for \(d\ge3\) is the classical [Kakutani criterion, Mörters–Peres, *Brownian Motion*, Theorem 8.20](https://www.mi.uni-koeln.de/~moerters/book/book.pdf#page=244); the sigma-compact conclusion follows by countable unions. Conversely, if the differences are polar, a common Brownian path cannot hit them, so unequal exit times would be impossible and the exit-radius laws agree.

In [Barton–Ward Definition 2.3 (arXiv p.8–9)](https://arxiv.org/pdf/1204.1635#page=8), each circular complement is either empty or closed connected, contains the positive real point on the corresponding circle, and is invariant under reflection in the real axis. A nonempty proper such set cannot contain the negative real point: a connected circular set containing both antipodes contains one semicircle, and its reflection supplies the other. Without the negative point the argument coordinate in \((-\pi,\pi)\) represents the complement as a closed interval symmetric about \(0\). Thus these complements are arcs centered on the positive ray, allowing singleton, empty and whole-circle cases. At every radius any two such arcs are nested; taking complements proves the required radial nesting of domain sections. The theorem therefore gives exactly their claimed uniqueness modulo zero harmonic capacity. No regularity, simple connectivity, or finite number of boundary components was used.

The boundedness may alternatively be replaced by \(\mathbb E\tau_{D_1},\mathbb E\tau_{D_2}<\infty\) for the common starting point: under this condition the stopped Brownian martingale converges in \(L^2\) by the isometry and \(E(\tau_i-t)_+\to0\), giving the same second-moment identity. This does not cover the unbounded exterior-disk nonuniqueness example recorded in their §6.
