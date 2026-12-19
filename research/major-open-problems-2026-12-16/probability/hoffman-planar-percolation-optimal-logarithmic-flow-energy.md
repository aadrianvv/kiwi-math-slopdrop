# The critical weak-energy flow on a supercritical percolation cluster

Research proof, 19 December 2026. Independently checked within the project; not externally refereed. **Hoffman’s 2000 Conjecture 1.1 is true.** For every \(p>1/2\), the infinite bond-percolation cluster of \(\mathbb Z^2\) supports a unit flow with finite energy for every gauge \(H_{2,\alpha}(u)=u^2/[\log(1+u^{-1})]^\alpha\) with \(\alpha>1\). No positive-strength flow has finite \(H_{2,\alpha}\)-energy for \(0\le\alpha\le1\). The same random unit flow works simultaneously for the entire allowable class. This is a separate question from the exponential-intersection-tail converse, which Hoffman already answered negatively.

**Exact source and previous scope.** Hoffman, [*Energy of flows on \(\mathbb Z^2\) percolation clusters*, Random Structures Algorithms 16 (2000), 143–155](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291098-2418%28200003%2916%3A2%3C143%3A%3AAID-RSA2%3E3.0.CO%3B2-U), [author PDF printed p. 3](https://sites.math.washington.edu/~hoffman/publications/eit.pdf#page=3), proves the planar result for \(\alpha>2\) in Theorem 1.2 and states the \(\alpha>1\) version as Conjecture 1.1. His different Theorem 1.3 answers the EIT converse. [Hoffman–Mossel, *Energy of Flows on Percolation Clusters*, Theorem 1.2 and the discussion immediately following it](https://www.stat.berkeley.edu/~mossel/publications/energy.pdf#page=4), already prove the sharp logarithmic threshold and a broader monotone-gauge theorem (with their integral and concavity hypotheses) in \(d\ge3\), explicitly not covering \(d=2\). The proof below routes a radial input current through random chemical geodesics and uses spatially averaged congestion; it does not use or imply exponential intersection tails.

### 1. Statement

Fix \(d\ge2\) and \(p>p_c(\mathbb Z^d)\), and let \(C_\infty\) be the almost surely unique infinite open cluster. Orient each lattice edge in its positive coordinate direction, and identify a current with its real value in this orientation (the value in the reversed orientation is its negative). A unit flow to infinity has divergence 1 at its source and 0 elsewhere. A positive-strength flow may be written in the nonnegative directed-edge convention by keeping the positive part of its current in each orientation.

Put \(q_d=d/(d-1)\). Almost surely \(C_\infty\) carries a unit flow \(F\) with
\[
 \#\{e:|F(e)|>u\}\ \le\ C(\omega) u^{-q_d}\qquad(u>0).
 \tag{1}
\]
In particular, this one flow has finite \(\sum_e H(|F(e)|)\) simultaneously for every finite nonnegative nondecreasing gauge \(H\) with \(H(0)=0\) satisfying
\[
 {\cal I}_d(H):=\int_0^1 H(u)u^{-q_d-1}\,du<\infty .
 \tag{2}
\]
For convex such \(H\), (2) is also necessary for any positive-strength flow, even on the full lattice. The source may be any prescribed member of \(C_\infty\) by adding current along a finite open path; (1) is unaffected except for its finite random constant.

### 2. Random routing and its exact divergence

Write \(x^*\) for a nearest point of \(C_\infty\) to \(x\) in \(\ell_1\) distance, breaking ties lexicographically by displacement. For each oriented lattice edge \(a=(x,y)\), choose a shortest open path \(\gamma_a\) from \(x^*\) to \(y^*\), with lexicographic tie-breaking on the sequence of oriented steps. It is empty when the two projections agree. Both selections are measurable and commute with lattice translations. If \(p=1\), the assertions are immediate with identity routing; henceforth \(p<1\).

The two inputs are [Garet–Marchand, *Moderate deviations for the chemical distance in Bernoulli percolation*, §2, equation (9) and Lemma 2.3(12)](https://arxiv.org/pdf/0907.0698#page=3). Equation (9) says the probability that \(C_\infty\) misses a radius-\(r\) box is at most \(A e^{-Br}\), so \(\|x^*-x\|_1\) has an exponential tail, uniformly in \(x\). Their \(D^*(x,y)\) uses precisely the nearest \(\ell_1\) projections (ties fixed deterministically). [Lemma 2.3(12), p.4](https://arxiv.org/pdf/0907.0698#page=4) bounds \(\mathbb P(D^*(x,y)>t)\) by \(A'e^{-B't}\) for every \(t\ge\rho^*\|y-x\|_1\). For neighboring inputs \(\|y-x\|_1=1\), the lower threshold is the fixed constant \(\rho^*\), absorbed into the constants for smaller \(t\). Hence for any target edge \(b\),
\[
 \mathbb P(b\in \gamma_a)\le C e^{-c\,\mathrm{dist}_1(x,b)}.
 \tag{3}
\]
Indeed hitting \(b\) requires either a large projection distance from \(x\) or a long \(\gamma_a\), because the farthest point visited is within \(\|x^*-x\|_1+|\gamma_a|\) of \(x\). This estimate is for short original input edges, not just separated endpoints or a conditional directional limit.

Let \(N_b=\#\{a:b\in\gamma_a\}\). Summing (3) over anchors \(x\) farther than \(r\) from \(b\) gives probability \(O(e^{-c' r})\) that any such input contributes. Otherwise \(N_b\le C(1+r)^d\), so \(N_b\) has moments of every order uniformly in \(b\) (and is identically zero at closed edges). Also every fiber \(\{x:x^*=z\}\) is finite almost surely: \(\mathbb P(x^*=z)\le C e^{-c\|x-z\|_1}\) and sum over \(x\), then take a countable union over \(z\). Thus on one probability-one event, every target edge has finitely many contributing paths and every fiber is finite.

For a deterministic input current \(f\), put \(F(b)=\sum_a f(a)\epsilon(a,b)\), where the incidence \(\epsilon(a,b)\) is \(+1\) or \(-1\) according to the traversal orientation and zero off \(\gamma_a\). The sum at each \(b\) is finite, regardless of integrability of \(f\). At any vertex \(z\), only finitely many input paths meet its incident edges. Internal path contributions cancel, and the finite fibers justify the identity
\[
 \operatorname{div}F(z)
 =\sum_{a=(x,y)} f(a)(\mathbf 1_{\{x^*=z\}}-\mathbf 1_{\{y^*=z\}})
 =\sum_{x:x^*=z}\operatorname{div}f(x).
 \tag{4}
\]
Empty routes cause zero on both sides of their contribution. In particular a unit flow from \(0\) routes to a unit flow from \(0^*\).

### 3. Critical weak bound and all gauges

Use as \(f\) the flux of the Euclidean vector field \(z/(\sigma_{d-1}|z|^d)\) across the faces of the unit cubes centered at lattice vertices, where \(\sigma_{d-1}\) is the surface area of the Euclidean unit sphere. The divergence theorem (remove a small ball about zero for the central cube) gives divergence \(\mathbf 1_{\{0\}}\), and
\[
 |f(a)|\le C_d(1+\|x\|_1)^{1-d}\qquad(a=(x,y)).
\]
For an edge \(b=(z,z+e_i)\), (3) and summation over \(b\) show by Borel–Cantelli that only finitely many \(b\) have a contributing anchor \(x\) with \(\|x-z\|_1>\|z\|_1/2\) (the distance to the edge differs by at most 1). For all other \(b\),
\[
 |F(b)|\le C_d (1+\|z\|_1)^{1-d} N_b.                  \tag{5}
\]
The finitely many exceptional currents are finite by §2.

Choose a fixed \(s>q_d\). The field \(W_z=\sum_{i=1}^d N_{(z,z+e_i)}^s\) is a translation-covariant function of the iid bond configuration, hence stationary ergodic and integrable. The spatial pointwise ergodic theorem on lattice boxes gives, on one probability-one event,
\[
 \sum_{\|z\|_1\le r} W_z\le C_s(\omega)(1+r)^d\quad(r\ge1)
 \tag{6}
\]
by containment in the corresponding centered lattice cube and boundedness of the cube averages. For \(0<u\le1\), let \(R=u^{-1/(d-1)}\). At most \(O(R^d)\) edges have anchor \(\|z\|_1\le R\). For nonexceptional \(b\) with \(2^jR<\|z\|_1\le 2^{j+1}R\), (5) and (6) bound the number with \(|F(b)|>u\) by
\[
 C_s(\omega)\frac{(2^{j+1}R)^d}{u^s (2^jR)^{(d-1)s}}
 \le C'_s(\omega)u^{-q_d}2^{-j((d-1)s-d)} .
\]
Summing the geometric series and adding the finitely many exceptions gives (1) for \(u\le1\). There are thus finitely many edges above 1 and each current is finite; enlarging the constant gives (1) also for \(u>1\). This construction of \(F\) and its probability-one event do not depend on \(H\).

For each \(j\ge0\), the currents of absolute value in \((2^{-j-1},2^{-j}]\) contribute at most \(C(\omega)2^{(j+1)q_d}H(2^{-j})\). Summing is finite by (2): for \(j\ge1\), the integral over \([2^{-j},2^{-j+1}]\) is at least a constant times \(2^{jq_d}H(2^{-j})\). The \(j=0\) term and the finitely many currents above 1 have finite cost, even if \(H\) is flat near zero or grows arbitrarily fast at infinity. This is simultaneous and requires no doubling hypothesis.

For necessity when \(H\) is convex, let the source lie inside the large centered lattice boxes of integer radii \(r\) in \(\ell_\infty\). The outward crossing edges for different radii are disjoint, and the complete \(r\)-th lattice cut has \(M_r=2d(2r+1)^{d-1}\) edges. Pad missing edges by zero. A flow of strength \(a>0\) has signed outward sum \(a\), so its absolute sum across the cut is at least \(a\). Jensen gives energy at least \(M_r H(a/M_r)\) on that cut. The sum of these lower bounds diverges exactly when (2) does: \(M_r\asymp r^{d-1}\), and monotonicity of \(H\) compares the sum with \(\int_1^\infty r^{d-1}H(c r^{1-d})\,dr\) for the corresponding fixed positive constants \(c\); substitution \(u=c r^{1-d}\) tests (2) independently of such constants. This also applies without normalizing the given flow’s strength. The function \(H_{2,\alpha}(u)\) is convex for \(\alpha\ge0\): if \(L(u)=\log(1+1/u)\), the only potentially negative second derivative term is combined with the first derivative terms using \(-4uL'(u)-u^2 L''(u)=(2u+3)/(1+u)^2>0\). Its integral (2) near zero is comparable to \(\int_0^c du/[u(\log(1/u))^\alpha]\), finite exactly for \(\alpha>1\).

The detour argument also gives a general annealed transfer if desired: for any convex doubling gauge \(H\), conditional finite Jensen gives \(H(|F(b)|)\le C N_b^{\kappa-1}\sum_{a:b\in\gamma_a}H(|f(a)|)\) for some \(\kappa\) (take the right side zero if \(N_b=0\)). The expectation of each coefficient is exponentially small in \(\operatorname{dist}_1(x,b)\) by Cauchy–Schwarz, (3), and the uniform moments of \(N_b\). Therefore \(\mathbb E\sum_b H(|F(b)|)\le C_H\sum_a H(|f(a)|)\) for arbitrary deterministic input \(f\). The weak endpoint and the existence theorem above do not require this auxiliary doubling bound.
