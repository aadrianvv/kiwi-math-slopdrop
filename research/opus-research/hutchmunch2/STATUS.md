# Hutchcroft–Münch conjecture, second attempt: status

**AI-generated research draft. Not peer reviewed. Verdict on the source question: PARTIAL.** The statement for every vertex is open. The statement for an average vertex is proved in [PROOF.md](PROOF.md).

**Source question.** [Hutchcroft and Münch, Conjecture 5.1](https://arxiv.org/abs/2512.03968v1): for graphs with degrees at most $D$ and nonnegative Ollivier–Ricci curvature, $|B(x,r)|\le r^{C_D}$ and $\mathbb E_xd(X_0,X_n)^2\le C_Dn$ for every $x$. Checked in the source. The diffusive bound is equivalent to volume doubling with a constant depending on $D$.

**Literature, checked 22 December 2026.**

* Polynomial volume bound: proved in [2612.08697](https://arxiv.org/abs/2612.08697) and [2612.15157](https://arxiv.org/abs/2612.15157).
* Doubling is stated as open in 2612.08697 and [2612.13096](https://arxiv.org/abs/2612.13096). Known cases: triangle-free, and finitely many triangles with a constant depending also on their diameter ([2612.20944](https://arxiv.org/abs/2612.20944)); transitive ([2512.03968v2](https://arxiv.org/abs/2512.03968v2), Corollary 4.9). Unreviewed notes in this repository add maximum degree four and some classes with sparse or special triangles ([list](../../hutchcroft-munch/README.md)).
* For Bakry–Émery curvature $CD(0,\infty)$ of the unnormalized Laplacian the question is answered affirmatively by [Guo, Huang and Huang](https://arxiv.org/abs/2607.15522). So only the Ollivier version is open.

**Proved here** (for all bounded-degree graphs of nonnegative Ollivier curvature, triangles included):

* Finite graphs: the vertex average of $\mathbb E_xd(X_0,X_n)^k$ is at most $C(D,k)n^{k/2}$, and all powers of the logarithmic doubling ratio have bounded averages at every scale. The same holds along suitable balls in infinite graphs and for unimodular random graphs.
* Transitive graphs: $\mathbb E_xd(X_0,X_n)^2\le94\,dn$ and doubling constant $e^{Cd^2}$, by a direct argument. Quasi-transitive graphs are covered too.
* Within distance $C\sqrt n(\log n)^{3/2}$ of every vertex there is one with $\mathbb E_yd(X_0,X_n)\le C\sqrt n$.

## Why the average does not give every vertex

1. **Localization is circular.** Summing the exchange over $W\subset B(o,CR)$ requires a neighborhood of $W$ at scale $\sqrt n\sim R$ to have volume comparable to $W$. That is doubling near $o$. Only the known polynomial bound is available, and it costs the factor $(\log n)^{3/2}$ in the distance.
2. **The remaining scenario.** If the conjecture fails, there are balls of radius $K\ell$, $K\to\infty$, on which the volume grows like $e^{r/\ell}$ while the geometry at scale $\ell$ is unremarkable. The walk on $\mathbb Z$ with drift $1/\ell$ has this behavior and satisfies every analytic estimate used in the proof. Known polynomial growth forces only $K\le C\log(K\ell)$.
3. **What has to be excluded.** In an unweighted graph, growth of this kind must come from a density of order $1/\ell$ of places where more shortest paths leave than enter. The following is heuristic. Take $u$ 1-Lipschitz with $\Delta u$ equal to the drift in the ball, and follow the chain of transported edges starting at an edge where $du$ is close to its maximum. Then $du$ is a martingale along the chain, so it stays close to one until exit with high probability, and the chain sees only neighborhoods that also occur in a limit graph carrying a harmonic 1-Lipschitz function with slope exactly one on all transported edges. If one could choose an antisymmetric edge function $\omega$, determined by neighborhoods of radius $T(D)$, with zero divergence in every such limit graph and following $u$ up to bounded error, the additive functional $\sum\omega(X_s,X_{s+1})$ would be a martingale and the drift would be impossible.
4. **The unproved step.** The existence of such a local $\omega$ is not established. The function $du$ itself is divergence free in the limit but is not determined locally. Integer-valued divergence-free choices exist by total unimodularity, but they are not local. The indicator of the slope-one edges is local, but no proof was found that its divergence vanishes or is the divergence of a bounded local flow. Limit graphs may be aperiodic, for instance irregular stackings of lattice layers, so periodicity cannot be assumed.

## Dead ends of this attempt

* **Discrete Bishop–Gromov with a horizontal loss term.** For $f=d(o,\cdot)$ and $U$ closed under parents, $\sigma_U(v)=\Delta(f-\mathbf 1_{U^c})(v)$ is nonincreasing along outward edges in $U$ even with triangles. The recursion of the [triangle-free proof](../../hutchcroft-munch/pointwise-diffusion.md) then goes through except for an extra loss $H_j$ at edges inside layer $j$ that leave $U$. No bound $\sum_{j\le2r}H_j\le C\pi(B(o,r))/r$ was found. The [staircase](../../hutchcroft-munch/trees/seam.md) has $\sum H_j$ of order $L$ on its bad set, against the required order one. On the integers with generators $\pm1,\pm2$, $\Delta f=\pm\frac14$ away from the root on sets of density $\frac12$, so $\{\Delta f>0\}$ is not small and the recursion must see cancellation between neighboring vertices.
* **Li–Yau or Harnack.** Zhou's log-Harnack inequality gives doubling from diffusion, not the reverse. The Li–Yau argument of Guo, Huang and Huang uses the quadratic form $\Gamma_2$ at a point. No substitute under a transport condition was found, and the drift example shows that one must use equal conductances.
* **Counterexample search.** No new systematic search was run. The averaged theorem restricts a counterexample: within any finite graph of the class, bad vertices at a given scale form a set of small density.

## Files

[PROOF.md](PROOF.md), and `check.py` (numerical sanity checks, command and expected output in PROOF.md).
