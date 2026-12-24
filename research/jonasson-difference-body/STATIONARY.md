# A stationary counterexample for the all-laws percolation assertion

Research draft. Proposed proof, pending independent review. Companion to [the strong difference-body counterexamples](PROOF.md); $DA=A-A$.

[Jonasson's Theorem 1.3, pp. 627–628](https://projecteuclid.org/journals/annals-of-probability/volume-29/issue-2/Optimization-of-Shape-In-Continuum-Percolation/10.1214/aop/1008956687.pdf#page=5) includes a comparison uniform over all point-process laws. Its higher-dimensional simplex side fails too. In fact a **single stationary simple point process of positive intensity** defeats all equal-volume simplices simultaneously in probability. This does not address the Poisson or full affine-invariance restrictions, and no ergodicity is asserted. In particular it is distinct from the [Roy–Tanemura (2002)](https://doi.org/10.1239/aap/1019160949) Poisson critical-intensity comparison for regular polytopes in dimension three.

Let $n\ge3$. For $K=K_d$ in (2) of the companion, identified by a Euclidean motion with a body in $\mathbb R^n$, write $h$ for the number of vertices of $DK$. Set
$$
 \lambda=\big(2\binom{2n}{n}|K|\big)^{-1}.
$$
There is such a process $X$ of intensity $\lambda$ for which the probability that the union of closed grains $x+A$ over $x\in X$ has an unbounded connected component is 1 for $A=K$ and at most $1-1/(2h)$ for **every** simplex $A=T$ with $|T|=|K|$.

Choose $\alpha<1$ so close to 1 that $\alpha^{-n}<R_n(d)$ in (1) of the companion. First draw $v$ uniformly from the vertices of $\alpha DK$. The basic idea is to use the chain $\mathbb Z v$. Its $K$-translates overlap successively since $v\in\operatorname{int} DK$ (indeed if $v=\alpha(p-q)$ take convex combinations of $p,q\in K$ with the same interior point). Every candidate $DT$ misses at least one vertex of $\alpha DK$, or the simplex $\alpha^{-1}T$ would contradict the definition of $R_n(d)$. If $v$ is missed, no nonzero integer multiple of $v$ belongs to $DT$ by convexity and central symmetry.

Here is a thickening to a stationary lattice process with the claimed uniform gap. In the Euclidean space $v^\perp$ of dimension $n-1\ge2$ choose a Haar random unimodular lattice scaled to covolume $c=1/(\lambda\|v\|_2)$, and denote it by $\Lambda$. Given $\Lambda$, take a uniformly random homomorphism $\theta:\Lambda\to\mathbb R/\mathbb Z$, i.e. independent uniform phases on any basis; the law is basis-independent by torus Haar invariance. Form the full lattice
$$
 \Gamma=\{y+t v:y\in\Lambda,\ t\bmod 1=\theta(y)\}.
$$
It has covolume $c\|v\|_2=1/\lambda$. Translate by a uniform random element of $\mathbb R^n/\Gamma$ to form $X$, identifying the ambient direction space with $\mathbb R^n$. Conditional on $\Gamma$ this is a stationary simple point process of intensity $\lambda$ by integration over a fundamental domain.

For every $y\ne0$ in $\Lambda$, the phase $\theta(y)$ is uniform since a nontrivial integer linear combination of independent uniform circle variables is uniform. Thus, conditional on $v$, the expected number of points of $\Gamma\setminus\mathbb Z v$ in $DT$ equals
$$
 \mathbb E_\Lambda\sum_{y\in\Lambda\setminus\{0\}}
   \int_{\mathbb R}1_{DT}(y+t v)\,dt
 = c^{-1}\int_{v^\perp}\int_{\mathbb R}1_{DT}(y+t v)\,dt\,dy
 =\lambda|DT|=\tfrac12.
$$
The expectation uses [Siegel's mean value theorem](https://doi.org/10.2307/1969027) in the transverse space (see also [Fairchild–Han, p. 1](https://arxiv.org/pdf/2310.03459#page=1)); the integrand is bounded, measurable and compactly supported. For any missed $v$, conditional probability at least $1/2$ therefore remains that no nonzero lattice vector is in $DT$. Then all $T$-translates are pairwise disjoint and locally finite, so none of their connected components is unbounded. The $K$-chains percolate for every realization. Averaging over $v$ proves the claim.
