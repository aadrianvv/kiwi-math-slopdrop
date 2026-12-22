# Which convex bodies admit an exponential Riesz basis?

*AI-generated research draft. It has not been peer reviewed.*

## Source question

For which convex bodies $K\subset\mathbb R^d$, $d\ge2$, does $L^2(K)$ have a Riesz basis of exponentials $e^{2\pi i\lambda\cdot x}$, $\lambda\in\Lambda\subset\mathbb R^d$? ([Debernardi–Lev, arXiv:1907.04561](https://arxiv.org/abs/1907.04561), §1.1.)

## Verdict: PARTIAL

The headline cases (disk, ball, triangle, necessity of symmetry) were settled by other people in September–December 2026. What is left is existence in dimension $d\ge4$. For that we prove one new class:

> **Theorem** ([PROOF.md](PROOF.md)). A centrally symmetric convex polytope in $\mathbb R^d$ with centrally symmetric facets has an exponential Riesz basis if its facet translation vectors generate a group of rank at most $d+1$.

With the published necessity theorem this gives an "if and only if" for every convex polytope whose vertex differences generate a group of rank at most $d+1$.

**Not claimed:** the classification for $d\ge4$. Polytopes whose facet vectors have rank at least $d+2$ are not covered, unless they are zonotopes or are built from covered ones by products and segment sums.

## Literature (searched 22 December 2026, arXiv and web)

The search was not exhaustive. We found no earlier statement of the rank $d+1$ theorem, but we do not claim priority.

| Statement | Source |
|---|---|
| No basis on balls, $C^2$ convex bodies, triangles | Ortega-Cerdà, [arXiv:2609.18426](https://arxiv.org/abs/2609.18426) (16 Sept 2026) |
| No basis on a class of sets containing disks and triangles | Wan, [arXiv:2609.16674](https://arxiv.org/abs/2609.16674) (15 Sept 2026) |
| **Necessity:** a convex body with a basis is a centrally symmetric polytope with centrally symmetric facets | Chen–Zheng, [arXiv:2612.33279](https://arxiv.org/abs/2612.33279), Theorem 1.1 (20 Dec 2026). An earlier draft of the same statement is in this repository, [research/riesz-convex-bodies](../../riesz-convex-bodies/FACETS.md) |
| Sufficiency if **all** faces are centrally symmetric (zonotopes) | Debernardi–Lev, [arXiv:1907.04561](https://arxiv.org/abs/1907.04561) |
| Sufficiency for centrally symmetric polytopes with centrally symmetric facets and vertices in a lattice | Grepstad–Lev, [arXiv:1212.4679](https://arxiv.org/abs/1212.4679); Kolountzakis, [arXiv:1305.2632](https://arxiv.org/abs/1305.2632) |
| Riesz bases on bounded remainder sets | Grepstad–Lev, [arXiv:1602.00495](https://arxiv.org/abs/1602.00495) |

Consequences: $d=2$ and $d=3$ are completely classified (centrally symmetric polygons; zonotopes in $\mathbb R^3$), by combining the Chen–Zheng and Debernardi–Lev rows. The formulation "centrally symmetric polytopes with centrally symmetric facets are known to admit a basis in every dimension" is **not** what Debernardi–Lev prove: they need faces of all dimensions to be symmetric. The two conditions differ from $d=4$ on (the 24-cell has triangular 2-faces).

These papers are recent preprints. We did not referee them; only the "only if" in the Corollary depends on one of them (Chen–Zheng).

## What remains open

For $d\ge4$: does every centrally symmetric polytope with centrally symmetric facets have an exponential Riesz basis? By Debernardi–Lev's induction one may first remove segment summands, provided the projection along the segment has a basis.

**A clean test body: the regular 120-cell in $\mathbb R^4$.** Its facets are regular dodecahedra, so it satisfies the necessary condition. Its 2-faces are pentagons, which have no parallel edges, so it has no segment summand. Its 120 facet vectors are proportional to the unit icosians, which generate a group of rank 8, so $8>d+1=5$. None of the known sufficient conditions applies, and we found no obstruction.

## Where the earlier notes in this repository stop

* `riesz-finite-perimeter-overlap.md`, `riesz-gauss-euler.md`, `riesz-convex-bodies/`: necessary conditions, all built on Ortega-Cerdà's stationary projections. For polytopes the end product is that all Hadwiger invariants vanish. For centrally symmetric polytopes with centrally symmetric facets they vanish automatically, so this method gives nothing further there.
* `shared-axis/`: existence for sums of two bodies sharing one axis, including a 7-dimensional body with no segment summand. Our theorem covers that example without using its product structure.
* `riesz-ap-zonogons.md`: generic zonogons with at least four edge directions have no **Bohr almost periodic** spectrum, although they have spectra. Not rechecked here. The note excludes only that class. It explicitly makes no claim about general cut-and-project sets, so it does not rule out model-set constructions.

## How the proof works, and what was checked

1. After a linear change the group is contained in $\mathbb Z^d+\mathbb Z\alpha$ with $\alpha=(\alpha',0)$, $\alpha'$ totally irrational.
2. Pairing of facets makes the folded count $n(z)-|K|$ a coboundary $G(z)-G(z+\alpha)$ with $G$ bounded, uniformly on the fibres $\mathbb T^v\times\{s\}$.
3. A direct-integral duality moves the problem to sequences on the line for an interval of length $|K|$.
4. Avdonin's theorem applies to these sequences. Uniform constants come from a gluing argument.

Steps most likely to hide an error: the uniformity in $s$ in step 2 and in the equidistribution (the rotation is not ergodic on $\mathbb T^d$), and the gluing argument in step 4.

Numerical check (floating point): `python check_rank.py`, under a minute. Output on 22 December 2026:

| Test | Result |
|---|---|
| Range of $\sum_{0\le i<j}n(z+i\alpha)-j\lvert K\rvert$, hexagon, $j\le200;\,2000;\,20000$ | 1.88; 1.90; 1.90 (other starts similar) |
| Same, 24-cell plus an irrational segment | 1.81; 1.81; 1.81 |
| Same, 7-dimensional shared-axis body, $j\le2000;\,20000;\,200000$ | 205.8; 207.4; 207.5; the fibre volume is the same for every start, as Lemma 2 says |
| Control: triangle (not paired) | 10; 100; 996: grows linearly |
| Smallest Gram eigenvalue, sections of $\Lambda_\omega$ on the hexagon with 315, 637, 1105 frequencies | 0.0043, 0.0030, 0.0012 |
| Smallest Gram eigenvalue, dual sequences over 20, 60, 180 clusters | 7e-4, 9e-5, 1e-4 |

The eigenvalues are positive but small. The sections of $\Lambda_\omega$ had not visibly levelled off, so this test is consistent with the theorem and no more. It does not test completeness.

## Routes tried for rank at least $d+2$, and where they fail

These are heuristic notes, not theorems.

* **Same scheme with a higher-dimensional internal space.** The dual problem lives in $\mathbb R^m$, $m=\operatorname{rank}-d$. The dual set is still a bounded perturbation of a lattice (the coboundary argument has an analogue), but for $m\ge2$ there is no analogue of Avdonin's theorem for a cube: bounded displacement with small means does not give a Riesz basis. This is a missing tool, not a proof that the scheme must fail.
* **Approximation by rational polytopes.** If $K_i\to K$ have spectra with uniform Riesz bounds, weak limits give a spectrum for $K$. Rational approximants in the same combinatorial family do have spectra, but the constants we can control blow up, because the exchange vectors become long in the internal space.
* **Folding by a fine lattice and moving frequencies slightly.** Folding leaves thin slabs of excess and deficit along the facets. They would have to be matched by finitely many translations through a fixed set of carriers. This works for intervals. For slabs of different directions the intermediate domains needed in a chain of shears are not cut out by the facets of $K$. In a model case with two incommensurable lengths, a comb of translations of the form $c_1+c_2R_\theta$ ($R_\theta$ an irrational rotation) has to pass from $|c_1|>|c_2|$ to $|c_1|<|c_2|$, and it is not invertible when $|c_1|=|c_2|$.
* **Peeling by $K\cap(K-u)$.** For every convex $K$ and vector $u$, a basis of $K$ can be assembled from one of $K\cap(K-u)$ and one, with frequencies in $\{\xi\cdot u\in\mathbb Z\}$, of $K$ modulo $\mathbb Zu$. Without a segment summand parallel to $u$ neither piece need satisfy the necessary symmetry condition, so the induction breaks. This is what happens for the 120-cell.
* **Rigidity.** We asked whether every such polytope without segment summand is affinely rational in $\mathbb R^4$, which would settle $d=4$. The 120-cell shows it is not.

## Files

* [PROOF.md](PROOF.md): theorem and complete proof.
* [check_rank.py](check_rank.py): numerical sanity check.
