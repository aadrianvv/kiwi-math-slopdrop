# A logarithmic obstruction to rapid relaxation of triangulation flips and branch rotations

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r280.md)

Proposed proof. The review is internal, not peer review or formal verification.

## Main result

In [Mixing Times for the Branch-Rotation Chain on Cladograms (or the Triangulation Walk)](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.pdf), p. 2, David Aldous asks for an $O(n^{3/2})$ upper bound on the relaxation time of each of two discrete-time chains. The [problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.html) dates that description to 2003.

**Theorem.** For both of the chains specified there,
$$
  \frac1{1-\lambda_2}=\Omega(n^{3/2}\log n).
$$
Here the first chain flips a uniform diagonal of a triangulation of a convex $n$-gon; the second moves a uniform non-stem edge of an $n$-leaf cladogram by the branch-rotation rule below. Thus the proposed upper bounds are false. This does not determine the sharp order. For the triangulation chain, [Alev, Frishberg, Sarantis and Tetali, ICALP 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.12) record the conjectured relaxation order, the earlier $\Omega(n^{3/2})$ mixing-time lower bound, and an upper bound on both times of order $n^2$ up to polylogarithmic factors for their half-lazy walk. Holding with probability $1/2$ exactly doubles the relaxation time. The present proof uses the original nonlazy flips.

The [corrected-spine proof](CORRECTORS.md) strengthens the lower bound for both chains to
$
 (1-\lambda_2)^{-1}\ge n^{3/2}\exp\!\big(c\sqrt{\log n\,\log\log n}\big)
$
for an absolute $c>0$ and all sufficiently large $n$. These are two arguments for the same negative answer. The cladogram dynamics are **not** the uniform single-leaf removal and global reinsertion studied by [Féray and Teyssier](https://arxiv.org/abs/2609.16955).

The obstruction is an additive observable along a marked spine. A rotation can combine two adjacent off-spine masses or undo such a combination. Giving a side branch of size $m$ weight $\sqrt m$ rather than weight one yields a logarithm in the typical size of the observable but only one logarithm in its mean squared update.

## One spine, two models

Use full rooted binary trees with $N+1$ leaves and a stem ending at an extra exterior root. An internal vertex has degree three. For a distinguished leaf, take the path from the exterior root to that leaf. Every internal vertex on this path has exactly one side branch. Let $m_1,\ldots,m_\ell$ be their successive leaf counts, so $\sum m_i=N$. Define
$$ F=\sum_{i=1}^{\ell}\sqrt{m_i},\qquad
 A=\sum_{i=1}^{\ell-1}\min(m_i,m_{i+1}). $$

* For an $(N+2)$-gon, fix a boundary edge. The rooted plane dual has an internal vertex for every triangle, an exterior vertex for each boundary edge, and its stem corresponds to the fixed edge. The other boundary edges are the $N+1$ ordered leaves. This is the usual bijection with rooted ordered full binary trees (split recursively at the triangle incident to the root edge). For each fixed $a\in\{0,\ldots,N\}$ we may mark leaf $a+1$, giving genuine functions $F_a,A_a$ on the unmarked triangulation space. A flip selects a uniform internal tree edge and changes the pairing of the four branches incident to its two ends to the other planar pairing.
* An $(N+1)$-leaf cladogram has distinct labels and is unordered. Mark one fixed label. The uniform law is obtained by taking a uniform plane tree, assigning the labels by a uniform permutation and forgetting the ordering: each labeled unordered tree has exactly $2^N$ orderings. Consequently $(F,A)$ has exactly the plane-tree distribution with an independent uniform mark position $a+1$. The observable itself needs no ordering of the cladogram.

The cladogram chain of the question picks uniformly one of the $2N$ non-stem edges, cuts its hanging subtree off at the parent, suppresses the parent, and reattaches the subtree by subdividing an edge adjacent to the newly merged edge. Each possible choice has probability $1/4$, with the unused probability a holding step. A nontrivial move is a change of pairing about a single internal edge: if $x$ is the suppressed parent and $y$ the endpoint of the merged edge where the adjacent edge was chosen, the original internal edge was $xy$. For a given internal edge there are at most eight choices producing a move about it: two choices of $x$, two hanging subtrees at $x$ other than the branch toward $y$, and two available branches at $y$. Its total update probability is therefore at most $1/N$. The reverse choice cuts the same hanging subtree and subdivides the edge where it was formerly attached, with the same probability. Thus the uniform law is reversible, as it also is for polygon flips.

For either chain, a change of pairing about an edge lying on the spine either swaps two adjacent side branches or merges them into a single branch. A change about an edge joining the spine to a side branch can split the branch into two; changes strictly inside a side branch do not change $F$. This follows by locating the two marked ends of the spine among the four branches at the chosen edge. In particular every split is the reverse of a merge. For a merge of masses $j,k$ the squared change is
$$ (\sqrt j+\sqrt k-\sqrt{j+k})^2\le\min(j,k). $$
In the Dirichlet form $\mathcal E(F,F)=\tfrac12 E[(F(X_1)-F(X_0))^2]$, reversibility permits counting just the merges without the factor $1/2$. Consequently, for the fixed mark in either model,
$$ \mathcal E(F,F)\le \frac{E A}{N-1}. \tag{1}$$

## Marked plane-tree calculations

In this section use a uniform ordered tree and an independent uniform position for the mark; $E_a$ denotes expectation with the position fixed to $a+1$. Write $C_j=\binom{2j}{j}/(j+1)$, $c_j=4^{-j}C_j$, and
$$ w_m=4^{-m}C_{m-1},\qquad
 W(z)=\sum_{m\ge1}w_mz^m=\frac{1-\sqrt{1-z}}2,\qquad
 V(z)=\sum_{m\ge1}\sqrt m\,w_m z^m .$$
In a plane tree the off-spine branches form a sequence, each either to the left of the mark or to its right. A side branch with $m$ leaves has $C_{m-1}$ possibilities. Giving each tree weight $4^{-N}$, the generating function for left and right leaf totals is therefore
$$ U(x,y)=\frac{1}{1-W(x)-W(y)}
         =\frac{2}{\sqrt{1-x}+\sqrt{1-y}},\qquad
 [x^a y^b]U=c_{a+b}. $$
The coefficient identity also follows by counting trees for the unique position $a+1$ when $a+b=N$. Setting $x=y=z$ gives $U(z,z)=(1-z)^{-1/2}$, with coefficient $u_N=(N+1)c_N\sim(\pi N)^{-1/2}$. Stirling's formula gives
$$ w_m\sim(4\sqrt\pi\,m^{3/2})^{-1},\qquad
 \sum_{m\le N}\sqrt m\,w_m\sim\frac{\log N}{4\sqrt\pi}. \tag{2}$$

**Energy.** Mark two consecutive side branches. The total weight of $A$ over trees and positions is the coefficient of $z^N$ in
$$ U(z,z)^2\,4\sum_{j,k\ge1}w_jw_k\min(j,k)z^{j+k} .$$
Since $U(z,z)^2=(1-z)^{-1}$ and $\sum_{j\ge r}w_j=O(r^{-1/2})$, this coefficient is bounded above by
$$4\sum_{r=1}^N \left(\sum_{j\ge r}w_j\right)^2=O(\log N).$$
Dividing by $u_N$ gives $E A=O(\sqrt N\log N)$.

**Second moment.** The diagonal terms of $F^2$ sum to $N$. Marking two distinct positions gives
$$ u_N(E F^2-N)
 = 8 [z^N] (1-z)^{-3/2}V(z)^2 .$$
Indeed the three gaps between and around the two branches contribute $U^3$, with two choices of side at each mark and a factor two for the cross term. Put $v_m=\sqrt m\,w_m$ and $t_k=[z^k] (1-z)^{-3/2}=(2k+1)4^{-k}\binom{2k}{k}\sim 2\sqrt{k/\pi}$. Then
$$ \sum_{j+k\le N}v_jv_k t_{N-j-k}
    \sim t_N\left(\frac{\log N}{4\sqrt\pi}\right)^2 .$$
The upper bound follows from monotonicity of $t_k$ and (2); for a matching lower bound restrict $j,k\le\delta N$ for fixed $0<\delta<1/2$, use $t_{\lfloor(1-2\delta)N\rfloor}$ and then let $\delta\downarrow0$. Thus
$$ E F^2\sim \frac{1}{\pi}N\log^2 N. \tag{3}$$

**Variation with the mark.** It is essential not to confuse variance from the choice of a position with variance over triangulations at a fixed position. For $b=N-a$,
$$ c_N E_a F=[x^a y^b] U(x,y)^2(V(x)+V(y)).$$
Write $h_{ab}=[x^a y^b]U^2$. There is an exact formula
$$ h_{ab}=\frac{2 t_a t_b}{(a+b+1)(a+b+2)}. \tag{4}$$
Indeed for $D=x\partial_x+y\partial_y$, differentiating $4/(\sqrt{1-x}+\sqrt{1-y})^2$ gives $(D+1)(D+2)U^2=2(1-x)^{-3/2}(1-y)^{-3/2}$.

For any sequence $a/N\to\theta\in(0,1)$, (4) gives
$$ h_{ab}\sim\frac{8\sqrt{\theta(1-\theta)}}{\pi N},\qquad
 c_N E_a F\sim 2h_{ab}\frac{\log N}{4\sqrt\pi} .$$
For the second equivalence, in $\sum_{j\le a}v_j h_{a-j,b}$ restrict first to $j\le\delta N$. The ratio $h_{a-j,b}/h_{ab}$ is between $1-O_\theta(\delta)-o(1)$ and $1+O_\theta(\delta)+o(1)$ there for sufficiently small fixed $\delta$, by (4) and Stirling's formula. The remaining terms are $O_{\theta,\delta}(1/N)$ using $v_j=O(1/j)$ and $h_{a-j,b}=O_\theta(1/N)$. Use (2), then let $\delta\downarrow0$, and do the same for the other side. Since $c_N\sim1/(\sqrt\pi N^{3/2})$,
$$ \frac{E_a F}{\sqrt N\log N}\longrightarrow
     \frac4\pi\sqrt{\theta(1-\theta)} .$$

This ratio is uniformly bounded for all $a$ and $N\ge2$: by (4), $h_{pq}\le C/(p+q+1)$, so either convolution above is bounded by $C'\sum_{j=1}^N[j(N-j+1)]^{-1}=O((\log N)/N)$ before dividing by $c_N$. Taking $a=\lfloor (N+1)\theta\rfloor$ for $0\le\theta<1$ and applying dominated convergence now gives
$$ \frac{1}{N+1}\sum_{a=0}^N (E_a F)^2
 \sim \frac{8}{3\pi^2} N\log^2 N.$$
Together with (3), this proves
$$ \frac{1}{N+1}\sum_{a=0}^N \operatorname{Var}_a F
 \sim \frac{3\pi-8}{3\pi^2}\,N\log^2 N. \tag{5}$$
The coefficient is positive.

## Conclusion

For the polygon chain multiply each fixed-position variance by the spectral gap $1-\lambda_2$ and bound it above by its Dirichlet form. Average those inequalities over $a$, then apply (1), (5) and the energy estimate:
$$ (1-\lambda_2)\,\Omega(N\log^2 N)\le O(N^{-1/2}\log N). $$
For the cladogram chain the variance of the fixed-label statistic is at least the average in (5), by total variance and the random-label representation. Its energy has the same upper bound. This proves the theorem for both chains since $N$ differs from the original size by a constant.

## Finite replay

Run [`python3 check.py`](check.py) in this directory. The script checks the marked flip rule on all triangulations through 10-gons, the cut/suppress/reattach implementation through six-leaf cladograms, and exact formal-radicand moment identities. The asymptotic proof does not depend on these finite tests.

## Reviewed companion from the December campaign

Full cold-read valid two-variance comparison: uniform plane shapes × leaf order lift to nonplane labeled tree; polygon variance bounded by local NNI Dirichlet form; orientation-fiber PSD heat bath swaps disjoint endpoint pairs on alternating depth with Catalan probability ≳n^-3/2 for each long pair. Irrep λ embeds ordered s-tuples, s=n−λ1, ≤s simultaneous negative signs of disjoint transpositions; long graph common-neighbor comparison and transposition content bound ≥ns/2 yields order-space gap ≳n^-1/2. Therefore branch relaxation ≤C√n polygon, and ICALP 2026 Alev et al. explicitly proves polygon ~O(n²), giving ~O(n^5/2) for local rotations. Prior NNI O(n⁴), distinct SPR and leaf up-down chains. See [aldous-branch-rotation-catalan-comparison](supporting/aldous-branch-rotation-catalan-comparison.md).
