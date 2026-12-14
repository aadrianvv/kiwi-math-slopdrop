# Concise diagonal Kronecker coefficients

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r241.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

For a partition $\lambda\vdash N$ put
$g_s(\lambda)=g(\lambda,\lambda,\lambda)=\dim([\lambda]^{\otimes3})^{S_N}$,
where $[\lambda]$ is the complex Specht module. Here "symmetric" in the terminology of [1] means that the three arguments are identical; it does not require $\lambda$ to be self-conjugate.

**Theorem.** There is an absolute constant $C$ such that for every integer $k\ge1$ some partition $\lambda$ satisfies
$$
g_s(\lambda)=k,\qquad |\lambda|\le C\bigl(1+\log k\bigr)^6 .
$$

This proves Chan and Pak's Conjecture 5.28 [1, p. 13]. The restriction to three identical partitions is essential to the question: the argument for unrestricted coefficients [1, §4.3 and Example 5.27] does not impose this symmetry, and large examples [3, 5] do not by themselves realize prescribed values. We use the exterior-power approach to Kronecker coefficients [2, §§2–3], but allow repeated scalar weights to evaluate a few small auxiliary multiplicities. Lemma 1 is the standard extremal-weight argument; compare [4, Lemma 2.1], with the sign of the scalar weights reversed. The large contributions come from edge colorings of prisms. The proof uses an exact [finite calculation](checks/REPLAY.md) for the seven sector rows in §3.

## 1. A minimum-weight construction

Work over $\mathbb C$. Let $V=\bigoplus_x V_x$, where the labels $x$ are distinct integers and the spaces have positive dimensions. Use three separately acted-on copies of $V$, called axes. Put
$$
W=V\otimes V\otimes V,\qquad
W_0=\bigoplus_{x+y+z=0} V_x\otimes V_y\otimes V_z,
$$
and define $W_-$ by using $x+y+z<0$. These are sums over **ordered** triples. For each label fix a partition $\rho_x$ with at most $\dim V_x$ parts, using the same targets on all three axes. Put $s=\sum_x|\rho_x|$. Let $M$ be the multiplicity in $\bigwedge^s W_0$ of the representation with factors $S_{\rho_x}V_x$ for every label on every axis, under $\left(\prod_x GL(V_x)\right)^3$. Here $S_\alpha$ denotes the Schur functor.

**Lemma 1.** If $M>0$ then $M=g_s(\lambda)$ for a partition of size $N=\dim W_-+s\le(\dim V)^3$.

**Proof.** Order the basis by increasing label and let the one-parameter subgroup scale $V_x$ by $t^x$ on each axis. The minimum weight subspace of $\bigwedge^N W$ is
$$
\det W_-\otimes\bigwedge^s W_0 ,
$$
since a minimum weight exterior monomial takes all negative-weight basis vectors and then $s$ zero-weight vectors. On each $GL(V_x)$ factor the determinant supplies the character $\det^{b_x}$ with $b_x=\sum_{y+z<-x}\dim V_y\dim V_z$, identical on the three axes.

Let $\eta$ concatenate the $\rho_x$ in label order, padding each with zeros to $\dim V_x$ and adding $b_x$ to each of its entries. A highest-weight vector for the block-diagonal groups with these weights in the minimum space is highest for the full $GL(V)^3$: every strictly upper block operator lowers the scalar weight, hence annihilates it. Conversely every vector of torus weight $(\eta,\eta,\eta)$ lies in that minimum space, so the two highest-weight dimensions coincide. Indeed $M>0$ forces $\sum_x x|\rho_x|=0$ by the action of the one-parameter subgroup on $W_0$, and hence the scalar weight of $(\eta,\eta,\eta)$ is exactly the contribution from $\det W_-$. In particular positivity ensures $\eta$ is a partition.

By Schur–Weyl duality the multiplicity of $(S_\eta V)^{\boxtimes3}$ in $\bigwedge^N W$ equals the multiplicity of the sign character in $[\eta]^{\otimes3}$. Tensoring each Specht module by sign gives $[\eta']$, where the prime denotes conjugation. Three sign twists give one sign twist in total, so $\lambda=\eta'$ works. $\square$

The construction below specifies groups of nonzero labels, together with a possible common label zero. We call such groups components. Their scales can be chosen independently: take the indicated rational linear weight parameters separately for each component and avoid the finitely many unwanted linear equations for zero labels, coincident labels and zero sums of three labels, **including repetitions**. An equation not forced within the direct sum of parameter spaces is avoidable because finitely many proper linear subspaces cannot cover a rational vector space. Clear denominators simultaneously. A triple involving nonzero labels from different components cannot be forced: one component would contribute just one label, not identically zero. Thus we need check only the triples internal to a component, possibly using the label zero. The same argument applies to two-label cancellations against zero. Label magnitudes have no effect on the size bound.

When $V_0$ is one-dimensional we will prescribe $\rho_0=(1)$: each axis must use zero exactly once. Components not involving zero contribute multiplicatively, by the exterior direct-sum formula. Components using zero will be counted according to their consumption of those three available occurrences.

## 2. A component from a cubic graph

Let $G$ be a simple cubic bipartite graph such that every nontrivial edge cut has size at least three, and cuts of size three isolate one vertex. Mark a left vertex $h$, delete it, and call the resulting graph $H$. Its three degree-two vertices are right vertices. We use one nonzero scalar label $x_e$ for every edge of $H$, each with a one-dimensional space, and impose
$$
\sum_{e\ni v}x_e=0\qquad (v\in H).
$$
A missing edge to $h$ is considered to have label zero.

**Lemma 2.** Generic weights subject to these equations are distinct, nonzero, and the zero-sum triples involving an edge label are exactly the stars of vertices of $H$, including the missing zero label at a degree-two star, in any order.

**Proof.** The equations have the same kernel as the signed incidence matrix, orienting all edges left to right. Thus a forced relation on the edge labels is a potential difference on edges. For any cut of $H$ choose the side containing at most one neighbor of $h$. In $G$ this side has at most one more crossing edge than in $H$. Consequently $H$ is connected, has no bridge, and every two-edge cut isolates a degree-two vertex: its chosen side must isolate a vertex in $G$ because the other side contains $h$ and at least two neighbors.

A nonconstant potential has a nonempty cut inside its difference support, by taking a threshold between values. This rules out a forced zero edge. A difference supported on two edges is proportional to a degree-two star: the cut isolates a degree-two vertex and the rest is connected (otherwise one of the two edges is a bridge). Its two signs agree, ruling out coincident labels.

For a nonnegative difference vector of support at most three, every threshold cut of the potential is coherently oriented. A coherently oriented cut of size three in $H$ must isolate an ordinary degree-three vertex. Indeed, on the side containing at most one neighbor of $h$, the sum of degrees on the left minus that on the right is $\pm3$. Modulo three it is the number of degree-two vertices on that side, so there are none. This is a cut of size three in $G$, and the claim follows.

Now decompose the nonnegative potential difference as the sum of its threshold cuts with positive coefficients given by the gaps between consecutive potential values. If a size-three star occurs, its three edges exhaust the support; no degree-two star is contained in it by simplicity. Otherwise only degree-two stars occur, and distinct such stars are disjoint because they lie on the right. Thus the difference is a scalar multiple of a single star. With integral multiplicities and at most three terms this permits precisely three distinct edge labels at a degree-three star or two distinct edge labels at a degree-two star, the latter completed by zero. $\square$

Prescribe target $(2)$ at every edge label. As $W_0$ here has one-dimensional summands, exterior monomials select subsets of ordered stars. Start by selecting all six orders at each left vertex and none at right vertices. Each edge occurs twice on each axis. At a left vertex let $c_v$ be the number of orders removed, and at a right vertex the number added, relative to this initial selection. Each edge must retain its total occurrences across the three axes, so its endpoints have equal $c_v$. By connectivity this is a common $c$. The component consumes $3c$ zero occurrences, one per added order at each degree-two vertex.

If $c=0$ the contribution is one. If $c=1$ the unique removed or added order at each vertex assigns its three incident edges to three different axes. The assignments must agree at the ends of every edge, since its counts must be preserved on each axis separately. To use the zero label once on each axis, the three missing edges must also receive distinct axes. We obtain exactly a proper edge coloring of $G$ by three labeled colors, with the converse immediate. Denote their number by $C(G)$. No $c>1$ is possible.

**Lemma 3.** Any nonnegative multiple of 12 is a sum of such $C(G)$ using $O((1+\log(1+u))^2)$ edges in total for a target $u$.

**Proof.** The graph $K_{3,3}$ gives 12: choose a color class in $3!$ ways and alternate the remaining colors on a six-cycle in two ways. The prisms $C_{2t}\square K_2$, $t\ge2$, give $4^t+8$. For this count record the two horizontal incoming colors at a rung. Equal incoming colors allow either of the other two equal outgoing pairs, so this part has transfer matrix the adjacency matrix of $K_3$. Distinct incoming colors force their interchange. Taking the trace of the $2t$th power gives $2^{2t}+2+6$. These graphs have the required cuts. In a prism, if both cycles are split by a cut, at least four horizontal edges cross. If just one is split, at least two horizontal edges cross and at least one rung crosses, with equality at three only for a singleton side. The two whole cycles are separated by at least four rungs. For $K_{3,3}$ the cut condition follows by inspecting sides of size at most three.

Use the empty sum for zero. The increasing list $12,24,72,264,\ldots$ consists of multiples of 12 and consecutive ratios are at most four. Greedy subtraction from the largest usable value needs at most three of each. The largest $t$ is $O(1+\log(1+u))$, and each prism has $6t$ edges. $\square$

## 3. Small representation-theoretic components

A **sector** has weights $x,-2x$ with $x\ne0$, spaces $A,\mathbb C$, and respective targets $L\vdash 2b$ and $(b)$. Take $\dim A=\ell(L)$. The only zero-sum triples are the permutations of $(x,x,-2x)$. Ignoring the one-dimensional factors, there is one block $A_i\otimes A_j$ for each of the three cyclically oriented edges
$$
1\to2,\qquad 2\to3,\qquad 3\to1
$$
of the triangle of axes. Each block has exterior degree $b$, prescribed by the $-2x$ weight at the opposite axis.

For partitions $\alpha,\beta$, define
$$
T(\alpha,\beta)=c_{\alpha',\beta}^{L},\qquad
U(\alpha,\beta)=[s_L]\,s_{\alpha'}s_\beta s_{(1)}
=\sum_{L^-\lessdot L}c_{\alpha',\beta}^{L^-},
$$
where $L^-$ runs through one-box deletions. The isolated sector contributes
$$
B=\sum_{\alpha,\beta,\gamma\vdash b}
 T(\alpha,\beta)T(\beta,\gamma)T(\gamma,\alpha).
\qquad (1)
$$
In fact, by exterior Cauchy, an edge of degree $a$ contributes $\bigoplus_{\xi\vdash a} S_\xi A_i\otimes S_{\xi'} A_j$ from its tail to its head. Taking $\alpha,\beta,\gamma$ on $3\to1,1\to2,2\to3$, respectively, each axis receives the conjugated incoming partition and the ordinary outgoing partition. Terms that do not fit the spaces give zero in these Littlewood–Richardson products.

We also need the contribution when the edge opposite axis 1 has degree $b-1$ and one additional standard factor $A_i$ is supplied at each of axes 2 and 3. This number is
$$
D=\sum_{\alpha,\beta\vdash b,\;\gamma\vdash b-1}
 T(\alpha,\beta)U(\beta,\gamma)U(\gamma,\alpha).
\qquad (2)
$$
By rotation the same formula works with any distinguished axis.

**Small table.** The following finite evaluations suffice.

| $b$ | $L$ | $B$ | $D$ |
|---:|:---|---:|---:|
| 1 | $(2)$ | 1 | 1 |
| 2 | $(3,1)$ | 2 | 5 |
| 3 | $(4,1,1)$ | 3 | 10 |
| 3 | $(4,2)$ | 1 | 4 |
| 3 | $(3,3)$ | 1 | 2 |
| 8 | $(8,4,1,1,1,1)$ | 5 | 68 |
| 10 | $(9,5,1,1,1,1,1,1)$ | 5 | 162 |

For precision, one algorithm to evaluate (1)–(2) is to loop over all weakly decreasing positive lists of the indicated sums, using the empty list for zero. For $c_{P,Q}^R$ return zero if $P\not\subseteq R$ or $|P|+|Q|\ne |R|$. Otherwise fill $R/P$ in reading order (top to bottom, right to left), trying every label $i$ with remaining content $Q_i$, strictly larger than its upper neighbor and at most its right neighbor whenever present. Reject a choice if the running label counts cease to be weakly decreasing; count the completed fillings. This exhausts the Littlewood–Richardson rule. The [checker](checks/verify.py) evaluates all seven rows by this algorithm and independently checks the entries by character sums. Its early rejection of $Q\not\subseteq R$ follows by commutativity, which gives $c_{P,Q}^R=c_{Q,P}^R$. In the largest row the two partition lists have 42 and 30 elements: the sums in (1) and (2) respectively have $42^3$ and $42^2\cdot30$ terms.

Now place a sector at $x$ and another at $-x$, forming one **paired component** with weights $\{x,-2x,-x,2x\}$. In addition to the two sector triples the only new triples are permutations of $(0,x,-x)$ and $(0,-2x,2x)$. Suppose the latter type is used $a$ times, and the former $c$ times, counting exterior degrees. The first sector then uses $3b-a$ internal factors, because the total degree at $-2x$ is $3b$. Its total degree at $x$ forces
$$
2(3b-a)+c=6b,\qquad c=2a.
$$
Hence the pair uses $3a$ zero occurrences. When $a=0$ its contribution is $B_1B_2$.

When $a=1$, the ordered $(0,-2x,2x)$ triple has six choices. Suppose $-2x$ lies on axis $i$ and $2x$ on axis $j$. In the first sector the edge opposite $i$ now has degree $b-1$ and the other two retain degree $b$. Thus the $x$ spaces require one more factor at each axis other than $i$. Likewise $-x$ requires one more factor at each axis other than $j$. The remaining zeros must occur on $i$ and $j$, once each. These requirements determine the two orders of $(0,x,-x)$ uniquely: the order with zero on $i$ has $x$ on $j$, and the order with zero on $j$ has $-x$ on $i$. Both blocks have degree one. They supply exactly the extra standard factors of (2) in each sector. Consequently the paired component contributes $6D_1D_2$ in this case.

There is no sign cancellation in these counts: exterior powers of direct sums decompose as direct sums over exterior degrees, and the two new degree-one blocks are ordinary tensor products on different group factors.

## 4. All residues and the size bound

For components sharing a one-dimensional zero space with target $(1)$, either the single block $(0,0,0)$ is used and all components are inactive, or exactly one component is active. This follows from the multiples of three established above. Each active contribution is multiplied by the inactive contributions of the other components. In particular:

* Each graph component contributes 1 when inactive and $C(G)$ when active.
* Pairing two copies of the first row of the small table gives an optional component contributing 1 when inactive and 6 when active.
* Pairing one of the final two rows with a row having $B=1$ gives 5 when inactive and $6D_1D_2$ when active. We can choose $D_1\in\{68,162\}$ and $D_2\in\{1,2,4\}$.

First let $u\ge4000$ be coprime to 30. If $u\equiv1\bmod6$, write
$$
u=1+6\varepsilon+\sum_G C(G),\qquad \varepsilon\in\{0,1\}.
$$
Choose $\varepsilon$ to leave a multiple of 12 and apply Lemma 3. The first term comes from $(0,0,0)$. Include the optional 6-component just when $\varepsilon=1$.

If $u\equiv5\bmod6$, include the paired component of inactive value 5 as well. The resulting value is
$$
5+6D_1D_2+30\varepsilon+5\sum_G C(G).
\qquad (3)
$$
The products from $\{68,162\}\cdot\{1,2,4\}$ attain every nonzero residue modulo five. Choose them so $5+6D_1D_2\equiv u\bmod 5$. This expression is already congruent to $u$ modulo six, so choose $\varepsilon$ to make the remaining difference divisible by 60. It is nonnegative since $5+6\cdot162\cdot4+30=3923$. Apply Lemma 3 to the difference divided by five.

For general $k$ write $k=2^a3^b5^c u$ with $\gcd(u,30)=1$. Add $a,b,c$ **isolated** sectors of respective values $B=2,3,5$ from the table, with independent scales. No isolated sector has an opposite pair of labels, so these factors do not consume zeros.

If $u<4000$ replace the entire shared-zero construction by a single space $V_0$ with target $\rho_0=\tau'$ where $\tau=(1)$ for $u=1$ and $\tau=(4m,2m)$ for $m=u-1\ge1$. Take $\dim V_0=\ell(\rho_0)$. The exterior multiplicity on the zero block is $g_s(\tau)=u$ by the same sign twist as Lemma 1. This familiar two-row identity [1, Example 5.2] can also be seen directly. On a $6m$-element set the permutation representation on $2m$-subsets minus that on $(2m-1)$-subsets is $[(4m,2m)]$ by Pieri's rule. Invariant dimensions for triples of subset actions count orbits, specified by the seven nonempty membership patterns; the unused region is determined since the three sizes sum to at most $6m$. Thus the desired value is the coefficient of $X^{2m}Y^{2m}Z^{2m}$ in
$$
\frac1{(1-XY)(1-YZ)(1-ZX)(1-XYZ)},
$$
where the three subset differences have canceled the singleton factors. The exponent chosen from the $XYZ$ factor can be $0,2,\ldots,2m$, and each choice fixes all others. This gives $m+1$.

Altogether $\dim V=O((1+\log k)^2)$ by Lemma 3, since all sectors have bounded dimensions and the small-residual block has absolute bounded dimension. Lemma 1 now yields the asserted bound. $\square$

## Reproducibility

The seven-row sector table is the finite calculation needed by the proof. The [checker](checks/verify.py) and [replay notes](checks/REPLAY.md) include the inputs, algorithm and exact output. The remaining small graph and residue tests are supplementary.

## References

1. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Example 5.2](https://arxiv.org/pdf/2308.10214#page=9), [Conjecture 5.28](https://arxiv.org/pdf/2308.10214#page=13).
2. C. Ikenmeyer, K. D. Mulmuley and M. Walter, [*On vanishing of Kronecker coefficients*](https://doi.org/10.1007/s00037-017-0158-y), computational complexity **26** (2017), 949–992. [Lemma 2.1](https://arxiv.org/pdf/1507.02955#page=14).
3. I. Pak and G. Panova, [*Bounds on Kronecker coefficients via contingency tables*](https://doi.org/10.1016/j.laa.2020.05.005), Linear Algebra and its Applications **602** (2020), 157–178.
4. V. Nwabuisi, [*All Kronecker Coefficients Are Cubic Plethysm Coefficients*](https://hexagonmath.org/pdf/2611.01341v3#page=3), 2026 preprint, Lemma 2.1.
5. I. Pak and G. Panova, [*Durfee squares, symmetric partitions and bounds on Kronecker coefficients*](https://arxiv.org/pdf/2207.02561#page=3), Journal of Algebra **629** (2023), 358–380. See Theorem 1.7 and footnote 5 for the scope correction to [3, Theorem 1.3].
