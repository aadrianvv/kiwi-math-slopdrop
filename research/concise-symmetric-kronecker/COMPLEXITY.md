# Computing and comparing diagonal Kronecker coefficients

*Research draft, 13 December 2026. For independent review.*

For a partition $\lambda$ write $g_s(\lambda)=g(\lambda,\lambda,\lambda)$, the dimension of the invariants in the third tensor power of its complex Specht module. Partitions below are supplied in unary.

**Theorem.** Even on partitions whose conjugates have strictly decreasing positive parts:

1. Exact evaluation of $g_s$ is $\#\mathsf P$-hard by a polynomial-time **metric reduction**: one evaluation followed by division by an explicitly computed positive integer.
2. Deciding $g_s(\lambda)>0$ is $\mathsf{NP}$-hard. Deciding $g_s(\lambda)=0$ is $\mathsf{coNP}$-hard.
3. Deciding $g_s(\lambda)=g_s(\mu)$ is $\mathsf C_{=}\mathsf P$-complete. Deciding $g_s(\lambda)>g_s(\mu)$ is $\mathsf{PP}$-complete.

All decision reductions are deterministic polynomial-time many-one reductions. The two partitions in a comparison need not have the same size. No promise about the input is needed for the comparison upper bounds. We do **not** claim that general diagonal evaluation belongs to $\#\mathsf P$, that positivity belongs to $\mathsf{NP}$, or that the counting reduction is parsimonious.

The unrestricted Kronecker hardness results of Ikenmeyer, Mulmuley and Walter [1] and the unrestricted comparison in Chan and Pak [2, §4.3] allow different arguments within each coefficient. The new restriction here is that all three arguments are the same. We use the exterior-power construction underlying [1], as in the companion on concise symmetric Kronecker coefficients, but this proof is self-contained apart from standard representation theory and complexity definitions.

## 1. Exposing ordered triples with identical margins

Use $D$ distinct integer labels $z_1<\cdots<z_D$, each with a target $a_i\in\{1,2\}$. Suppose
$$
\sum_i a_i z_i=0
$$
and every label participates in a zero-sum triple of three distinct labels. Let $Z$ be the set of all **ordered** zero-sum triples of labels, allowing repeated entries in the definition. Count subsets of $Z$ in which each $z_i$ occurs exactly $a_i$ times in **each** of the three positions.

**Lemma 1.** Put
$$
b_i=\#\{(j,k):z_i+z_j+z_k<0\},\qquad \eta_i=b_i+a_i,\qquad \lambda=\eta'.
$$
Then $\eta$ is a strict partition, $|\lambda|\le D^3$, and the subset count is exactly $g_s(\lambda)$, including when the count vanishes.

**Proof.** The difference $b_i-b_{i+1}$ counts at least the two ordered pairs completing $z_{i+1}$ to the assumed distinct zero-sum triple. Thus $\eta_i>\eta_{i+1}$. Write $s=\sum_i a_i$ and $N=\sum_i b_i+s$. There are at least $2D\ge s$ zero triples, so $N\le D^3$.

Use the three separately acted-on axes of $(\mathbb C^D)^{\otimes3}$, with the one-parameter subgroup scaling basis vector $i$ by $t^{z_i}$ on each axis. A minimum-weight basis monomial in $\bigwedge^N((\mathbb C^D)^{\otimes3})$ selects all negative triples and $s$ zero triples. The torus weight $(\eta,\eta,\eta)$ has that minimum scalar weight by $\sum_i a_i z_i=0$. Therefore its weight space has dimension the required subset count, since the negative triples supply $b_i$ occurrences of label $i$ on every axis. All strictly upper triangular root operators lower the scalar weight, so this is a highest-weight space. Its dimension equals the multiplicity of $(S_\eta\mathbb C^D)^{\boxtimes3}$. By Schur–Weyl duality this is the multiplicity of sign in $[\eta]^{\otimes3}$, equal to $g_s(\eta')$ since conjugating three Specht modules gives one sign twist in total. $\square$

## 2. A positive exact-one system

A constraint on positive Boolean variables requires exactly one listed variable to be 1. Start with a system $\Phi$ having $m$ nonempty constraints and $h$ occurrences, with every variable occurring. The following transformation preserves the number of solutions.

Replace each occurrence $p$ by a distinct $x_p$ in its constraint, and introduce $y_p$. For each original variable cyclically order its occurrences and let $p^+$ denote the next one. Add
$$
x_p+y_p=1,\qquad y_p+x_{p^+}=1 .
$$
We keep the two constraints separately even for a cycle of length one. Thus all copies agree and every solution extends uniquely. The new system $\Psi$ has $h$ variables of degree three ($x_p$) and $h$ of degree two ($y_p$). In every solution, precisely $m$ of the former and $h-m$ of the latter equal one. No variable occurs twice within a constraint.

We will construct a partition with
$$
g_s(\lambda)=W_3^m W_2^{h-m}\,\#\{\text{solutions of }\Phi\},
\qquad W_d=2^{4d}(2^{4d}+8).
\tag{1}
$$

## 3. Labels and triples

For each constraint $Q$ of $\Psi$, introduce four distinct **port labels** $p_{Q,1},\ldots,p_{Q,4}$ with sum zero. Use three independent parameters per constraint and take the fourth to be minus their sum. No sum of one, two or three port labels, even with repetitions, vanishes identically; no two different port labels coincide identically.

For each variable of degree $d$ take a separate copy of the prism
$$
F=C_{4d}\square K_2.
$$
This bipartite cubic graph has $4d$ black vertices and $4d$ white vertices. Assign its black vertices bijectively to the four port labels of each incident constraint, a total of $4d$ labels. Subdivide every edge once, obtaining $H$. Regard all original vertices as left and subdivision vertices as right. A subdivision vertex inherits the port label $p$ of the black end of the edge it subdivides. Thus each incident port label appears at three right vertices. Give each edge $e$ of $H$ its own **internal label** $z_e$.

Impose these equations:
* At each left vertex the three incident internal labels sum to zero.
* At each right vertex its two incident internal labels and its inherited port label sum to zero.

The system is consistent: the sum of all inherited port labels is zero, since each incident constraint contributes its four labels three times. Orienting $H$ from left to right and changing signs on the right makes this a connected signed incidence system with right-hand side of total sum zero. We may choose independent parameters on non-tree edges of a spanning tree and solve uniquely for the tree edges by leaf elimination. All these free parameters are private to the variable; only port labels are shared.

**Lemma 2.** In this parametrization no label is identically zero, no two distinct labels coincide identically, and the only identically zero triples, up to ordering, are the two kinds of vertex triples just specified.

**Proof.** First vary only the non-tree parameters of one variable, holding all ports fixed. The variations are all circulations of $H$. A linear combination of its internal labels independent of these variations has coefficient vector a potential difference on edges (orthogonal complement of the incidence kernel).

The prism $F$ has no cuts of size one or two and every cut of size three isolates a single vertex. If both cycles are split, at least four horizontal edges cross; if one is split, at least two horizontal edges and at least one rung cross, with equality at three only for a singleton side. Separating the two whole cycles uses $4d$ rungs.

A cut of $H$ splitting the original vertices crosses at least as many edges as the corresponding cut of $F$. If the original vertices all lie on one side, the cut size is twice the number of subdivision vertices on the other side. Thus $H$ has no bridge, and every two-edge cut isolates a right vertex. A nonconstant potential has a nonempty threshold cut in its difference support. It follows that no single internal label is fixed by the ports. A potential difference supported on two edges is proportional to a right star, with the same sign on both edges: the rest of the graph is connected after deleting that subdivision vertex since $F$ has no bridge. This rules out forced equalities. In particular a candidate zero triple with internal labels from different variables cannot be forced, since some variable then occurs just once.

For a zero triple with two internal labels and one port, the internal labels must therefore form a right star, and the port is exactly the inherited label. A triple with just one internal label cannot be forced. Three internal terms with support of size at most two cannot work either: multiplicities $(2,1)$ are not proportional to a two-edge star.

It remains to consider three different internal labels in a single variable. If their indicator vector is a potential difference, then every nonempty threshold cut is coherently oriented and supported on these edges. A size-two threshold cut is impossible here: subtracting the indicator vector of its two-edge star would give a potential difference supported on one edge. Thus there is a coherently oriented size-three cut with precisely this support.

This cut splits the original vertices and in $F$ isolates an original vertex $v$. Each of its three incident original edges has exactly one half-edge crossing the cut, and there are no other crossings. As all half-edges are oriented from original to subdivision vertices, coherence means that either the three halves at $v$ cross or the three opposite halves cross. The first is the desired left star. In the second case the sum equals minus the sum of the three inherited ports on these subdivided edges, by the left equation at $v$ and the three right equations. No sum of three port labels is identically zero. This proves the lemma. $\square$

The parametrization can be specialized in deterministic polynomial time. Every internal label is an integral linear form with coefficients bounded in absolute value by 36: tree edge values are signed sums of right-hand sides on one side of a tree cut, plus signed non-tree edge parameters crossing it, and there are $12d\le36$ right vertices. Substitute distinct successive powers of 1000 for all independent parameters. Every tested sum or difference has coefficients of absolute value below 1000, so no nonzero linear form under consideration evaluates to zero, by successive reduction modulo 1000. The specialized labels have polynomial bit length.

Use target 2 at every internal label and 1 at every port. Summing the left equations gives zero total internal label sum, and each set of four ports sums to zero. Every label belongs to a vertex triple with distinct entries. Thus Lemma 1 applies whether or not $\Psi$ is satisfiable. There are $D=O(h+m)$ labels, and sorting the labels, counting negative triples and forming the conjugate partition all take polynomial time.

## 4. Counting the subsets

Start with all six orders of every left triple and no right triples. Each internal label then occurs twice on each axis. Given a subset with the prescribed margins, count at each left vertex how many orders have been removed, and at each right vertex how many have been added. On each edge the two counts agree because the total multiplicity of its label must be preserved. By connectivity they have one common value $c_v$ within the fragment of variable $v$.

For any port of constraint $Q$ the total multiplicity over the three axes must be three. Each incident variable contributes $3c_v$, because the port occurs at three right vertices in that fragment. Hence
$$
\sum_{v\in Q}c_v=1 .
$$
This makes the $c_v$ a solution of $\Psi$. Conversely, an inactive variable ($c_v=0$) has exactly one choice. In an active fragment ($c_v=1$) the one removed or added order at each vertex assigns its three entries bijectively to the axes. Internal label assignments must agree at the ends of each edge to preserve its multiplicity on each axis. Each port in this fragment must use the three axes once each across its three right vertices, since **no other active variable** touches that port.

These are precisely proper edge colorings by three labeled colors of the following cubic bipartite graph: start with $H$ and add for each black vertex a twin joined to its three neighboring subdivision vertices. Each added edge records the axis of the inherited port.

To count these colorings, at each black vertex and its twin, the two colors sent to any one common neighbor differ. Together the two vertices use every color twice. Thus the remaining edges from those three neighbors to their original white endpoints receive all three colors once each. Their colors give a proper edge coloring of the original prism $F$. Conversely for every such coloring, at each black vertex the two missing colors on each of its three incident edges can be distributed to the black vertex and its twin in exactly two ways: the two derangements of three labels, with the other row then forced. These choices are independent for the $4d$ black vertices.

The prism itself has $2^{4d}+8$ proper edge colorings. Across a rung, equal incoming horizontal colors allow either of the other two equal outgoing pairs, giving the adjacency matrix of $K_3$ on those states. Distinct incoming colors force their interchange. The trace of the $4d$th transfer power is $2^{4d}+2+6$. Each active fragment therefore contributes exactly $W_d$, and the constant numbers of active variables of each degree give (1).

## 5. Complexity consequences

To make the source reduction precise, start with any polynomial-time witness predicate for a $\#\mathsf P$ function, and construct its uniform polynomial-size Boolean circuit, with the instance hardwired and the witness as free input. A wire $u$ is represented by variables $u,\bar u$ constrained to sum to one. For each binary gate $w=f(u,v)$ introduce four fresh indicator variables $t_{ij}$ constrained to sum to one, and impose the three exact-one constraints
$$
\bar u+t_{10}+t_{11}=1,\qquad
\bar v+t_{01}+t_{11}=1,\qquad
\bar w+\sum_{f(i,j)=1}t_{ij}=1 .
$$
These enforce the truth table uniquely. Unary gates may repeat an input; constants and acceptance use unary constraints. Every witness has exactly one completion before acceptance is required. Thus the exact-one source has precisely the desired number of solutions, including when there are none. Equation (1) gives a single oracle call and division by a known positive integer of polynomial bit length. In particular positivity is $\mathsf{NP}$-hard by the same construction for existential witnesses.

For comparison, take two predicates with a common witness length (force padding bits to zero). Use one circuit on an additional selector bit, computing the first predicate for selector zero and the second for selector one. In one copy of the system add a unary constraint setting the selector to zero using its complement variable; in the other set it to one. Both copies have **identical** $m,h$, so (1) compares the original counts with the same positive factor. By the witness-count characterizations of $\mathsf C_{=}\mathsf P$ and $\mathsf{PP}$ this proves both hardness assertions.

For membership, $g_s$ itself lies in $\mathsf{GapP}$. By Jacobi–Trudi and the Frobenius characteristic, $[\lambda]$ is the signed sum, over permutations $\pi$ of the row indices, of permutation modules on ordered set decompositions of block sizes $\lambda_i-i+\pi(i)$; omit negative sizes. After cubing, the invariant dimension of each triple of permutation modules counts orbits of triples of ordered decompositions, equivalently nonnegative three-way arrays with the indicated one-way margins. Such arrays have polynomial-size unique encodings and can be verified in polynomial time. Separating the permutation signs gives a difference of two $\#\mathsf P$ counts. The zero and positive tests of the difference of two such functions are in $\mathsf C_{=}\mathsf P$ and $\mathsf{PP}$ respectively. $\square$

## Finite replay

Run `python3 verify-diagonal-kronecker.py` from this directory. The [script](verify-diagonal-kronecker.py) tests all 16 binary gates and both selectors, the independent active-coloring counts, and satisfiable and unsatisfiable joined systems. It checks all possible ordered zero triples in those instances, including repeated labels. This is a check of the construction, not a substitute for the general proof or an evaluation of huge character sums.

## References

1. C. Ikenmeyer, K. D. Mulmuley and M. Walter, [*On vanishing of Kronecker coefficients*](https://doi.org/10.1007/s00037-017-0158-y), computational complexity **26** (2017), 949–992. [Preprint, §§2–3](https://arxiv.org/pdf/1507.02955#page=15).
2. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint, §4.3](https://arxiv.org/pdf/2308.10214#page=7).

