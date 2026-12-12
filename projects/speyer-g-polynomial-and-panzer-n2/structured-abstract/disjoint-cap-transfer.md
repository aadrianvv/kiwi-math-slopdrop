# Disjoint-cap transfer for the abstract ticket construction

Let $`B`$ be a simple rank-$`b`$ matroid, with distinct rank-two lines $`H_i`$. Branch $`i`$ has two chunks and one labelled point of $`H_i`$ for each element; point labels are all distinct across the branches. For a selected branch subset $`S_i`$ put $`p_i=\min(2,|S_i|)`$. Give it no central kernel unless one chunk supplies at least two elements and the other is nonempty. If the opposite chunk is a singleton, the kernel is its label; if both chunks supply at least two elements, the kernel is $`H_i`$. Define the rank as $`\sum_i p_i+r_B(\bigcup_i K_i)`$. The generic version replaces the central rank by the minimum of $`b`$ and the number of tickets (one for a point, two for a line). Assume at least $`b+1`$ branches and two or more elements in each chunk.

For the **pure** case assume every selection of fewer than $`b`$ tickets is independent centrally and any deficient selection of at least $`b`$ tickets is contained in some central hyperplane containing no whole local line. For the **distinct-plane** case use $`b=3`$, with no further conditions. Below a relevant hyperplane is a central hyperplane containing a deficient generic basis's tickets.

## Rank and cuts

The rank rule is a matroid rank function. For a direct diminishing-returns check, consider insertion in one branch. A zero marginal cannot have increased the private rank. If the kernel is unchanged at a branch subset of size at least two, it also stays unchanged on any larger branch subset: when inserting into a chunk, this follows by distinguishing whether the opposite chunk contributes 0, 1, or at least 2 and whether the insertion chunk already has 2 elements. If the smaller update adds a point $`q`$ to the empty kernel, then the larger update is either trivial, adds that same point, or changes the old one-point kernel into $`H_i`$, with its old point distinct from $`q`$. If the smaller update changes a point to $`H_i`$, the larger old kernel contains that point and the larger new kernel is contained in $`H_i`$. In all cases a smaller zero marginal gives a larger zero marginal by monotonicity of closure, and marginals are always 0 or 1. This proves submodularity, and normalization and monotonicity follow from the rule. The same argument applies to the generic case, using a truncation of the direct sum of the lines.

For a hyperplane $`P`$, set $`Y_P`$ to be the union of the whole branches with $`H_i\subseteq P`$, and the opposite chunk plus its recognized point in each branch that has a point in $`P`$ but not a whole line in $`P`$. The latter point is unique by simplicity. Let $`m_P`$ count all branches contributing to $`Y_P`$. The rank bound gives $`x(Y_P)\le 2m_P+b-1`$. On a generic basis there are exactly two private elements per branch in the rank count, and exactly $`b`$ central tickets: the counts follow from attaining rank $`2t+b`$ and independence. For an eligible line branch its contribution to $`x(Y_P)-2m_P`$ is at most the number of selected tickets that it can count towards $`P`$: at most one, possible only when the recognized singleton occurs and an opposite-chunk pair occurs. A full branch contributes exactly its ticket count. Hence a strict violation means surplus exactly one and all $`b`$ selected tickets in $`P`$; conversely, that condition gives a strict violation. At $`b=3`$, a nonindependent three-ticket selection is contained in a rank-two line because any two tickets have rank two. The pure assumptions give the same conclusion for $`b`$ tickets. Thus the generic basis vertices satisfying all cuts are exactly the actual basis vertices. The full actual rank is $`2t+b`$: in the pure case the whole-line collection cannot be deficient under the purity hypothesis, and in rank three two distinct whole lines span.

A vertex violating the $`P`$-cut has every different cut's slack at most $`-1`$, in the convention that positive slack violates. In the pure case $`b-1`$ common counted tickets would be independent and span both hyperplanes. In the rank-three case $`P,Q`$ meet in at most one rank-one direction, and cannot share two counted tickets: with a full branch only a point from that branch in $`P\cap Q`$ can be counted by $`Q`$; distinct branches cannot use that same point. Consequently the sum of any two different slacks is everywhere at most zero on the generic polytope.

## Indicator and marked faces

Let $`G`$ be the generic base polytope and $`\ell_P=x(Y_P)-2m_P-b+1`$. Intersecting $`G`$ with all $`\ell_P\le0`$ introduces no new vertices. Indeed, at a prospective new vertex, in the relative interior of its original minimal face $`F`$, active cut functions vanish there. If there are two active cut functions then their sum is identically zero on $`F`$, because it is nonpositive there and vanishes at a relative interior point. Hence active functions have rank at most one as linear constraints on $`F`$. A new vertex can therefore occur only in the relative interior of an original edge crossing an integral cut. But along an edge of a matroid base polytope a subset sum changes by at most one between its endpoints, so there is no such crossing. The intersection is exactly the actual base polytope $`M`$.

Write $`C_P=G\cap\{\ell_P\ge0\}`$ and $`S_P=G\cap\{\ell_P=0\}`$. The cap indicator identity is

```math
\mathbf 1_M=\mathbf 1_G-\sum_P(\mathbf 1_{C_P}-\mathbf 1_{S_P}).
```

It follows from pairwise disjointness of the strict caps, and continues to hold after restricting to either face $`x_e=0`$ or $`x_e=1`$ (where the latter is projected off the fixed coordinate for contraction). An integral subset-sum cut does not in general preserve matroidality. A square example is the base polytope of $`U_{1,\{a,b\}}\oplus U_{1,\{c,d\}}`$: cutting at $`x(\{a,c\})=1`$ creates a diagonal between $`\{a,d\}`$ and $`\{b,c\}`$, not a single basis exchange. No matroidality of $`C_P`$ or $`S_P`$ is used below.

## One-hyperplane matroids and exact valuation

Work over an infinite field in dimension $`b`$, fix a linear hyperplane $`P'`$, and prescribe just the incidences on $`P`$: put each full eligible line in $`P'`$, put each recognized point in $`P'`$ and span its line with a free vector, and let every other line have two free generators. Within the lines place the other distinct labelled directions generically. For any one generic basis's collection of $`b`$ tickets this configuration has rank $`b`$ unless all tickets count toward $`P`$. To check this by a nonzero-minor argument, represent every two-ticket line kernel by two independent generators, including the recognized point if present. A one-ticket kernel uses the designated point, if recognized, and otherwise can use any unconstrained generator of that line (this specialization suffices to witness a nonzero determinant). Thus the mandatory representatives in $`P'`$ are exactly the counted tickets. If at most $`b-1`$ representatives are mandatory in $`P'`$, choose them to be independent there and extend to a basis of the ambient space for the other representatives. The determinant for this ticket collection is then not identically zero in the parameters. There are finitely many collections, so all these determinants are simultaneously nonzero for generic parameters; the distinctness and line requirements are also open and can be added to the same finite list. When all tickets count toward $`P`$, deficient rank is forced. This proves that the resulting ticket matroid's abstract two-chunk construction $`M_P`$, which is a matroid by the first rank proof, has precisely the generic bases with $`\ell_P\le0`$. The single-cut case of the integrality argument identifies its polytope with $`G\cap\{\ell_P\le0\}`$.

In particular $`\mathbf 1_{C_P}-\mathbf 1_{S_P}=\mathbf 1_G-\mathbf 1_{M_P}`$. This identity uses genuine matroid polytopes on the right, so the linear signed $`g`$-valuation $`g^\circ(N) = (-1)^{c(N)-1} g_N`$ (see [Fink–Shaw–Speyer v2, §6](https://arxiv.org/html/2411.19521v2#S6)) gives the exact sign-corrected transfer

```math
g^\circ(M)=g^\circ(G)-\sum_P\bigl(g^\circ(G)-g^\circ(M_P)\bigr).
```

Unsigned subtraction $`g_M = g_G - \sum_P(g_G - g_{M_P})`$ applies only after verifying that the component counts $`c(\cdot)`$ have matching parity across all terms (and likewise for the marked deletion/contraction faces below; loop/noncoloop hypotheses ensure faces are nonempty, not by themselves that component signs agree).
Fixing a coordinate to 0 or 1 restricts the indicators to deletion or contraction polytopes, respectively. If the mark is neither loop nor coloop in all the models, no empty face arises and these are the ordinary minors. Applying the same identity to both gives

```math
\Delta_e(M)=\Delta_e(G)-\sum_P\bigl(\Delta_e(G)-\Delta_e(M_P)\bigr).
```

Here, as for the absolute identity, $`\Delta_e`$ is to be read with $`g^\circ`$ in place of $`g`$ in each of its three terms, or with $`g`$ once the component-count parities have been checked to agree across all terms on both faces.

These identities do not determine the sign of the individual differences or show that the geometric branch count formulas in the working drafts compute them.
