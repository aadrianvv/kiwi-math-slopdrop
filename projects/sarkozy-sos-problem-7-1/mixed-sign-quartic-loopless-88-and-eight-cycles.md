# Loopless quartic residuals: $`c\ge88`$, and no eight-edge graph for $`c\le92`$

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3e.md)

## Statement (added in the verification campaign)

This concerns the opposite-pair quartic case of [Sárközy–Sós (1997), §7, Problem 7.1, p. 145](https://users.renyi.hu/~sos/1997_On_additive_representation_functions.pdf#page=17). Let $`a,b`$ be coprime positive integers, let $`A\subseteq\mathbb Z_{>0}`$ be infinite, and let $`R(n)`$ be the number of **ordered** quadruples $`(x_1,x_2,y_1,y_2)\in A^4`$ with $`ax_1+ax_2-by_1-by_2=n`$. Suppose $`R(n)=c`$ for all sufficiently large $`n`$, with $`c`$ a finite positive integer, and suppose the *loopless hypothesis*: $`a`$ is even, or $`a`$ is odd and $`A`$ omits some residue class modulo $`a`$. Then:

1. $`4\mid c`$ and $`c\ge88`$ (so $`c\in\{88,92,96,\dots\}`$). The bound $`c\ge80`$ and the divisibility are proved in [the structural note](quartic-loopless-structural-proof.md); this note excludes $`80`$ and $`84`$.
2. If $`c\le92`$, then for every sufficiently large $`k`$ in the loopless progression, the residual graph of $`h(k)`$ (defined in the structural note) is empty, a single four-cycle, or a single six-cycle; in particular it never has eight edges, and $`B(M)\le4`$ for every represented sum $`M`$ in the progression.

For $`(2,2,-3,-3)`$ the hypothesis holds automatically ($`a=2`$), so $`c\ge88`$ is an unconditional necessary condition there. **Neither statement shows that an eventual constant exists, and neither excludes $`c=88`$ or $`c=92`$.** For odd $`a`$ the results are conditional on $`A`$ omitting a residue class modulo $`a`$.

Follow-up to [Quartic structural experiments](quartic-loopless-structural-proof.md). Let $`a,b`$ be coprime positive integers. Use its loopless progression (available if $`a`$ is even, or if $`a`$ is odd and $`A`$ omits a class modulo $`a`$). Keep its notation $`R,g,h,B(M)`$, and let $`l(k)`$ count the distinct positive labels of the residual graph at $`k`$. The ordered count $`R(n)`$ is assumed eventually equal to the positive integer $`c`$.

## Eight extra tuples rule out 80 and 84

Work under $`c\in\{80,84\}`$ and use the two progressions obtained in “Fixed-step progressions required at $`c=80`$ or $`84`$” in the linked note. Write their positive step as $`\delta=bd/a`$, their entries as $`X_i,Y_i`$ for $`0\le i\le2`$, and the sum of the two minimal negative anchors as $`M_0=p+q`$. The three minimum-pair graphs at the $`X_i`$ have sizes 4, 6, 4 in unordered edges. The same holds for the $`Y_i`$. Also $`T_p(X_0)=T_q(X_0)=X_1`$ and $`T_p(X_1)=T_q(X_1)=X_2`$. The note counts at least 80 ordered tuples at $`n=a(X_2+Y_0)-bM_0`$ that have some $`X_i`$ or $`Y_i`$ in a positive slot.

In the six-cycle at $`X_1`$, the two edges adjacent to $`p-q`$ are $`(p+d)-q`$ and $`p-(q+d)`$. Write the remaining vertices as $`p+f,q+e`$; $`e,f>0`$ and neither equals $`d`$. The edge sums, less $`M_0`$, in cyclic order are

```math
0,\ d,\ d+e,\ e+f,\ d+f,\ d.
```

There are two double sums and no triple sum. The second double sum must be $`d+e=d+f`$, so $`e=f`$. The value $`p+d+e`$ is not in $`A`$: pairing it with $`q`$ would give a third edge at sum $`M_0+d+e`$.

Put $`\eta=be/a>0`$. The labels of the two edges with sum $`M_0+d+e`$ equal $`X_2+\eta`$. Those edges also show $`T_p(X_2)=T_q(X_2)=X_2+\eta`$. The minimum-pair graph at $`X_2`$ is a square, so the opposite edge gives $`X_2+2\eta\in A`$. The value $`p+2d+e`$ is not in $`A`$: with $`q`$ and label $`X_2+\eta`$, it would give a new edge of the square at $`X_0`$, whose four edges are already $`p-q,(p+d)-q,p-(q+d),(p+d)-(q+d)`$.

Take $`Y_0`$ arbitrarily far beyond this fixed $`X`$-configuration. By high binary evenness the witness $`(Y_0,p+e)`$ at $`aY_0-b(p+e)`$ has a distinct alternative $`(W,P)`$. If $`W=Y_1`$ or $`Y_2`$, then $`P=p+e+d`$ or $`p+e+2d`$, both forbidden. Also $`W\ne Y_0`$, and $`W\ge Y_0+(b/a)(\min A-p-e)`$ makes $`W>X_2+2\eta`$. The two tuples at $`n`$ with positive and negative pairs

```math
(X_2+\eta,W;\ P,q), \qquad (X_2+2\eta,W;\ P,q+e)
```

therefore use none of the six designated positive coordinates. They have different smaller positive coordinates, and their negative coordinates belong to opposite residue classes because $`P\equiv p+e\pmod a`$. Both slot swaps thus give four distinct tuples in each case. The total is at least 88, contradicting either candidate.

## For $`c\le92`$, every nonempty high loopless residual graph is a single square or six-cycle

By the anchored inequalities in the structural note, at every high loopless $`k`$ with $`h(k)>0`$ we have

```math
c\ge4h(k)+8l(k),\qquad l(k)\ge3,\qquad 4\mid h(k).
```

Thus $`h(k)\le16`$. For any represented negative sum $`M`$ in the progression, anchoring at an arbitrarily high post-gap $`u\in A`$ gives $`h(au-bM)\ge 2B(M)+4`$; consequently $`B(M)\le6`$. The gap can be chosen to work for any fixed finite list of sums, and to make every label at each such anchor at least $`u`$.

Suppose now that $`h(k)=16`$ at some high loopless level. There are exactly three labels, since four would force $`c\ge96`$. Each vertex has degree two: its degree is positive and even, and each label can occur at most once at that vertex. There are eight edges, and each label is used at most three times by $`B(M)\le6`$. There cannot be two squares. In a square with at most three available edge sums, the repeated sum must appear on opposite edges and be the arithmetic mean of the other two. Thus two squares would both repeat the same sum and use it at least four times. Hence the graph is a single eight-cycle with label multiplicities $`3,3,2`$.

### Classification of that eight-cycle

Use colors $`0,1,2`$ for the labels, with color $`2`$ used twice. Up to rotation, reversal, and exchange of $`0,1`$, the proper cyclic words are

```math
01010212,\quad 01012012,\quad 01012102,\quad 01021012.
```

One can obtain the list by putting the two occurrences of 2 at cyclic distance 2, 3 or 4 and filling both gaps alternately with 0 and 1, three times each. If $`\Delta_j`$ is the alternating count of color $`j`$, the sums $`L_j`$ of its edges satisfy $`\sum_j\Delta_jL_j=0`$. For each of the middle two words this would make two distinct sums equal. For the other two, after translation and a nonzero signed scaling the sums $`L_0,L_1,L_2`$ can be taken as $`(0,-2,1)`$ and $`(0,-2,-1)`$, respectively. Starting at vertex value 0 and walking by $`z_{i+1}=L_{w_i}-z_i`$:

| Word | First-side vertices | Second-side vertices | Number of pairs with allowed sum |
| --- | --- | --- | --- |
| 01010212 | $`0,-2,-4,-3`$ | $`0,2,4,1`$ | 8 |
| 01021012 | $`0,-2,-3,-1`$ | $`0,2,1,-1`$ | 10 |

The ten-pair option is impossible: every listed pair whose sum matches an available label is an actual edge. Normalizing the minima of both sides separately, the only eight-edge graph has both sides of the shape $`\{0,1,2,4\}`$ and its three sums at offsets $`2,4,5`$, or the reflected shape $`\{0,2,3,4\}`$ with sums at offsets $`3,4,6`$. All offsets are multiplied by a common step $`e>0`$. The step is an integer multiple of $`a`$, since both configurations have a pair of vertices at distance $`e`$ on one side.

### Two simultaneous post-gap anchors rule it out

In either shape write $`M_*=p_0+q_0`$ for the sum of the two side minima of this graph. One triple sum $`M_\mathrm{large}=M_*+4e`$ has three edges with the first-side vertices in progression of step $`2e`$; the other triple sum $`M_\mathrm{small}`$ has them in progression of step $`e`$. Specifically $`M_\mathrm{small}=M_*+2e`$ in the first shape and $`M_*+6e`$ in the reflection. Both have $`B(M)=6`$.

Choose one sufficiently high $`u\in A`$ after a gap long enough for both sums. Both anchored graphs then have $`h=16`$, and in each the least label is $`u`$, used on three edges. This rules out the reflected anchored shape: in that shape the least sum has just two edges. In the nonreflected shape the three edges of the least sum have first-side vertices spaced by the shape step. Therefore the shape steps of the two anchored graphs are $`2e`$ and $`e`$, respectively. Their positive label offsets from $`u`$ are respectively $`\{0,4be/a,6be/a\}`$ and $`\{0,2be/a,3be/a\}`$.

But the original graph contains both $`p_0+2e`$ and $`q_0+4e`$ in either shape. This pair has sum $`M_\mathrm{large}+2e`$, so the label $`u+2be/a`$ supplied by the small-step anchor creates an extra edge at $`au-bM_\mathrm{large}`$. This contradicts the three-label list at the large-step anchor.

Hence $`h(k)\ne16`$ for any sufficiently high loopless $`k`$. The only positive possibilities are $`h=8,12`$, each a single even cycle. Anchoring again also improves $`B(M)\le4`$ for all represented sums in this progression. This does not yet rule out $`c=88,92`$: in particular a six-cycle with five distinct labels now fits the bound $`c\ge4h+8l`$.

## Prior work and what is new (verification campaign)

No earlier treatment of eventual constants for the opposite-pair quartic $`(a,a,-b,-b)`$, or of the benchmark $`(2,2,-3,-3)`$, was located (searches in the [report](../../review/reports/p3e.md)). Rué's theorem on repeated coefficients ([Rué 2013, Thm. 1](https://doi.org/10.1016/j.ejc.2013.05.017)) excludes positive lists whose multiplicities share a factor, by a generating-function argument that does not extend to mixed signs; it does not decide this case. The divisibility $`4\mid c`$ uses the classical diagonal-pairing parity argument (as for $`a+a'`$, cf. [Dirac 1951](https://doi.org/10.1112/jlms/s1-26.4.312) and [Rué–Spiegel 2020, §1](https://arxiv.org/abs/1802.07597)). The residual-graph method, the anchored inequality $`c\ge4h+8l`$, the bound $`c\ge88`$ and the eight-edge exclusion are the contribution of these two notes. They are partial necessary conditions on a problem that remains open for this form.

## Reproducibility (verification campaign)

The proofs use no computation; the eight-cycle classification is done by hand. `python3 checks/p3e_eight_cycle_check.py` (SANITY-ONLY, standard library, under 1 s; see [`checks/REPLAY-P3e.md`](checks/REPLAY-P3e.md)) re-enumerates the four proper cyclic words with their alternating counts, re-derives the two rows of the walk table, and finds by brute force (coordinates up to 14) that the only eight-edge single-cycle graphs with sum multiplicities $`3,3,2`$ are the two stated shapes up to scaling.
