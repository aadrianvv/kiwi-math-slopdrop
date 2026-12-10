# Word lemmas for the dense-cut proof

Use the signed [Ferroni Delannoy formula](https://arxiv.org/abs/2311.01397) grouped over chains of proper cyclic flats, as in [Fink–Shaw–Speyer, §§8–10](https://arxiv.org/html/2411.19521v2#S8). At degree $`i`$ of a rank-$`r`$, corank-$`c`$ matroid the word has $`h=c-i`$ horizontals H, $`k=r-i`$ verticals V and $`i-1`$ diagonals D. A flat $`F`$ is marked at elapsed time $`|F|-1`$ if the imbalance (completed V minus completed H) is at least $`d(F)=2r(F)-|F|`$; a D takes two elapsed units, so its midpoint does not change the imbalance. Use the signed restriction polynomial $`\bar g=(-1)^{m-1}g`$ for $`m`$ connected components. When a restriction has a coloop the word sum is zero as well: the full cyclic core is always marked and comparable to all its cyclic flats, and toggles. Empty factors have the usual weight one. In formulas write $`B_z(h)=\binom{z+h-1}{h}`$ for $`z\ge1`$.

## Proper-join factorization

Suppose $`T`$ is a proper cyclic flat of rank $`q`$, size $`2q+h-1`$, and every nonspanning subset of $`T`$ has nonnegative deficit. Group the signed chains by their last label $`F`$ not containing $`T`$, or by having no such label. For the former let $`S=F\cap T`$, $`s=r(S)`$, and let $`L=\mathrm{cl}(F\cup T)`$ be proper. All later labels contain $`L`$, which is cyclic, so the chains at which $`L`$ marks cancel by toggling $`L`$. The rank inequality gives

```math
d(L)\le d(F)+1-h-d(S).
```

To survive, $`F`$ must mark and $`L`$ must not. The imbalance can drop by at most $`h`$ between the scans. Thus equality holds in the displayed bound, $`d(S)=0`$, $`L=F\cup T`$, and its rank rises from $`r(F)`$ by exactly $`q-s`$. The lower scan has imbalance exactly $`d(F)`$; it must be a diagonal midpoint by parity since $`|F|-1`$ and $`d(F)`$ have opposite parity. There are exactly $`q-s-1`$ complete diagonals after finishing that crossed diagonal and before the unmarked cutoff at $`L`$, interleaved with all $`h`$ horizontal letters, and no vertical letters. The number of interleavings is $`B_{q-s}(h)`$.

The earlier word ends, before the crossed diagonal, at the corank-top endpoint of the restriction $`M|F`$: if its rank and corank are $`f,b`$, the completed word has $`f-b`$ verticals, no horizontals and $`b-1`$ diagonals. Earlier chosen labels are exactly the proper cyclic labels below $`F`$. The later word, beyond $`L`$'s cutoff, is the corank-top word of the free coextension of $`M/L`$; a cyclic label of $`M/L`$ lifts by adding the free coextension mark, increasing its size and rank both by one. The residual counts are $`r(M/L)+1-\mathrm{corank}(M/L)`$ verticals, no horizontals, and $`\mathrm{corank}(M/L)-1`$ diagonals, as required. Thus the product of those two signed-tail coefficients and the interleaving multiplicity, with the sign of the fixed label $`F`$, gives the group contribution. If there is no non-full label, toggle $`T`$ if marked. To leave it unmarked, the prefix through its scan must have all horizontals, no verticals and $`q-1`$ diagonals. This group has the same suffix rule at $`L=T`$, with multiplicity $`B_q(h)`$.

For a nonzero restriction top, the saturated $`S`$ is a union of components of $`M|F`$, by the crowding-equality criterion in the corank orientation (or directly by the componentwise degree bound). With $`D=F\setminus T`$ we get a direct sum of $`S,D`$ on $`F`$; exact ranks at the join then give a direct sum of $`T,D`$ on $`L`$. Both $`S,D`$ are cyclic in their restrictions, and $`D`$ is a cyclic flat of $`M`$. Conversely, with a proper exact exterior join $`L=D\cup T`$ fixed, every saturated proper cyclic flat $`S`$ of the cut gives this group at $`F=D\sqcup S`$; $`S=\varnothing`$ is allowed, as is $`D=\varnothing`$ (using the no-non-full-label group when both are empty). Summing at fixed $`D`$ gives the common cut factor

```math
B_q(h)-\sum_S(-1)^{m_S-1}B_{q-r(S)}(h)g_{r(S)}(M|S)
=g_q((M|T)^+)=A(T).
```

Here the sum uses nonempty proper saturated cyclic flats of $`M|T`$. The equality is the same word count in the rank-preserving free extension: it has $`h`$ horizontals, no verticals, and only the old saturated labels can mark. Group by their last marked label and use the same midpoint count. The other factors, including the sign of $`D`$, constitute $`K`$.

When $`T`$ is replaced by a cyclic spanning subset, retaining the rank and changing the budget accordingly, the allowable exterior joins and their contractions are unchanged. Indeed an exact join in the smaller matroid cannot have a deleted point in the closure of its exterior portion: since the retained cut spans, that would reduce the cut-rank increment below $`q`$. Conversely exactness and properness survive a spanning deletion, and after contraction by the join all the deleted points were internal. This gives the same $`K`$. The proper-join reasoning also applies to the signed chain sum of a disconnected restriction.

## Spanning-join counts

For the outer cut of size $`2q+1`$, at $`i=c-2`$, let $`e`$ count exterior points missing from $`F`$, and $`z=r-r(F)`$. If $`F\cup T`$ spans, substitution gives

```math
d(F)-k=2(q-s-z)+d(S)-1+e.
```

Submodularity gives $`q-s-z\ge0`$. For $`S=\varnothing`$, the exterior rank gives $`e\ge z-\tau`$, where $`\tau=r-r(E\setminus T)`$, so the right side is at least $`(q-z)+(q-\tau)-1>0`$ when the cut connectivity is at least two. The other candidates have exact ranks, and either $`d(S)=1,e=0`$ or $`d(S)=0,e=0,1`$. If $`e=1,d(S)=0`$, the top at the prefix vanishes unless $`S`$ is a union of components. In that case the rest of the prefix is cyclic and its rank plus $`r(T)`$ equals $`r`$; the complementary rank can increase by at most one on including the omitted exterior point, contradicting 3-connectivity. These candidates also vanish after a single interior deletion: if a saturated exact-rank boundary gained the deleted point in its closure, the enlarged boundary would have deficit $`-1`$ and be nonspanning in $`T`$, which is forbidden. When $`e=0,d(S)=0`$, the restriction's corank-top coefficient also vanishes: a split along $`S`$ would disconnect the original matroid across the entire exterior.

For $`d(S)=1,e=0`$ the scan has imbalance $`k`$ and is a diagonal midpoint. Its prefix is the signed corank-top of the restriction and the suffix uses $`z-1`$ diagonals and all $`h`$ horizontals, giving $`-B_z(h)p_F`$. For $`d(S)=0,e=0`$, let $`f,b`$ be restriction rank and corank, so $`k=f-b+1`$. In this case the marking scan is at an imbalance-$`k`$ vertex or an imbalance-$`(k-1)`$ diagonal midpoint. At the vertex, deleting the last V gives the restriction top with suffix $`B_z(h)`$; deleting the last D gives the shortened no-H prefix $`C_F`$ with the same suffix count. At a midpoint with no prior H the prefix is again the top; at a midpoint with exactly one prior H it is the ordinary signed penultimate $`P_F`$ with suffix $`B_z(h-1)`$. These are exhaustive by the imbalance budget. Removing the specified last letter does not alter earlier tests, since a proper cyclic flat of a cyclic restriction misses at least two points. The top contributions just shown to be zero can be dropped, so the signed group is

```math
-B_z(h)C_F-B_z(h-1)P_F.
```

The same local argument is used in the inner saturated restriction: the cut has size $`2s`$ at its one-H budget, so the same deficit arithmetic applies with its own rank gap. When using the shortened zero-H word the second midpoint contribution is absent. In the zero-H cyclic-core deletion whose cut still has deficit zero, the deficit identity has no minus-one slack: an inner spanning candidate has exact ranks, saturated cut boundary and no omitted exterior point.

## Comparison of the local factors

For $`|T|=2q+1`$, write $`A=A(T)=g_q((M|T)^+)`$ and $`A_x=A(T-x)`$. A saturated atom means a minimal nonempty saturated subset. Distinct atoms are either disjoint or have union $`T`$, by deficit submodularity and strictness on proper nonempty subsets of each atom. If one pair overlaps all pairs overlap and cover $`T`$: an atom disjoint from one of an overlapping pair would be contained in the other, violating minimality. By the local word count above a nonzero lower factor is a union of atoms of top one. Thus in the disjoint case $`A`$ is the Boolean quadratic in the gap $`q-\sum s_j`$, $`s_j`$ the ranks of the included atoms; in the pairwise-covering case it is $`\binom{q+1}{2}-\sum_j\binom{z_j+1}{2}`$, $`z_j=q-s_j`$. In a deletion with no surviving atom $`A_x=q`$, with exactly one $`A_x`$ is its rank, and with at least two $`A_x=0`$ by the Boolean linear difference.

The difference $`4A-\sum_x A_x`$ is $`q`$ with no atom, its rank with one, zero with two disjoint atoms, and zero when at least three disjoint atoms force all terms zero. With pairwise-covering atoms their complements are disjoint of sizes $`2z_j+1`$, and a retained atom deducts $`z_j`$ from $`q`$ on exactly $`2z_j+1`$ deletions. The difference is then $`q-\sum_jz_j\ge0`$. The same cases show that if all $`A_x=0`$ then $`A=0`$: only three or more disjoint atoms can give that situation.
