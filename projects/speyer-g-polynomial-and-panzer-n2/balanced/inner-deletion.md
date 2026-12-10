# The inner deletion identity for arbitrary saturated spanning boundaries

Work in the setting of a 3-connected matroid $`M`$, high-rank orientation $`r\ge c`$, and a proper cyclic flat $`T`$ of rank $`q`$, size $`2q+1`$, all of whose nonspanning subsets have nonnegative deficit. Fix a proper cyclic flat $`F=(E-T)\cup S`$, $`S=F\cap T`$, with $`d(S)=0`$ and $`z=r-r(F)=q-r(S)`$. Write $`R=M|F`$, rank $`f`$, corank $`b`$, $`s=r(S)`$, $`k=f-b+1=r-c+2`$. Use signed coefficients $`\bar g_j(A)=(-1)^{m_A-1}g_j(A)`$ for loopless coloopless matroids, with $`m_A`$ the number of components, and zero when there is a coloop. The signed Delannoy word sum gives this value also for a coloop matroid: its cyclic core is comparable with all cyclic flats, always marks, and toggles. Define

```math
P_F=\bar g_{b-1}(R),\quad J_F=\sum_{x\in S}\bar g_{b-1}(R-x),\quad
C_F=\text{signed contribution to }P_F\text{ from words with their only H last}.
```

Thus $`C_F`$ is the signed no-H shortened word sum to $`(b-1,f)`$, retaining all proper cyclic flats of $`R`$. All scans fit this shortened word since $`R`$ is cyclic. Then

```math
J_F-C_F=2P_F. \qquad (I)
```

Moreover, if the inner strict spanning groups are $`G=(F-S)\cup S'`$ proper cyclic in $`R`$, $`d(S')=1`$, $`f-r(G)=s-r(S')`$, set $`p_G=\bar g_{r(G)-k}(M|G)`$. The inner saturated spanning groups $`H`$ have the same description but $`d(S')=0`$. Then

```math
C_F=-\sum_{G\ \mathrm{strict}}p_G-\sum_{H\ \mathrm{saturated}} C_H. \qquad (II)
```

These proper cyclic flats of $`R`$ are also cyclic flats of $`M`$. Each $`H`$ is another saturated spanning boundary in $`M`$, with smaller restriction and with the same definition of $`k`$; thus $`C_H`$ is defined by the same rule.

## 1. Local groups and two endpoint shapes

The slice at $`S`$ has cut connectivity $`\lambda_M(T)\ge2`$ in $`R`$, since $`F-S=E-T`$ and $`f=r-q+s`$. The rank of $`S-x`$ is still $`s`$ for any $`x\in S`$: otherwise removing the coloop gives a nonspanning negative deficit. The inner cut therefore has the same connectivity after deletion. Both $`S`$ and all lower saturated cuts are cyclic flats: a restriction coloop would lower deficit below zero on removal, and an extra flat-closure point within a nonspanning boundary similarly makes deficit negative.

For the original inner $`R`$, use the cut $`S`$ of size $`2s`$ (horizontal budget 1 at degree $`b-1`$); for a cyclic $`S-x`$, use that $`2s-1`$-point cut (horizontal budget 0). The proper-join groups factor through the free-extension rank-top of the cut restriction, as in the [dense-cut factorization](dense-word-lemmas.md#proper-join-factorization); that proof of proper joins applies to the signed chain sums even when the ambient restriction is disconnected. In the shorter no-H sum $`C_F`$, all proper-join groups toggle: the cut $`S`$ itself marks, and a proper cyclic join above a marked last non-full flat has deficit at most that of that last flat, by submodularity and nonnegative deficits on subsets of $`S`$. There is no horizontal drop to prevent the upper mark.

For a spanning join, the exact formula $`d(G)-k=2(s-r(S')-z')+d(S')-1+e'`$ applies on both sides, $`S'`$ the intersection with the cut, $`e'`$ exterior points omitted, and $`z'=f-r(G)`$. Cut connectivity at least two eliminates the empty boundary. Thus the remaining groups are strict with all exterior points, or saturated with zero or one exterior point omitted. The latter one-omission groups have zero signed top: the top crowding-equality criterion would force $`S'`$ to be a union of components, and then the remaining union $`D`$ of exterior components has $`r(D)+q=r(M)`$ by exact ranks in the two joins. Its complement in $`M`$ is $`T`$ plus the one omitted point (or also the already deleted boundary point, still in $`T`$), contradicting 3-connectivity. For a saturated group containing all exterior, its top similarly vanishes: the same decomposition would now disconnect $`M`$ across the entire exterior. This uses that the exterior is nonempty and the boundary lies inside the nonspanning part of $`T`$. The argument is unchanged under a single deletion if the group lifts unchanged; a new saturated group cannot gain the deleted point in its closure, because that would give a nonspanning negatively deficient boundary.

For an inner strict group $`G`$ the no-H weight is $`-p_G`$ and the one-H weight is $`-z' p_G`$. For an inner saturated group $`H`$, its top has just been seen to vanish. Using the three scan positions as in the [spanning-join count](dense-word-lemmas.md#spanning-join-counts), its one-H weight is $`-z'C_H-P_H`$ and its no-H weight is $`-C_H`$. In the no-H midpoint before all verticals are used, the prefix top vanishes; at the all-vertical vertex the last D leaves the shortened prefix; with one H at the midpoint the prefix is the penultimate. This also proves (II). Here each $`P_H,C_H`$ belongs to the outer-saturated restriction $`M|H`$, of corank $`b-z'`$, and all uses are at the corresponding degree one below its corank.

## 2. Deletion identities even when $`S-x`$ is not cyclic

For a cyclic $`S-x`$, the strict spanning groups in the deletion are exactly the old strict groups avoiding $`x`$ and the old saturated groups containing $`x`$ with that point removed. Taking closure in $`R`$ proves this correspondence: if the closure gains $`x`$, the boundary deficit drops by one (its rank cannot increase beyond the exact spanning rank condition), so a strict deletion group lifts to a saturated old one; a saturated deletion group cannot gain $`x`$. Conversely deleting $`x`$ in a saturated boundary preserves rank, and if the new restriction gains a coloop its signed top is zero; otherwise it is the described strict group. Moving $`x`$ outside either old boundary preserves the group and its restriction.

If $`S-x`$ is not cyclic, its deficit is one and has exactly one coloop $`y`$: stripping two would create negative deficit. Its cyclic core $`S_0=S-\{x,y\}`$ is saturated of rank $`s-1`$ and flat in $`R-x`$; the pair $`\{x,y\}`$ is a cocircuit in $`R|S`$. The free-extension rank-top local factor for $`S-x`$ is zero, since its extension is balanced and contains this proper saturated subset. To compute the deletion's signed top, group using the true cyclic cut $`S_0`$ with zero horizontals. All proper joins cancel as for $`C_F`$. The only possible spanning group has exact ranks, boundary of deficit zero in $`S_0`$ and no missing exterior point relative to $`S_0`$: the exact deficit identity for a saturated cut at the **full vertical budget $`r-\mathrm{corank}`$** has no minus-one slack, so these conditions follow directly. In particular it contains $`y`$. With respect to $`S-x`$ its boundary then has deficit one and exact ranks (adding the coloop $`y`$ increases boundary rank by one). Conversely every formally predicted strict group containing $`y`$ is of exactly this type.

The apparently omitted groups are precisely the old strict groups avoiding both $`x,y`$ and the old saturated groups avoiding both $`x,y`$, with their prospective no-H weights $`-p_G`$ or $`-C_H`$. Indeed any saturated subset of $`S`$ containing one member of the pair must contain both: otherwise that member is a coloop of the restriction and its removal makes deficit negative. Thus a saturated-to-strict conversion always retains $`y`$, and every old surviving saturated group lies in the omitted family. If the omitted family is nonempty, $`L=(F-S)\cup S_0`$ is a cyclic flat of rank $`f-1`$ and is an old saturated spanning group. To see it, join any member of the omitted family with the cyclic $`S_0`$. Exact ranks with $`S`$ give the increment prescribed by rank in $`S`$; the join cannot add either $`x`$ or $`y`$ because either raises the rank in $`S_0`$ by one. If the omitted member is $`L`$ itself, the assertion is already known. The proper omitted groups below $`L`$ are exactly the inner spanning groups for the no-H shortened sum $`C_L`$ at cut $`S_0`$, by their exact ranks. By (II), which was proved directly from paths without using deletions, their sum is $`C_L`$; the omitted group at $`L`$ itself contributes $`-C_L`$. Thus the omitted terms cancel, so the formal deletion group accounting is valid also in this case.

## 3. Averaging proves (I) by induction

The proper-join factor in $`R`$ is a free-extension rank-top of the saturated $`S`$, of size $`2s`$. Its nonempty inclusion-minimal saturated proper subsets are pairwise disjoint (submodularity, since no subset of $`S`$ has negative deficit). The Boolean rank-top formula gives its value $`s`$ if there is no atom, the atom rank if exactly one, and zero if at least two. The smaller free-extension tops of $`S-x`$, of size $`2s-1`$, are 1 exactly when $`x`$ meets every proper atom, otherwise zero, by the balanced top criterion. In particular this counts the noncyclic $`S-x`$ as zero. Consequently the sum of all smaller local factors is twice the original local factor. The proper-join part of $`J_F-2P_F`$ vanishes (the exterior factor is common for the cyclic cuts; the noncyclic cases have zero proper part by §2).

An old strict group with rank gap $`z'`$ survives $`2z'+1`$ deletions, so its contribution to $`J_F-2P_F`$ is $`-p_G`$. An old saturated group $`H`$ of gap $`z'`$ survives unchanged on $`2z'`$ deletions outside its boundary, with weight $`-C_H`$; its inside-boundary conversions contribute $`-J_H`$. Its net in $`J_F-2P_F`$ is therefore $`2P_H-J_H`$. Subtracting (II) yields

```math
J_F-C_F-2P_F
=-\sum_{H\ \mathrm{inner\ saturated}} (J_H-C_H-2P_H).
```

All $`H`$ have smaller ground set and are saturated spanning groups in the original $`M`$. Induction proves (I).
