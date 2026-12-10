# A lowest-score deletion–contraction expansion with one changed interval

4 December 2026. Working identity in arbitrary rank and every degree. Unlike the mixed-Chern correction, its flag geometry is entirely that of the deletion. It is not a general sign result, since the terminal weight can be signed.

Let $`M`$ be connected and loopless, of rank $`r`$, and let $`p`$ be neither a loop nor a coloop, with connected deletion $`N=M\setminus p`$ and connected contraction $`K=M/p`$. Put $`k=r-i\ge1`$. Fix generic scores on $`N`$ and give $`p`$ a sufficiently low finite score. Write $`A(B)=\omega(B^+)`$ and $`s(B)=(-1)^{m_B-1}\omega(B)`$ for terminal top with its component sign. For each strict flag

```math
E_1<\cdots<E_k
```

of proper nonempty flats of $`N`$, retain its geometric weight $`m_N(E_\bullet)`$. In its ordinary intervals $`N_j=(N|E_j)/E_{j-1}`$, replace just the interval at the first $`j`$ for which $`p\in\mathrm{cl}_M(E_j)`$ by the rank-preserving extension on the same interval plus $`p`$, using $`M`$. If there is no such $`j`$, instead extend the terminal $`N/E_k`$ by $`p`$, using $`M/E_k`$. Then

```math
g_i(M)-g_i(M/p)=\sum_{E_\bullet}m_N(E_\bullet)\,
\bigl(\text{product of the changed ordinary factors and signed terminal}\bigr).
```

Subtract the standard deletion flag sum to get the corresponding exact formula for $`g_i(M)-g_i(N)-g_i(K)`$. The geometry is unchanged and the difference in each term is confined to one $`A`$-factor or to the terminal signed top.

## Proof

Use the [corrected Fink–Shaw–Speyer flag formula](https://arxiv.org/html/2411.19521v2#S4). For a flag $`F_1<\cdots<F_k`$ of $`M`$, the nested pieces have scores shifted by levels $`x_1>\cdots>x_k>0`$, with exterior level zero. Give $`p`$ score $`-L`$ with $`L`$ large. A transverse intersection is determined by independent ties; their equations are differences of two block levels, with generic constants from score differences. A basis of the tie equations is a spanning tree on the level blocks (including the exterior), since their normals are incidence vectors. The leading coefficient of $`L`$ in each level is $`0,1`$, or $`-1`$: a path in the tree goes through the level containing $`p`$ at most once; if both of its edges involve $`p`$, their $`L`$ contributions cancel. Thus the positive ordered levels are either all bounded, or an initial segment (say levels $`1,\ldots,m`$) is $`L+O(1)`$ while the rest are bounded.

### Unbounded intersections are exactly the first-singleton contribution

If some level is unbounded, the block of $`p`$ must be among the high blocks: obtaining an $`L`$ term requires an actual equality involving $`p`$, and a very low unboosted $`p`$ could not tie a point at nonnegative leading level. All old points of $`F_m-p`$ now have effective score $`L+O(1)`$, while $`p`$ itself and all other points have bounded effective scores. If $`p`$ lies in the span of those early points, it is a loop in its initial tie block, incompatible with a transverse intersection of the effective codimension-$`k`$ Chern support: each tied block must be a circuit of size one more than rank, as its non-coloop rank must equal the number of independent equalities there. Hence $`p`$ is a coloop of $`M|F_m`$, and so of the lower interval containing it. In a nonzero ordinary factor this interval must be the singleton $`p`$: a nontrivial restriction with a coloop is disconnected, and its free extension has zero rank-top by the series-connection rule.

If $`m>1`$, the levels of $`F_m-p`$ form a nonempty high group disconnected from all bounded effective-score levels in the actual tie graph. The singleton block of $`p`$ contributes only to the low effective-score group. Hence the tie graph cannot have rank $`k`$, contradicting transversality. Thus $`m=1`$ and the flag begins with the singleton $`p`$. By [the lowest-singleton localization](speyer-lowest-singleton-flag-localization-2026-12-04.md), these flags contribute exactly $`g_i(M/p)`$: contract the first singleton, whose ordinary factor is one. No bounded intersection with that singleton block is possible, because $`p`$ would then have no tie.

### Bounded intersections match deletion geometry

For bounded levels $`p`$ stays below every old point and, since $`N`$ spans, is a loop in the maximizing initial matroid. It contributes no independent tie. Thus replacing every $`F_j`$ by $`F_j-p`$ gives a strict flag of $`N`$ with the same tie geometry (a vanished singleton level would contradict the rank of the tie system). Removing one loop leaves the non-coloop rank, and therefore the effective Chern support test, unchanged. Lattice weights of the unchanged tie equations agree. Conversely the bounded solutions of each deletion flag lift unchanged once the flag lift is chosen.

There is exactly one lift having nonzero ordinary factors, apart from choices whose contributions are zero. If $`p`$ is inserted into a block **before** the first old flat which spans it, it is a coloop in that interval, forcing an ordinary factor zero unless its block is a singleton, already excluded in the bounded case. If the first old flat spans $`p`$, it cannot be a flat of $`M`$ without it, so insertion is compulsory there. Subsequent flats include $`p`$, are genuine closure lifts, and contractions coincide with the old interval minors since $`p`$ was already spanned. If no lower flat spans $`p`$, the only viable lift leaves it in the terminal. This proves the claimed exact expansion.

For degenerate scores choose a generic perturbation first; the finite polyhedral tie patterns ensure one common sufficiently negative $`L`$ works for all flags. No sign claim for the resulting difference is made here.

## A common-coloop reduction, beyond parallel specialization

Suppose there is a point $`p`$ with connected $`M/p`$ such that, for every terminal flat $`H`$ of a negative contributing flag (meaning its signed top is negative and all ordinary local factors are nonzero), $`p\in H`$ and $`p`$ is a coloop of $`M|H`$. Then

```math
g_i(M)\ge g_i(M/p).
```

Indeed $`p`$ is also a coloop of whichever lower interval contains it, so a nonzero ordinary factor forces that interval to be a singleton. Giving $`p`$ the lowest score eliminates bounded intersections with such a singleton anywhere in the flag. All remaining negative terms are among the first-singleton-$`p`$ terms, which sum exactly to $`g_i(M/p)`$ by the localization proof; every other contributing term is nonnegative. This is a geometric sign reduction; it does not require that $`p`$ admit a parallel specialization. A useful case is a family of independent negative terminals sharing a point, even when the double-attachment condition of the other recent theorem fails.

In particular on the high-rank side with $`r=c+1`$, this proves antepenultimate nonnegativity in the stated class, since $`M/p`$ is balanced and $`i=c-2`$. The rank-reduction inequality itself is arbitrary-degree and arbitrary-imbalance. The connected deletion assumption used for the displayed deletion–contraction expansion is unnecessary for this corollary. Connectedness of the contraction is automatic in the 3-connected setting, and keeps its global component sign positive.

The exact two- and three-flag replay reproduces deletion geometry, the single changed interval, and the final difference on 55 binary deletion/contraction pairs. Some individual flag differences are actually negative, so they cannot all be certified by ordinary top monotonicity alone. A broader numerical search tested 5,166 single-element pairs in 3-connected high-rank uncrowded binary inputs of rank up to eight, without finding a negative total deletion–contraction remainder at the antepenultimate degree. This numerical result is not an inequality proof.

For the common-coloop result, an exact rank-seven/corank-six example has binary columns
    [111,108,64,9,106,124,107,103,115,60,52,41,102].
Its two potentially negative terminals (masks 4669 and 6937) are dependent, and neither is in the independent doubly attached class; both have the point of mask 16 as a restriction coloop. The 3-connected matroid is strictly uncrowded. Its exact antepenultimate is $`g_4=126`$ and contraction of the common point gives a balanced matroid with $`g_4=50`$. This checks the intended weaker restriction-coloop hypothesis rather than only common membership of independent terminals.
