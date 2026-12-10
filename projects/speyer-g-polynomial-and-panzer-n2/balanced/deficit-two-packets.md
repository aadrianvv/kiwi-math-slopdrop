# Balanced antepenultimate degree: exact cancellation of balanced terminal components at deficit two

Let (M) be connected of rank (r) on (2r) elements, with two disjoint bases (I_1,I_2), and write (d(X)=2r_M(X)-|X|). Then (d(X)\ge0). Use superincreasing positive displacements with the two given greedy bases. Let (W(H)) denote the sum of the two unsigned terminal coefficients: for each (F<H), multiply the two-ray weight by (A(M|F)A((M|H)/F)), where (A(N)=\omega(N^+)), and also sum over the two displacements.

## 1. Exact formula at a deficit-two terminal

For (d(H)=2), either (M|H) is uncrowded (every nonempty subset has (dge1)), or (W(H)=0). Indeed any contributing first flat (F) forces both lower intervals to be strict of deficit one: each deficit is at most one, they sum to two, and nonzero top of the free extension forces every nonempty subset of each interval to have deficit at least one. Their rank lower bound then shows (H) is uncrowded.

In an uncrowded (H) of deficit two, the eligible first flats are exactly the maximal deficit-one sets of (M|H), each with ordinary factor one. To see the characterization, for a deficit-one flat (F), the interval (H/F) has all nonempty deficits at least one exactly when no strict superset of (F) inside (H) has deficit one. Since (d(H)=2), any two intersecting deficit-one sets have union and intersection both deficit one, so maximal such blocks are pairwise disjoint. They cover (H) (start with singletons). Each is a flat because a proper closure enlargement would lower its deficit. Denote the partition by (\mathcal F(H)).

For each block (F), exactly one of the bases is deficient by one on (F); under that basis's (F)-sweep let (e_F) be the unique dropped point. If (d_H^{I_i}=r(H)-|I_i\cap H|), then

```math
W(H)=\mathbf1[(d_H^{I_1},d_H^{I_2})\in\{(2,0),(0,2)\}]
+\sum_{F\in\mathcal F(H)}\mathbf1[e_F\in H].
```

Indeed if (m_i) is the number of deficient blocks for (I_i), the [two-sweep formula](two-sweeps.md) at first deficit one gives the sum (m_i d_H^{I_i}-\binom{d_H^{I_i}}{2}) minus the number of its blocks with loser outside (H). The entrant correction is exactly (\binom{d_H^{I_i}}2), because each entrant lies in precisely one block and can enter only if that block was deficient, and at most one entrant can lie in any block. If (k=|\mathcal F(H)|), rank/size gives (m_i=(k-2)/2+d_H^{I_i}) and (d_H^{I_1}+d_H^{I_2}=2), proving the formula.

## 2. Boolean group of removable balanced chunks

Group terminals (H) of deficit two with (W(H)\ne0) and nonzero terminal top product by their actual partition (P) of the positive-excess terminal components of (M/H). More precisely include all uncrowded (H) with the same partition and nonzero terminal top product, allowing zero (W(H)), as needed for cancellation. Strictly positive excesses sum to two, so the positive partition has one or two blocks. Set (L=E-P), and call a subset of (L) in the full-loss cut if contracting it leaves the restriction on (P) the same as in (M/L); equivalently it attains the full rank loss (r(L)+r(P)-r(E)). This is an upward-closed modular cut on flats of (M|L). Every set in the cut has deficit at least two, since its union with (P) has deficit equal to its own minus two, and all ambient deficits are nonnegative.

The maximal terminal (L) is uncrowded: append the balanced components of (M/H), each with positive top. In a balanced component every proper nonempty subset has deficit at least one (the top crowding obstruction). Extending a nonempty old subset of (H) by new pieces preserves deficit at least one by rank monotonicity on contraction. An exterior-only subset can have deficit zero only if it is a union of whole balanced components whose ambient rank equals their contracted rank. That would disconnect (M), so this is impossible.

A **removable chunk** is a subset (C\subseteq L) for which (H_C=L-C) is a nonempty deficit-two flat in the full-loss cut and ((M|L)/H_C) is connected and strictly balanced on (C) (size twice rank, all proper nonempty deficits positive). The chunks are pairwise disjoint. If distinct chunks overlap, first note their complements cannot be comparable: adjoining a nonempty proper subset of a strictly balanced chunk increases deficit. Thus their complements have union proper in (L) and of deficit at least three. Their intersection then has deficit at most one. A nonempty intersection must have deficit one by uncrowdedness, gives modular equality, and therefore belongs to the cut, a contradiction. If the intersection is empty the union size is even and its deficit is at least four, again forcing modular equality and giving the same contradiction.

Conversely every subset of chunks can be removed as long as a nonempty set remains. For a surviving intersection of the complements its size is even, so its deficit is at least two; the union in a single new disjoint removal is (L), hence submodularity forces deficit two, modularity, and membership in the cut. In the resulting quotient the removed chunks retain exactly their prescribed rank (compare the deficits when adding one back), so by strong-map equality of ranks they retain their matroids, and split as a direct sum. All terminal balanced components of any eligible (H) arise this way: adjoin all the other balanced components of (M/H) to (H) to realize each individual chunk. Thus the group is precisely a Boolean family of deletable disjoint chunks, omitting the all-deleted vertex if it would make (H) empty.

## 3. The grouped weight is affine in the present chunks

Let (H_0) be what remains after removing every chunk. For a subset (J) of chunks put (H_J=H_0\cup\bigcup_{j\in J}C_j) when nonempty. The following formula is exact:

```math
W(H_J)=w_0+\sum_{j\in J} w_j,\qquad w_0,w_j\ge 0.
```

If (H_0=\varnothing), the right side is defined to be zero at (J=\varnothing).

For the proof first take (H_0\ne\varnothing). Each (I_i) meets any chunk (C_j) in exactly its contracted rank, since each basis spans it after contraction by (H_0), and the bases partition the balanced chunk. This keeps both terminal deficits, hence the concentration bit in the formula of §1, constant. A tight block meeting (H_0) has tight intersection in (H_0) and picks up only whole chunks whose rank over that intersection is their original quotient rank. This follows by the rank lower bound after contraction by (H_0), and equality is forced by deficit one. Thus each old maximal tight block (F) grows by exactly the chunks attaching to it (those with (r(F\cup C)=r(F)+r_{M/H_0}(C))), and distinct old blocks do not merge. A given chunk cannot attach to two blocks: their enlarged tight sets intersect and would have tight union, contradicting distinct maximal old blocks. A tight block disjoint from (H_0) is entirely in one chunk and proper there: a whole chunk forces ambient rank lift by connectedness, and two proper nonempty pieces have total quotient deficit at least two. Such extra blocks are exactly the local maximal tight sets of unattached chunks, and do not depend on other selections.

Every attached chunk is a direct summand in (M/F), since its rank there already equals its rank after contracting the full complement. Both bases have their quotient-basis count in it. Boosting the enlarged first block therefore neither changes the deficient basis nor changes its unique dropped point (e_F) (test greediness in the complementary component of (M/F)). Finally, that dropped point cannot be in an absent balanced chunk. More generally, whenever (F\subset H) is tight and (I) its deficient basis, projecting the two original bases gives a pair of disjoint bases of (M/F) omitting exactly (e_F). If a balanced component of (M/H) contained (e_F), these two bases would have to span it using only (2r_C-1) available points after contraction by (H-F), impossible. It follows that old block indicators (\mathbf1[e_F\in H_J]) are constant, and a new block in (C_j) can only contribute a term of the form (0) or (\mathbf1[j\in J]): test first with (C_j) present alone, then its loser cannot be in any of the other still absent chunks. This proves affinity with nonnegative increments.

If (H_0=\varnothing), each individual chunk is itself an eligible terminal of deficit two. Once any one chunk is contracted, the remaining chunks split into the same strictly balanced components. In a union of present chunks, a tight set cannot contain a whole chunk (deficit at least two after using that contraction), or meet two proper chunks (deficit at least one in each, again using that contraction). Hence all maximal tight blocks lie in individual present chunks. The two basis counts on each present chunk equal its contracted rank and the concentration bit is zero. The same absent-loser argument gives the affine formula with (w_0=0).

## 4. Exact signed group total

Let (q) be the number of removable chunks and (s) the number (one or two) of positive-excess exterior components in (P). The exterior top product is fixed, multiplied by one for every remaining balanced component. Thus the total contribution of the group is this positive product times ((-1)^{s-1}), times

```math
\begin{cases}
w_0,&q=0,\\
w_1,&q=1,\\
0,&q\ge2.
\end{cases}
```

Indeed the sign from balanced chunks is ((-1)^{q-|J|}), and the alternating sum selects the full-product coefficient of the affine polynomial. If (H_0) is empty its missing term is zero. In particular **all groups with two or more removable balanced chunks cancel**, and one-chunk debts come solely from extra tight first blocks inside that unattached chunk. The global [two-bases argument](two-bases.md) allocates these debts to the deficit-one receivers.
