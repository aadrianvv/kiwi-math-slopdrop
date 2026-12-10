# Exact shared-receiver accounting for Speyer's g-polynomial

Lemmas for simultaneous accounting. See the [single-element specialization proof](specialization-for-receivers.md) for the labeled-cell top formula.

## 1. Simultaneous accounting in one modular cut

Let $`N`$ be loopless, of positive rank, and let $`H_1,\ldots,H_m`$ be distinct nonempty proper flats in a common loopless modular cut $`\mathcal C`$. Write $`Q_i=N/H_i`$, $`D_i=E(N)-H_i`$. Assume each component $`C`$ of each $`Q_i`$ has strictly larger rank in $`N`$ than in $`Q_i`$. Let $`A(L)=\omega(L^+)`$, with $`+`$ a rank-preserving free extension on a nonempty positive-rank matroid.

Call $`I\subseteq[m]`$ nonempty **compatible** if the following hold. Put $`K_I=\bigcap_{i\in I}H_i`$. Take all component matroids of all $`Q_i`$, $`i\in I`$. Any two of their ground sets are either disjoint or equal, and in the equal case their component matroids agree. On identifying exact duplicates, their direct sum is $`N/K_I`$. In that event $`K_I`$ is a nonempty member of $`\mathcal C`$: each $`H_i/K_I`$ is a union of components of $`N/K_I`$, making all successive meetings modular.

Then the **exact weight of the union of the receiver allocations** is

```math
W_{\cup}=\sum_{\substack{\emptyset\ne I\subseteq[m]\\ I\text{ compatible}}}
(-1)^{|I|-1}\, A(N|K_I)\,\omega(N/K_I). \qquad (1)
```

It follows from [top nonnegativity](https://arxiv.org/abs/2412.11759v2) that $`A(N)\ge W_{\cup}`$. The singleton summand is $`A(N|H_i)\,\omega(Q_i)`$. In particular, if all the $`Q_i`$ are connected, only families with pairwise disjoint exterior sets can collide. A pair with disjoint exteriors collides only when $`H_i,H_j`$ are modular, and its exact duplicate weight is $`A(N|(H_i\cap H_j))\,\omega(Q_i)\omega(Q_j)`$. Pairwise overlapping exteriors and connected $`Q_i`$ therefore give the full additive bound, provided the common cut exists.

### Proof

Specialize the free mark in $`N^+`$ using $`\mathcal C`$, to a matroid $`S`$. Use the exact top formula from the rank-descent note: interior cells on the zero domain have labels $`(F,R)`$, where $`F\in\mathcal C`$, $`S|(F+p)`$ is connected and $`R`$ is a loopless face matroid of $`N/F`$ with positive original rank defect on every nonempty union of its components. A labeled cell has weight $`\omega(S|(F+p))\omega(R)`$. A connected marked factor is part of the indexing, not merely a sufficient condition.

For each $`H_i`$, apply the same formula within $`(N|H_i)^+`$, specializing to $`S|(H_i+p)`$. Lift its zero-domain contribution (if interior) to $`(H_i,Q_i)`$. Lift each other labeled term $`(F,R_i)`$ to $`(F,R_i\oplus Q_i)`$. This is a face of $`N/F`$: saturating $`H_i-F`$ splits off $`(N|H_i)/F`$, and then use the face $`R_i`$ on that factor. It is interior in the large subdivision. In fact for a union $`U_0`$ of components of $`R_i`$ and a union $`U_1`$ of components of $`Q_i`$,

```math
r_N(U_0+U_1)\ge r_N(U_0)+r_{Q_i}(U_1).
```

If $`U_0\ne\varnothing`$, its strict local defect suffices; if it is empty, the defect of every nonempty $`Q_i`$-component extends to their unions because $`Q_i`$ is a contraction. This lift is injective for a fixed $`i`$; its total weight is $`A(N|H_i)\omega(Q_i)`$. The lift is precisely the set of global labels with $`F\subseteq H_i`$ and with $`Q_i`$ as a collection of whole, unchanged components of $`R`$. Indeed, for such a label the sum on $`H_i-F`$ attains its rank, so restriction gives an inside face; the defect condition for it is inherited from $`R`$.

Suppose a label belongs to every lift for $`i\in I`$. Their exterior component partitions must agree on intersections. Let $`C`$ range over the distinct exterior components, and let their ranks be $`c_C`$. Each $`C`$ has rank $`c_C`$ after contracting $`E(N)-C`$, because $`C`$ was a component of some $`N/H_i`$. For any $`X`$ disjoint from all these components, choose in every $`C`$ a basis after contraction of $`E(N)-C`$. Their union is independent over $`X`$: in each $`C`$ the rank increment is $`c_C`$ even after all the other elements have been contracted. Thus $`r(N)-r_N(K_I)\ge\sum_C c_C`$. On the label $`R`$, the coordinate sum on $`C`$ is $`c_C`$; the rank bound on $`K_I-F`$ forces the reverse inequality. Therefore equality holds. In $`N/K_I`$ each $`C`$ has rank exactly $`c_C`$: using all the other incremental bases gives the upper bound. These ranks sum to the total; hence $`N/K_I`$ is the stated direct sum, with each component equal to its further contraction $`Q_i|C`$. Thus $`I`$ is compatible.

Conversely, if $`I`$ is compatible, the common labels are exactly the lifts of the expansion inside $`(N|K_I)^+`$ with the fixed exterior $`N/K_I`$. To see this, saturate $`K_I-F`$ as above. The exterior factors must then be the indicated direct sum with no further refinement. It gives eligible labels in each $`H_i`$ by the same rank bound and positivity of each original exterior defect; and every eligible inside face of $`K_I`$ lifts, again by this inequality. Their total weight is $`A(N|K_I)\omega(N/K_I)`$. Weighted inclusion–exclusion gives (1).

## 2. A canonical modular cut for any receiver with positive defect

Let $`M`$ be a loopless matroid, let $`J`$ be a receiver flat, and let $`D=E(M)-J`$ be the fixed exterior. Fix a last prefix $`P\subsetneq J`$. Work in $`X=M/P`$, $`N=X|(J-P)`$, and let $`Q=(X/D)|(J-P)`$, a strong quotient of $`N`$. Set

```math
\Delta=r(N)-r(Q)=r_X(J-P)+r_X(D)-r(X).
```

If $`\Delta>0`$, the flats of $`N`$ whose rank defect $`r_N(F)-r_Q(F)`$ reaches $`\Delta`$ form a loopless modular cut. The defect is increasing. For two modular flats of maximum defect, use submodularity in $`Q`$; since the union also attains maximum defect and the rank equality holds in $`N`$, the intersection must attain it too. Empty defect is zero, so the resulting cut excludes the empty flat.

Every incoming terminal $`H`$, with $`P\subsetneq H\subsetneq J`$ and an upper direct sum $`M/H=(M|J)/H\oplus M/J`$ on $`J-H,D`$, gives $`H-P`$ in this cut. Indeed the contraction by $`D`$ preserves the relative rank of the inside component or group, so $`r(N)-r_N(H-P)=r(Q)-r_Q(H-P)`$. This works with an empty actual kernel and does not require representability, coterminal ranks, or two upper components. It identifies exactly the remaining local obstructions: zero total receiver defect, zero defect of a retained component, or genuine shared-cell collisions as above.

In the two-component transport setting, a collision of two distinct charged terminals at the same receiver has a concrete ambient form. Their two retained connected exteriors $`C_1,C_2`$ must be disjoint, and the shared lower flat $`K=H_1\cap H_2`$ satisfies $`J/K=C_1\oplus C_2`$. Moreover $`D=M/J`$ is connected in this setting, and

```math
M/K=C_1\oplus C_2\oplus D.
```

For the last assertion, each retained component has its increment even after contraction of everything else, and the three increments sum to $`r(M)-r_M(K)`$. The direct-sum rank argument from §1 then applies. Thus the exact duplicate weight comes from a true three-component core, not from arbitrary overlapping hyperplanes.
