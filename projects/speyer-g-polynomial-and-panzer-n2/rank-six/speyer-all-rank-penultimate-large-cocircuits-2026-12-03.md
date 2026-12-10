# Mixed degrees and hyperplane comparisons

## 1. Mixed degrees and two hyperplanes

Use $`A(N)=\omega(N^+)`$; equivalently this is the ordinary top Chern degree on the Bergman fan, without omission of its first quotient Chern root, as in the marked-deletion calculation. The mixed degree of a loopless strong quotient $`U\to V`$ is

```math
B(U,V)=\int_{\mathrm{Berg}(V)} c_{r(V)-1}(\mathcal Q_U).
```

In the proposed mixed-degree step below, the intended marked-deletion comparisons (see open obligations after the threshold-gap calculation) are:
- For a simple restriction and a mark $`e`$ whose deletion preserves rank, $`A(N)-A(N-e)=B(N-e,N/e)`$.
- If $`e`$ is a nonloop on the right, and deleting it preserves ranks on both sides, the proposed nonnegative two-branch comparison is

```math
B(U,V)\ \ge\ B(U-e,V-e)+B(U-e,V/e),
```

with a loopful Bergman term taken as zero.
- For a common hyperplane $`P`$, two exterior independent elements on the left suffice for $`B(U,V)\ge B(U|P,V|P)`$.

For clarity, these are the marked-deletion comparisons for Chern classes, not an induction assumption about $`g`$. On deleting a mark, the quotient total Chern class factors into the pullback of the old class and one threshold root. On the right Bergman fan this root is minus the greedy entry threshold.

Let $`X`$ be one of $`U,V`$, with the mark $`e`$ a nonloop and $`X-e`$ of the same rank. For weights $`w`$ on the unmarked ground set put $`S_s=\{a:w_a\ge s\}`$ and $`\tau_X(w)=\max\{s:e\in\mathrm{cl}_X(S_s)\}`$. The threshold is finite: the full unmarked set spans $`e`$ and the empty set does not. This equals the critical weight for a marked element in descending-weight greedy: before its level is reached it is skipped precisely when already spanned by the higher-weight set. At equality the ordering within the tied level can vary, without altering the numerical threshold.

The strong quotient gives $`\mathrm{cl}_U(S_s)\subseteq\mathrm{cl}_V(S_s)`$, so $`\tau_U\le\tau_V`$. For distinct weight levels $`b_1>\cdots>b_k`$, let $`F_i=\{a:w_a\ge b_i\}`$. Then

```math
\tau_V(w)-\tau_U(w)
=\sum_{i=1}^{k-1} (b_i-b_{i+1})\,
\mathbf 1_{\{e\in\mathrm{cl}_V(F_i),\,e\notin\mathrm{cl}_U(F_i)\}} .
```

Indeed, the indicator records precisely the intervals $`(b_{i+1},b_i)`$ on which the right spans the mark and the left does not. On a descending flag cone $`w=b_k\mathbf1+\sum_{i<k}(b_i-b_{i+1})\mathbf1_{F_i}`$; hence the gap is translation invariant and has ray values $`0`$ or $`1`$. If the root is written as $`-\tau_X`$, the *left root minus right root* is $`+\tau_V-\tau_U`$, not its negative. $`V`$-flat rays are also $`U`$-flat for the restricted strong quotient (closure inclusion and extensivity). The formula only supplies the piecewise-linear divisor coefficients. The claimed inequality for the mixed degree additionally requires a justified star-restriction/factorization and nonnegative degrees of the resulting **mixed** Chern products, with the right contraction pushforward and signs checked separately.

> **Open mathematical obligations in the proposed mixed-degree step (2026-12-09 correctness pass):** The coefficient calculation above does **not** by itself justify plugging the right quotient's ordinary positivity in for positivity of the left Chern factors on a right star. In the proposed proof, the remaining obligations for a specialist check are: (i) identify the restriction of $`\mathcal Q_U`$ on each $`V-e`$ flag stratum with the specified left restriction/contraction factors, (ii) check the relevant nonnegative mixed degrees, and (iii) identify the right-threshold contribution with the stated contraction branch with the correct pushforward and multiplicity. Separately, in the spanning-core branches, establish that a **single** displacement implements the simultaneous rank-four receiver comparisons (a proof for each receiver with a separately chosen displacement does not suffice).

**Proposed mixed-degree and hyperplane comparison step (subject to obligations (i)–(iii) above):** In the intended proof, the right-threshold part yields the right contraction branch by the tropical modification, while the left root minus right root is $`\tau_V - \tau_U = \sum_L x_L`$ over old right flats $`L`$ whose spans contain the mark on the right but not on the left. The proposed argument asserts that each gap summand has nonnegative degree by splitting the quotient Chern class on each star into lower and upper effective Chern factors (pending verification of obligations (i)–(iii)). For $`U=V`$ the gap is zero, giving the equality in the first assertion. For the common hyperplane comparison, restrict to it and two witnesses. If the witnesses are nonparallel on the right, delete one on the left and contract it on the right; the remaining witness is a left coloop and can be forgotten on the right without losing rank. If the two are parallel on the right, insert the second witness after retaining just the first; the old right singleton witness is a threshold-gap flat. Its contraction on both sides preserves the restrictions to the hyperplane and supplies the same mixed degree. These threshold rules are the deletion calculus used in the companion proofs, with tautological Chern classes as in [Berget–Eur–Spink–Tseng](https://arxiv.org/abs/2103.08021). Forgetting a left coloop is justified by pullback of its quotient class and the Bergman pushforward under rank-preserving right deletion.

**Symmetric inequality.** Let $`N=H\cup S`$ be simple of rank $`n`$, with distinct hyperplanes meeting in a flat $`K`$ of rank $`n-2`$. Suppose each hyperplane has at least three simple points outside the other. Then

```math
A(N)\ge A(H)+A(S). \qquad (1)
```

Choose three points $`x_1,x_2,x_3\in H-K`$ and three $`y_1,y_2,y_3\in S-K`$.

First note $`A(K+y_1+y_2)=A(K)`$. The deletion of $`y_2`$ leaves $`y_1`$ a coloop, so its ordinary $`A`$ is zero (this matroid has rank at least two). In the marked derivative the left $`y_1`$ is a coloop; on the right $`K`$ remains rank-preserved after contracting $`y_2`$, and it spans. Forgetting $`y_1`$ thus gives exactly $`A(K)`$. Also $`A(H+y_1+y_2)\ge A(H)`$ by the single-hyperplane comparison: seed a basis of $`H`$ including the possible simple point in the intersection of its flat with the line of the two exterior marks, then grow $`H`$, using those two outside witnesses after contracting each subsequent mark.

Now add $`y_3`$. Its derivative is $`B(U,V)`$, with $`U=H+y_1+y_2`$ and $`V=(H+y_1+y_2+y_3)/y_3`$. Use common deletion at $`x_3`$. Both deletions preserve rank since $`x_1`$ remains outside the relevant side hyperplane. The deletion branch dominates the local derivative of $`S`$ at $`y_3`$, via the common hyperplane $`K+y_1+y_2`$ and witnesses $`x_1,x_2`$.

The contraction branch $`B(U-x_3,V/x_3)`$ supplies another $`A(K)`$. Retain only $`K+x_1+y_1`$ by nonnegative common deletions. The two retained marks are coloops over $`K`$ on the left. On the right $`K`$ is still rank-preserved and spanning, since $`y_3,x_3`$ are independent modulo $`K`$. The mark $`x_1`$ is a right nonloop because $`x_1,x_3`$ were independent in $`H`$ and $`y_3`$ lies outside $`H`$. Similarly $`y_1`$ is a right nonloop because $`y_1,y_3`$ were independent in $`S`$ and $`x_3`$ lies outside $`S`$. Forgetting both gives $`A(K)`$. Hence the third addition pays its own local growth and the previously unpaid $`A(K+y_1+y_2)=A(K)`$. Add remaining elements of $`S`$ with the two exterior witnesses $`x_1,x_2`$ to pay every subsequent marked increment. This proves (1).

If $`A(K)=0`$, the same conclusion needs only two points per side: simply seed $`K+x_1+x_2+y_1+y_2`$; both initial side charges $`A(K)`$ are zero. Then use the two witnesses of the other side for every later addition. This latter version is useful in low-first two-flag budgets. Recall that $`A(K)=0`$ holds whenever $`K`$ is a direct sum of two positive-rank matroids: the free extension is the series connection of their free extensions, so [Fink–Speyer's series-connection identity](https://arxiv.org/pdf/1004.2403) reduces its polynomial degree by one.

## 2. Rank-one and rank-two receiver capacities

In a receiver $`N`$ mapping to a quotient of rank $`q\le2`$, the normalized debts have the following form. If $`q=1`$, there is at most one hyperplane, the actual kernel, with charge $`A`$ of that hyperplane; the single-hyperplane argument pays it. If $`q=2`$, possible hyperplane charges are $`A(H_i)`$ for distinct full preimages of quotient directions, plus at most the kernel charge $`(s-3)A(K)`$ if the kernel has rank $`r(N)-2`$, the quotient has $`s\ge3`$ directions and is connected. Assume that the physical exterior of each charged flat has rank at least three in $`N`$.

If $`K`$ has lower rank and at least two hyperplanes charge, initialize each charged hyperplane with a basis over $`K`$. Each has at least two exterior seeds and initially has a coloop, hence no debt. The two seeds of a distinct charged direction witness its future marked increments. A single hyperplane charge is the single comparison. If $`K`$ has full rank and $`s=2`$, there is no kernel charge and (1) pays both hyperplanes if needed.

For full-rank $`K`$ and $`s\ge3`$, start with full $`K`$ and one point in each of three directions. Each hyperplane seed has a coloop. If there is a thick direction, use it for one of the three, and choose a second point in it off the line joining the other two. Such a line preserves its quotient rank and cannot contain two points from the same quotient direction. The two other points pay that marked step, if charged. They also allow the following payment for the first point $`e`$ of every remaining new direction. In its mixed derivative keep $`K`$, the two witnesses from the thick direction, and one from another old direction. Choose a pivot from the thick direction off the line joining $`e`$ and that other witness. Common deletion of the pivot on the left and contraction on the right, after contracting $`e`$, leaves the two other witnesses as left coloops and right nonloops. On the right $`K`$ retains full rank and spans, because the two contracted directions were independent modulo $`K`$. Forgetting the witnesses gives an increment $`A(K)`$. If all classes are singleton, a positive kernel rate forces their exterior to have rank at least three, so take three independent old anchors instead, choosing a pivot so neither other anchor lies on its line with $`e`$. At most one side of the old triangle can contain $`e`$; hence this is possible. There are exactly $`s-3`$ new directions to pay. Now add nonseed points in other classes with the two thick-direction witnesses. To finish the thick direction itself, use a second completed thick class if available, or its full exterior (rank at least three if it charges) to choose witnesses. This proves the asserted budgets in arbitrary rank.
