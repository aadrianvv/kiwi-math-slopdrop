# The rank-six quartic when the physical overlap is a line

This proof draft closes the entire real rank-two overlap case, with no bound on the number of elements. Work in the outstanding rank-six reduction: $`M`$ simple 3-connected, all its cocircuits have rank at least four, center and common-hyperplane exceptions previously paid, all problematic rank-three cores pairwise rank-four-joining and collectively spanning. The two-block reduction gives $`E=S\cup T`$, $`r(S)=r(T)=4`$, $`K=S\cap T`$ of rank at most two, and connected rank-two quotients $`Q_S=(M/T)|_{S-K}`$, $`Q_T=(M/S)|_{T-K}`$. In this note $`r(K)=2`$. Thus $`M/K=Q_S\oplus Q_T`$. Let $`R_i`$ and $`D_j`$ be the quotient point classes on the two sides. Put $`F_i=K+R_i`$, $`G_j=K+D_j`$, $`H_{ij}=F_i+G_j`$, $`J_j=S+G_j`$. Write $`A(N)=\omega(N^+)`$, with $`N^+`$ a single free extension, and $`\alpha(F)=A(M|F)`$ for a core. All additions of flats below mean their stated closures; in this two-block geometry the displayed unions are themselves flats.

## 1. Greedy flag weights and orientation
Give every point of $`K`$ much larger initial weight than the exterior points, and use generic outside weights. On rank-three core cones, $`K`$ is always selected in the same fixed spanning pair. Hence in computing the remaining non-coloop rank, work in the two direct-sum rank-two quotients. In each choose two selected top directions. Any other direction $`i`$ is unselected, and has positive threshold $`h_i`$ equal to the weight difference between the second selected representative and the highest weight point of $`R_i`$. Outside orders can realize any distinct positive thresholds, in particular any prescribed relative ordering across both blocks. For the negative rank-four flag $`(F_i,H_{ij})`$, the two scores cross if and only if both $`i,j`$ unselected and $`h_i>h_j`$: the crossings of the two boosted fibres require $`t+s=h_i,\ s=h_j`$, where $`t`$ boosts the prefix and $`s`$ the terminal. The weight is one. The symmetric flag $`(G_j,H_{ij})`$ has weight one iff $`h_j>h_i`$. These are all negative terms at the rank-three first groups, since the rank-four core arm extension has connected rank-two upper part, and all rank-five terms have rank-one upper part. Thus assign each pair to the first-flat side of larger threshold. Choose zero-$`\alpha`$ directions highest in threshold, then directions whose exterior fibre has rank two ahead of exterior fibres of rank three. Consequently a paid pair has two positive $`\alpha`$s, and if the debt is charged to $`F_i`$ of exterior rank three then the opposite $`D_j`$ also has rank three.

## 2. A dedicated rank-five receiving row for exterior singleton $`a`$
For $`a\in R_i`$ of an unselected $`i`$ and for $`j`$ unselected, the singleton-first flag $`(a,J_j)`$ has weight one. Its $`s`$-shift gives all of $`S`$ the same increment while raising $`D_j`$ in $`T`$; at the direction-$`j`$ switch the $`t`$-shift still enters $`a`$, because $`a`$ was not selected in the rank-two $`S`$ quotient. Both moves are independent and unimodular. At that crossing the $`t`$-variable is bounded by the exterior weight range, so $`K`$ can be taken initially far enough above exterior weights that it remains selected. In contrast $`(a,H_{ij})`$ has weight at most one, since its only possible transverse intersection also occurs at the direction-$`j`$ switch.

The prior within-singleton transport pays any negative terminal by the $`J`$'s obtained by completing one entire upper component. A rank-five row $`(a,J_j)`$ can receive only the negative term $`(a,H_{ij})`$. Here is a rank argument for this isolation. $`D=E-J_j=T-G_j`$ is a cocircuit of rank four spanning $`T`$. If a rank-four negative $`H\subset J_j`$ is transported to $`J_j`$, then $`D`$ is its other rank-one upper component, so $`r(H+T)=r(H+D)=5`$, and $`H`$ projects into just one fibre direction modulo $`T`$, necessarily $`i`$ since $`a\in H`$. Hence $`H\subset (T+R_i)\cap (S+D_j)=H_{ij}`$, and equality follows from the rank. If a rank-three negative $`H`$ is transported to $`J_j`$, then again $`D`$ is the isolated rank-one part (adding the connected rank-two part to $`H`$), so $`r(H+T)=4`$, contradicting that $`a\notin T`$. Rank-two negatives can only have split upper rank two plus two (any rank-one part would force an original cocircuit in a rank-three flat); completion takes them to rank four rather than rank five. Thus the available additional payment at $`(a,J_j)`$, after all singleton transport, is at least

```math
A(J_j/a)-A(H_{ij}/a).
```

Its upper coefficient is one. Existing capacity proofs for the other receiving rows are unaffected by this allocation.

For completeness no exterior singleton can start a rank-two negative in this actual-line geometry. If $`H`$ were rank two with $`M/H=2+2`$, consider its relative rank after $`K`$. If $`H=K`$, neither exterior singleton is in it, and $`w(a,K)=0`$ for $`a\in K`$ because $`s`$ shifts the entire fixed overlap but does not affect the other quotient sectors. If $`H`$ projects rank one into $`S`$, then $`M/(H+K)`$ has unchanged connected rank-two $`T`$ part and a rank-one $`S`$ part; hence contracting the single direction $`K/H`$ in split $`2+2`$ must leave $`T-K`$ as one whole old component. Its original rank four spans $`T`$, and $`r(H+T)=4`$ would give $`H\subset T`$, impossible. If $`H`$ projects rank two entirely into $`S`$, then $`M/(H+K)`$ is connected rank-two $`T`$. $`K/H`$ must have been contained entirely in one component of $`M/H=2+2`$ (using one direction in each would leave two rank-one parts); again the untouched $`T`$ component gives the same contradiction. If $`H`$ projects in one direction on each side, then $`M/(H+K)`$ has two rank-one components. The complement of its selected fibre on the $`S`$ side is a cocircuit of original rank four spanning $`S`$; all its elements survive in one old component of $`M/H`$, because they form a single parallel class after the contraction. Thus $`r(H+S)=4`$, contradicting that $`H`$ has an exterior point on the $`T`$ side. Interchange the sides for the other cases. This also justifies the use of earlier ordinary singleton row bounds here without assuming an exclusion of rank-two split $`2+2`$ in general.

## 3. Quantitative surplus in the isolated receiving row
Work in $`N=\mathrm{si}(J_j/a)`$ with hyperplane $`P=\mathrm{si}(H_{ij}/a)`$. Its two rank-three blocks are $`S/a`$ and $`P`$, intersecting in the full line $`L=\mathrm{si}(F_i/a)`$ of size $`\ell`$. The exterior $`N-P`$ is the image of $`S-F_i`$, which is an original rank-four cocircuit and has rank at least three after contracting $`a`$. On the $`P-L`$ side the elements of $`D_j`$ retain their original rank (because $`a`$ is outside the rank-four flat $`T`$). Select any three independent points in $`N-P`$, and on the $`P-L`$ side select two independent points, or three if it has rank three. All points of $`L`$ are retained. Write $`N_0,P_0`$ for this seed.

For two independent points in $`P-L`$, the rank-four free-extension top formula gives

```math
A(N_0)=\binom{\ell+1}{3}-\binom{\ell}{3}-\binom{\ell-1}{3}+\binom{\ell-2}{3}=2\ell-3,\qquad A(P_0)=\ell-2.
```

For three independent points the same calculation with two planes of size $`\ell+3`$ gives

```math
A(N_0)=\binom{\ell+2}{3}-2\binom{\ell}{3}+\binom{\ell-2}{3}=4\ell-4,\qquad A(P_0)=2\ell-3.
```

In the seed before the free extension, other planes have at most five points, and other lines at most three. After adjoining the free point, there is also a plane consisting of the common line and that point. In [Fink–Shaw–Speyer, Proposition 11.3](https://arxiv.org/html/2411.19521v2#S11), its plane correction and its line-plane incidence correction cancel:

```math
-\binom{\ell-2}{3}+\binom{\ell-2}{2}\frac{\ell-4}{3}=0.
```

All other new planes have at most four points. The old line term and its two old-plane incidences give the positive binomial term in each displayed seed formula. The rank-three free-extension formula gives each individual plane value.

The difference $`A(N)-A(P)`$ cannot decrease from this seed. Adding a simple point outside $`P`$ only increases $`A(N)`$ and leaves $`A(P)`$ unchanged. Adding a point on $`P`$ pays its entire increase of $`A(P)`$ by the earlier mixed single-hyperplane increment lemma: among the three retained independent exterior points there are two whose joining line avoids the new point. Simplification does not affect $`A`$. Thus the dedicated surplus is at least $`\ell-1`$ if the opposite exterior has rank two, and $`2\ell-1`$ if it has rank three.

## 4. Sum the surplus over $`a\in R_i`$
Let $`m=|R_i|`$, $`k=|K|`$, $`d_a=|\mathrm{si}(F_i/a)|`$. Then $`d_a`$ is the number of lines through $`a`$ in $`F_i`$. For any pair oriented to $`F_i`$, the dedicated surplus over all $`a\in R_i`$ is at least $`\sum(d_a-1)`$ if $`R_i`$ has rank two and at least $`\sum(2d_a-1)`$ if $`R_i`$ has rank three (because the chosen orientation then forces $`\mathrm{rk}(D_j)=3`$). In either case it covers $`\alpha(F_i)`$:

- If $`R_i`$ is collinear and its line meets $`K`$ in a physical point, then $`d_a=k`$ and $`\alpha(F_i)=(k-2)(m-1)`$. If that exterior line has no physical $`K`$-point, then $`d_a=k+1`$ and $`\alpha(F_i)=(k-2)(m-1)+(m-2)`$. Both follow by subtracting the two line corrections in the rank-three free-extension formula, and are no larger than $`\sum(d_a-1)`$.
- In general let $`\mathcal L_0`$ consist of outside lines with no point on $`K`$ and at least two physical outsiders, with sizes $`d_L`$. For $`p\in K`$ let $`t_p`$ count the lines through $`p`$ meeting the outside. Pair counting on $`R_i`$ in the rank-three free-extension formula gives

```math
\alpha(F_i)=(k-3)(m-1)+\sum_{p\in K}(m-t_p)+
\sum_{L\in\mathcal L_0}(2d_L-3).
```

Indeed a line with $`d`$ exterior points and one $`K`$-point subtracts $`\binom d2-(d-1)`$; a line disjoint from $`K`$ subtracts $`\binom d2-(2d-3)`$. Also $`\sum_{a\in R_i}d_a=km+\sum_{L\in\mathcal L_0}d_L`$, because each outsider has exactly one line to each point of $`K`$. These imply $`\alpha(F_i)\le\sum_{a\in R_i}(2d_a-1)`$ immediately (bound $`\sum (m-t_p)\le km`$, and $`k\ge2,m\ge2`$).

Rows are distinct for different $`a`$ and opposite $`j`$, and within each row the only possible competing singleton charge was $`H_{ij}`$, already subtracted. Hence all oriented rank-three debts are paid simultaneously. Together with the previously paid parts of rank six, this eliminates every two-block configuration where the physical overlap has rank two, at every size. The only possible outstanding two-block configurations have empty physical overlap or overlap a single point. In particular at twenty-one elements neither occurs beyond the earlier proofs: empty intersection forces one block to have at most ten points, and a side with two five-point positive fibres needs eleven (a third direction for connectedness); one-point intersection permits at most two positive fibres per side, since each needs four exterior points and an opposite side with two such fibres needs at least nine exterior points. Apply the earlier four-heavy-line suppression. Thus coefficientwise rank-six positivity holds through twenty-one elements in these drafts.
