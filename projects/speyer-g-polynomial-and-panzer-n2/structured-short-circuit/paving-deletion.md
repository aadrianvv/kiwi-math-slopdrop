# Coefficientwise deletion–contraction for a paving deletion

**Theorem.** Let $`e`$ be a nonloop and noncoloop of $`M`$, and assume $`N=M\setminus e`$ and $`K=M/e`$ are connected, each on at least two elements. If $`N`$ is paving, then

```math
g_M(t)\ \ge_{\mathrm{coeff}}\ g_N(t)+g_K(t).
```

Here “paving” means every circuit has size at least the rank of the matroid. It is the deletion, not the parent, that is assumed paving.

The known positivity criterion of [Fink–Shaw–Speyer](https://arxiv.org/html/2411.19521v2) on the dual already gives positivity of the parent under these hypotheses: for rank at least three, $`M`$ is simple, and a disconnected cyclic restriction would have a component with a circuit avoiding $`e`$ of rank at least $`r-1`$, and another cyclic component of rank at least two. This is impossible. The coefficientwise comparison with the marked minors is a stronger statement and is the claim proved here.

## Reduce the inequality to one possible cubic exception

The linear degree is beta deletion–contraction. Write $`r=r(N)=r(M)`$; for $`2\le i\le r`$ use the [mixed signed terminal identity](mixed-terminals.md). It pairs an effective outer class with an inner Chern flag weight. On a flag of $`r-i`$ proper $`K`$-flats with terminal $`F`$, all lower factors are effective quotient-Chern degrees, and the terminal factor has the sign of the signed top of $`N/F`$ when the rank defect $`\delta(F)=r_N(F)-r_K(F)`$ is one, or the signed top difference of $`M/F`$ and $`N/F`$ when it is zero.

A $`K`$-flat is an $`N`$-flat. Consequently $`N/F`$ is loopless, coloopless and paving (contraction by a flat preserves paving). A coloopless paving matroid of rank $`q\ge3`$ cannot decompose into two components: every component has a circuit and hence has rank at least $`q-1`$, which would exceed the total rank. Rank one is connected. If $`N/F`$ is connected, both signed terminal alternatives are nonnegative by the top theorem and [connected spanning-restriction monotonicity](mixed-terminals.md#1-top-coefficient-is-monotone-under-a-spanning-connected-restriction). If $`N/F`$ disconnects it has rank two and consists of two rank-one components. At defect zero the marked extension in $`M/F`$ joins the two factors, since being parallel to either would make $`K/F`$ have a loop. The signed difference is then a sum of two nonnegative top coefficients.

It remains only defect one with disconnected rank-two $`N/F`$. Here $`F`$ has $`N`$-rank $`r-2`$. It is independent by paving, so every $`N`$-interval before the terminal is free. For a live lower interval, its required quotient-Chern degree (its $`K`$-rank minus one) must be zero. Thus every such $`K`$-interval has rank one, forcing $`r-i=r_K(F)=r-3`$, or $`i=3`$. All other degrees have already been handled.

## Handle the cubic

If there is such an exceptional terminal, then $`N/F`$ consists of two parallel classes $`A,B`$, each with at least two points. The two hyperplanes $`F\cup A,F\cup B`$ of $`N`$ cover its ground. Take $`r-3`$ points of $`F`$ and two points of each of $`A,B`$ to form a set $`X`$ of size $`r+1`$. If it is a circuit, it spans. Otherwise paving implies it contains a circuit $`C`$ of size $`r`$; its hyperplane $`G`$ is distinct from both covering hyperplanes because neither contains $`r`$ points of $`X`$. Distinct hyperplanes of a paving matroid meet in at most $`r-2`$ elements, so the omitted point $`X\setminus C`$ had to be one of the chosen points of $`F`$. Then $`C`$ meets each covering hyperplane in $`r-2`$ elements, and any extra point of $`G`$ would make one of those intersections bigger. Hence $`G=C`$ is a circuit-hyperplane. This argument also handles $`r=3`$: no point of $`F`$ is chosen, so the nonspanning alternative cannot happen.

The cubic correction is the divisor of $`c_1(\mathcal Q_N)-\alpha`$ on the effective balanced curve

```math
Y=c_{r-3}(\mathcal S_N^*)\ast\mathrm{Berg}(K).
```

Write $`\lambda_F\ge0`$ for its ray weights at the indicators $`1_F`$ of proper $`K`$-flats. If $`N`$ has a spanning circuit $`C`$, choose $`a\in C`$ and use the basis $`C-a`$. The [linear normalization](../proofs/low-rank.md) gives ray values $`r_N(F)-|C\cap F|\ge0`$. Otherwise use the following circuit-hyperplane compensation, which needs no further assumptions on $`N`$.

### The circuit-hyperplane charge is exactly one

Let $`H`$ be a circuit-hyperplane of $`N`$. Choose $`a\in H`$, $`b\notin H`$, and the basis $`B=(H-a)+b`$. The linear normalization of the divisor gives ray values

```math
r_N(F)-|B\cap F|-\mathbf1_{a\in F}.
```

The only possible negative ray is $`F=H`$, since a negative ray must contain the entire fundamental circuit $`H`$ of $`a`$, and a proper $`N`$-flat containing $`H`$ equals $`H`$. If $`H`$ is a proper $`K`$-flat it has defect one (otherwise it is spanning in $`K`$). On that ray the two interval factors of $`\lambda_H`$ come from the restrictions to $`H`$ and the contractions by $`H`$, by the star product. The required degree of the lower subbundle class is $`r_K(H)-1=r-3`$. Since $`N|H=U_{r-1,r}`$, its quotient bundle has rank one and its single root is $`\alpha`$. The tautological exact class relation gives $`c_j(\mathcal S_{N|H}^*)=\alpha^j`$: the inverse of the dual rank-one quotient Chern polynomial $`1-\alpha t`$ is expanded in powers of $`t`$. Hence the lower factor is $`\deg(\alpha^{r-3}\ast\mathrm{Berg}(K|H))=1`$, by successive truncation to rank one. This remains true if $`K|H`$ disconnects, since it is loopless. The upper factor is the rank-one Bergman degree 1. Thus the negative ray, when present, incurs just one unit.

### There is a compensating exterior ray

A proper $`K`$-flat $`H`$ here is a hyperplane of $`K`$; $`K|H`$ has corank two and is coloopless because it is the contraction at the mark of $`M|(H+e)`$, a connected extension of a spanning circuit. Hence $`K|H`$ has at most two connected components. Some rank-one $`K`$-flat $`F`$ outside $`H`$ has connected contraction $`K/F`$. If $`K|H`$ is connected, this holds for every such flat because $`H`$ is unchanged and spanning after the contraction. If $`K|H=A\oplus D`$ has two components and all exterior contractions disconnect, then any two distinct exterior classes $`u,w`$ are parallel after contracting $`A`$ or after contracting $`D`$: in $`K/u`$, $`A,D`$ are unchanged connected restrictions, jointly spanning, and the two components of a disconnected $`K/u`$ have these as spanning parts. The two parallelism relations have no common nonsingleton pair. Indeed $`\mathrm{cl}(A+u),\mathrm{cl}(D+u)`$ have rank sum $`r(K)+1`$, and their union spans, so their intersection has rank at most one. Since one of the two equivalence relations covers every pair, one relation is universal (a pair related in one forces every exterior point to join that same class, or else the other relation would relate the pair). If universal after contracting $`A`$, the rank of $`A\cup(E(K)\setminus H)`$ is $`r_K(A)+1`$, so $`D`$ separates in $`K`$, contradicting connectedness. The other universal relation gives the same contradiction. There are at least two exterior classes, otherwise the only one separates from $`H`$.

For the resulting exterior rank-one flat $`F`$, the lower factor of $`\lambda_F`$ is degree zero on a rank-one Bergman fan and equals 1. If $`r_N(F)=2`$, the upper interval minors coincide, so the upper factor is the positive beta invariant of $`K/F`$. If $`r_N(F)=1`$, the upper left minor $`N/F`$ still has the spanning circuit $`H`$; the upper degree is strictly positive by the following basic mixed-beta test.

Let $`L`$ have rank $`d`$ and a spanning circuit $`C`$, and let $`J`$ be a loopless quotient of rank $`d-1`$. Then $`c_{d-2}(\mathcal S_L^*)\ast \mathrm{Berg}(J)`$ has positive degree. Choose a $`J`$-basis $`D_0\subset C`$. Give the two points of $`C-D_0`$ the highest distinct scores, tie $`D_0`$ at the next score, and give every remaining point a lower distinct score. The initial matroid of $`L`$ has two coloops followed by the circuit block $`D_0`$, and all lower singleton loops. This is a maximal cone of the effective dual thickened Bergman cycle representing the displayed Chern class, by [Fink–Shaw–Speyer, Theorem 3.6](https://arxiv.org/html/2411.19521v2#S3.SS4). A full flag of $`J`$ obtained by closing successive points of $`D_0`$ has one of those points in each layer. The corresponding Bergman cone's equalities within layers and the Chern cone's equalities across $`D_0`$ have joint solution space the constants. The two cones therefore meet transversely for an open set of translations, giving positive degree.

Choose $`b`$ from a different exterior class than $`F`$. Then $`F`$ is disjoint from the normalizing basis and the anchor, so it pays at least one unit. This compensates $`H`$; every other ray is nonnegative. Thus the cubic correction is nonnegative. Together with the preceding terminal analysis this proves the inequality in every degree.
