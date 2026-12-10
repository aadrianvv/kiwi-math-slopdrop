# Single-element specialization of Speyer's g-polynomial

Working proof, 3 December 2026. This extends the rank-two receiver construction to arbitrary rank and to nonprincipal extensions. It does not settle the positivity conjecture.

## 1. Subdivision theorem

Let $`N`$ be a loopless matroid of rank $`n\ge2`$ on $`E`$. Let $`T,S`$ be loopless rank-preserving extensions of $`N`$ by the same element $`p`$; require $`p`$ neither a loop nor a coloop assume $`T`$ connected, and assume every basis of $`S`$ is a basis of $`T`$. Thus the modular cut $`\mathcal C_S=\{F\text{ flat of }N:r_S(F+p)=r_N(F)\}`$ contains $`\mathcal C_T`$. For any flat $`F`$, put $`a_F(x)=x(F+p)-r_N(F)`$, and let $`P=\Delta(T)`$. The heights zero on $`S`$-bases and one on the remaining $`T`$-bases have lower envelope

```math
f(x)=\max\bigl(0,\;a_F(x):F\in\mathcal C_S,\ F\ne E\bigr).
```

Its zero cell is $`\Delta(S)`$. For each proper $`F`$ of the cut the region where $`a_F`$ attains the maximum is the base polytope of the series connection, along $`p`$, of $`S|(F+p)`$ and $`T/F`$. If $`F\in\mathcal C_T`$, the latter has $`p`$ as a loop; interpret the series-basis description as the product $`S|(F+p)\oplus N/F`$. Such cells, and any coincident or smaller regions, can be kept as labels without counting them twice.

### Proof of the envelope and caps

Each $`a_F`$ is at most the height at every vertex: it is at most zero on an $`S`$-basis and at most one on a $`T`$-basis. The zero region of the proposed envelope is $`\Delta(S)`$ by the rank inequalities: the only extra bounds concern sets containing $`p`$ whose old part spans a flat of $`\mathcal C_S`$.

Fix a proper $`F\in\mathcal C_S`$, $`D=E-F`$, and $`L=S|(F+p)`$. The $`a_F`$-region is precisely $`P`$ with the two conditions

```math
x|_D\in I(N/F),\qquad \mathbf 1_F-x|_F\in I((L/p)^*), \qquad (1)
```

where $`I`$ denotes the independent-set polytope. To see the first condition, compare with $`a_G`$ for all flats $`G\supseteq F`$ including $`E`$ (whose function is identically zero). Such $`G`$ all lie in the cut. For the second, the dual rank inequality on $`F-U`$ for $`U\subseteq F`$ is

```math
x(F-U)\ \ge\ r_N(F)-r_L(U+p).
```

If $`U`$ spans $`p`$ in $`L`$, this follows by comparing $`a_F`$ with $`a_{\mathrm{cl}_N(U)}`$ because $`x(F-U)\ge x(F-\mathrm{cl}_N(U))\ge r_N(F)-r_N(U)`$. If $`U`$ does not span $`p`$, it follows from $`x(F)\ge r_N(F)-1`$ and $`x(U)\le r_N(U)`$.

Conversely (1) implies $`a_F\ge0`$, by the exterior rank bound on $`D`$ and the total rank. To compare with any other $`G`$ in the cut, put $`U=F\cap G`$, and $`\delta=r_N(F)+r_N(G)-r_N(F\cup G)-r_N(U)`$. Exterior independence gives

```math
a_G-a_F\le r_N(F)-r_N(U)-\delta-x(F-U).
```

If $`U`$ is in the cut, the inside inequality makes this nonpositive. Otherwise $`\delta\ge1`$ by the modular-cut axiom and the weaker inside inequality still makes it nonpositive.

The region (1) is integral by [generalized-polymatroid intersection (Fujishige)](https://www.sciencedirect.com/science/article/pii/0166218X84901173): the second polytope is a reflected/translated matroid independent-set polytope; take its product with the first independent-set polytope and the interval for $`x_p`$, and intersect with the matroid base polytope $`P`$. The resulting integer points are basis vectors. At a vertex of the region there are three possibilities:
- $`p`$ absent: an old basis of $`F`$ and a basis of $`N/F`$, with height zero;
- $`p`$ present, $`a_F=0`$: a $`p`$-containing basis of $`L`$ and a basis of $`N/F`$, with height zero. Indeed the old inside set $`U`$ has size $`r_N(F)-1`$, and the inequality on $`F-U`$ in (1) forces $`r_L(U+p)=r_N(F)`$. The outside basis is independent modulo $`F`$, so cannot change whether these inside points span $`p`$;
- $`p`$ present, $`a_F=1`$: an old basis of $`F`$ and a $`p`$-containing basis of $`T/F`$, with height one.

Conversely all three described types satisfy (1). For the second type, a basis $`U+p`$ of $`L`$ gives $`\mathbf 1_{F-U}`$ as a basis of $`(L/p)^*`$; for the other types an old basis $`B`$ of $`F`$ has complement independent in $`(L/p)^*`$ since $`B`$ spans $`L/p`$. These are exactly the [series-connection basis types of Fink–Speyer](https://arxiv.org/html/1004.2403#S9). The proposed maximum is thus linear on integral domains and attains the specified heights at their vertices. It is the true lower envelope, and its domains are matroid polytopes. This proves regularity directly.

## 2. Interior faces and strict rank descent

Here an interior face means a subdivision cell whose relative interior meets the relative interior of $`P`$. For any point there, all coordinates are positive and $`x_p<1`$. Include $`a_E=0`$ as the zero label. At such a point the active cut labels are closed under intersections and joins: if $`F,G`$ are active at value $`m\ge0`$, their union's closure is in the cut and has $`a`$-value at most $`m`$. Use

```math
a_F+a_G=a_{F\cup G}+a_{F\cap G}-\delta
```

where the same formula defines $`a`$ on nonflats. If $`F\cap G`$ is not in the cut then $`\delta\ge1`$, while $`a_{F\cap G}\le x_p<1`$, a contradiction. If it is in the cut, all bounds force equality and $`\delta=0`$. Positivity of coordinates makes the union itself a flat. Thus the active labels have a smallest $`L_0`$ and a largest $`U_0`$. For an interior cell its active equalities capture the whole cell: a domain of a maximum of affine functions has its non-boundary faces precisely at additional ties.

- **Cells on the zero domain:** apart from the zero domain itself, take the smallest active flat $`F\ne E`$. The intersection with its cap is $`S|(F+p)\oplus N/F`$, from $`a_F=0`$. Every additional label contains $`F`$ and simply saturates a flat of $`N/F`$ on the exterior. Thus the cell is a product $`S|(F+p)\oplus R`$, where $`R`$ is the matroid of a face of $`\Delta(N/F)`$.
- **Cells off the zero domain:** the smallest $`F=L_0`$ and largest $`U=U_0`$ are proper. In the $`F`$-cap each active $`G\supseteq F`$ just imposes $`x(G-F)=r_N(G)-r_N(F)`$. In particular $`U-F`$ is saturated. In the right series factor $`T/F`$, saturation of $`U-F`$ splits off $`(N/F)|(U-F)`$, leaving $`T/U`$, still with the mark. The other active equalities all lie within $`U-F`$ and cut out a face matroid $`R`$ of that split-off factor. Hence the cell is $`R\oplus\mathrm{Ser}_p(S|(F+p),T/U)`$. If $`U=F`$, the split-off factor is empty and omitted. The mark is not a loop in $`T/U`$ since $`a_U>0`$ occurs, and is not a coloop since deletion gives $`N/U`$ of the same rank.

All factors shown other than the zero cell itself have rank strictly less than $`n`$: $`F`$ is nonempty and proper, and all other factors are on the exterior. For the off-zero series connection its rank is $`r_N(F)+n-r_N(U)`$, and its $`g`$-polynomial is the product of those of the two factors divided by $`t`$. This follows from the [Fink–Speyer direct-sum and series-connection formulas](https://arxiv.org/html/1004.2403#S9). For the empty factor use 1.

Apply the interior-cell covaluativity formula in [Fink–Shaw–Speyer](https://arxiv.org/abs/2411.19521v2). If $`S`$ is connected its cell is full-dimensional. If it is disconnected, a component not containing $`p`$ gives an original rank equality, so that entire cell is on the boundary and omitted. Thus **$`g_T-g_S`$ for connected $`S`$, or $`g_T`$ for disconnected $`S`$, is a sum of products of lower-rank $`g`$-polynomials, sometimes divided by $`t`$**, once per distinct interior cell. This sum is coefficientwise nonnegative whenever rank $`<n`$ positivity is known. The off-zero cells have no rank-degree term: the division by $`t`$ lowers their maximum degree to $`n-1`$. The other cells' degree-$`n`$ terms are products of lower-rank top coefficients.

## 3. Exact top formula when $`T=N^+`$ is free

Write $`\Omega(S;F)=\omega(S|(F+p))`$, $`A(N)=\omega(N^+)`$. For a proper nonempty flat $`F`$, let

```math
B_N(F)=\sum_R\omega(R),
```

where the sum ranges over the distinct loopless face matroids $`R`$ of $`\Delta(N/F)`$ for which $`r_N(W)>r_R(W)`$ for every nonempty union $`W`$ of components of $`R`$. Then

```math
A(N)=\mathbf 1_{S\text{ connected}}\,\omega(S)+\sum_{\substack{F\in\mathcal C_S,\ F\ne E\\S|(F+p)\text{ connected}}}\Omega(S;F)B_N(F). \qquad (2)
```

Indeed a zero-side product $`S|(F+p)\oplus R`$ is interior exactly when $`S|(F+p)`$ is connected, $`R`$ is loopless, and all these exterior unions have positive defect. If the marked factor disconnected, any component not containing $`p`$ imposes an original rank equality. If it is connected, check a relative-interior point of the product: any set that partially selects a component already has strict inequality in the product; a union of exterior components needs exactly the displayed defect. For a proper union that contains the marked component, the free $`p`$ adds one to the original rank unless the old union already spans $`N`$, in which case the missing loopless exterior components guarantee the strict inequality.

Conversely each eligible exterior face is cut out by saturating flats of $`N/F`$, with no zero-coordinate constraints needed (the face is loopless). Each saturation lifts to a cap $`G\supset F`$. The marked factor is connected, so an active strict subflat of $`F`$ would force a proper rank equality in that marked factor, impossible at its relative interior. By closure under intersections there is also no incomparable smaller choice of active minimum. Thus each eligible pair $`(F,R)`$ gives a distinct interior cell; the component containing $`p`$ recovers $`F`$. This gives (2). For principal specialization in $`K`$, this runs through the flats above $`K`$. At quotient rank two the formula specializes to the exact pencil identities.
