# The color defects of an arbitrary line are additive

4 December 2026. Exact result in every rank and degree; the remaining case for triangles is a signed comparison. This removes the clone assumption within the line at the price of explicit separate color corrections. It is the rank-two counterpart of the earlier pair-color correction for rank-three uniform cocircuits, not a claim of full positivity.

Let $`M`$ be connected and $`T`$ a simple rank-two set of $`m\ge3`$ points. Put $`O=E-T`$. For $`A\subseteq T`$, freely adjoin replacement points to $`\mathrm{cl}_M(T)`$ for all labels in $`T-A`$, then delete the old points with replaced labels. The resulting matroid on the same labels is $`M_A`$. A generic replacement here means principal extension in the enlarged line, before deleting any old labels. Let $`M_\emptyset`$ have all its line points generic. For an old set $`X\subseteq O`$, its color is $`a\in T`$ if $`\mathrm{cl}_M(X)\cap T=\{a\}`$; there are also empty and full-span states. Then

```math
g_M(t) = \sum_{a\in T} g_{M_{\{a\}}}(t) -(m-1)g_{M_\emptyset}(t). \qquad (1)
```

If a label is never a color, its term equals the generic polynomial and cancels one subtraction.

## Why the open caps cannot overlap

All ranks on sets with no line labels or at least two line labels are unchanged by replacements: any two line points span the enlarged line. For a singleton label $`a`$, the rank drops relative to the all-generic matroid only for $`X+a`$ with $`X`$ of color $`a`$, and then the extra rank in $`M`$ is zero. Thus $`P(M_A)`$ is precisely the generic base polytope cut by the closed inequalities $`x(X+a)\le r_D(X)`$ over the colors $`a\in A`$, where $`D=M|O`$. This follows from the rank-inequality description of base polytopes on the same ground set.

Take distinct colors $`a,b`$, on old sets $`X,Y`$. Their union spans $`T`$, since it spans two distinct old line points; in the all-generic matroid it spans every replacement as well. Therefore throughout $`P(M_\emptyset)`$,

```math
\begin{aligned}
x(X+a)+x(Y+b)
&= x(X+Y+a+b)+x(X\cap Y)\\
&\le r_D(X+Y)+r_D(X\cap Y)
\le r_D(X)+r_D(Y).
\end{aligned}
```

The two open violated caps are disjoint, even as continuous polyhedral regions, not merely on vertices. Hence

```math
\mathbf 1_{P(M)}=\sum_{a\in T}\mathbf 1_{P(M_{\{a\}})}
-(m-1)\mathbf 1_{P(M_\emptyset)}.
```

Use the ordinary valuative version of Speyer's polynomial, $`(-1)^{c(M)-1}g_M`$, on these closed indicators; see [Fink–Shaw–Speyer, §6](https://arxiv.org/html/2411.19521v2#S6). All matroids here are connected, since every replacement weakly increases each subset rank at fixed full rank, so it cannot make a positive partition connectivity zero. Thus all signs agree, proving (1).

## Formula using at most two labels of the line

Assume $`O`$ spans. Let $`v,w`$ be generic points freely adjoined on the line. Define
- $`N=D+v`$, deleting all other line points;
- $`N_a=(M+v)|_{O+a+v}`$, retaining exactly specific point $`a`$ and generic $`v`$;
- $`U=((M+v+w)/v)|_{O+w}`$, retaining one generic line point after contraction of another;
- $`S=U-w`$.

All are on at most $`|O|+2`$ points. One can retain $`a`$ instead of $`w`$ in the definition of $`U`$, because $`a`$ and $`w`$ are parallel after contracting $`v`$. Clone slicing on the $`m-1`$ generic points of $`M_{\{a\}}`$ and the $`m`$ points of $`M_\emptyset`$ then gives

```math
g_M=\sum_{a\in T}g_{N_a}-(m-1)g_N+
((m-2)t-1)g_U-(m-1)t\,g_S. \qquad (2)
```

For $`M_{\{a\}}`$ the old complement of the generic block is $`O+a`$, with rank $`r(M)`$, and block rank two. Its $`j=0`$ slab gives $`g_{N_a}`$; its $`j=1`$ slab and interior interface give $`(m-2)(1+t)g_U`$. For $`M_\emptyset`$ these contributions give $`g_N+(m-1+(m-2)t)g_U+t g_S`$. Substitute into (1). In particular adding another generic point to an existing line gives exactly $`(1+t)g_U`$ as the difference, in agreement with the earlier rank-two principal-extension formula.

This formula removes all arbitrary signed flag weights from the line problem; the remaining signs are explicit fixed coefficients of smaller matroid polynomials. But they are real. In the strictly uncrowded binary rank-five, corank-four example $`[14,8,18,5,12,27,20,29,13]`$ with triangle mask 266, the three hybrid penultimate differences $`g_2(N_a)-g_2(N)-g_2(U)`$ are $`(-2,-2,1)`$. The subtraction mixes deletion of the specific label with contraction of the generic one, so these are not genuine same-mark deletion–contraction remainders. Even their sum can be negative, while $`g_2(M)=12`$. This rules out a coefficientwise argument that claims the color sum alone is always nonnegative.

Exact checks use shore-checks/verify_speyer_line_color_additivity.py, testing (1) and (2) against direct Delannoy evaluation on all degrees of binary lines across ranks three through seven (924 lines, of which 851 have spanning exterior and also check (2)). The negative color sum is reproduced by shore-checks/search_speyer_line_penultimate_remainder.py. Neither script is bundled in this repository. The bundled [checks/verify-line-color.py](checks/verify-line-color.py) tests (1) and (2) on every simple rank-two set of at least three points in every connected matroid with at most seven elements and on random binary lines, and reproduces the example above. The normalisation $`g^\circ=(-1)^{c-1}g`$ is eq. (1.3) of Fink–Shaw–Speyer §1.
