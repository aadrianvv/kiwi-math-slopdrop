# Cross-intersecting words with one exceptional alphabet

**Theorem.** Suppose $n=m+1$ coordinates consist of $m$ binary
alphabets and one alphabet of size $w+1\ge3$. For every $1\le r\le n$,
some maximizing pair of cross-$r$-intersecting word families consists
of balls, as predicted by [Pach and Tardos, Conjecture 3](https://arxiv.org/abs/1405.2805).

More precisely, compare the following two candidates, writing $d=n-r$
and $F_i=\sum_{j=0}^i\binom mj$ with $F_{-1}=0$.

* On all coordinates take balls of radii $a=\lfloor d/2\rfloor$,
  $b=\lceil d/2\rceil$. Their product is
  $(F_a+wF_{a-1})(F_b+wF_{b-1})$.
* If $d\ge1$, leave the exceptional coordinate free and multiply
  the binary optimum on $m$ coordinates with $r$ required agreements
  by $(1+w)^2$.

The maximum is the larger available value. The binary optimum is given
by [Matsumoto and Tokushige (1989)](https://doi.org/10.1007/BF01788667)
after passage to down-sets, or directly in [the binary proof](BINARY.md).

## Compression and the boundary

By Pach and Tardos, Lemma 10, choose a monotone maximizing pair.
Represent each word by its set of deviations from the all-ones vector.
This gives two down-sets $A,B$ with $|S\cup T|\le d$ for $S\in A,T\in B$.
Indeed we could otherwise remove overlapping deviations from one member
to obtain words disagreeing on the whole union. Conversely, even support
families that are not down-sets give feasible word families under this
union constraint. Write $A_0,A_1$ for the sections excluding and
including the exceptional coordinate, with that coordinate erased, and
similarly for $B$. The word cardinality on the first side is
$M=|A_0|+w|A_1|$, and on the second it is $N=|B_0|+w|B_1|$.

Replace each of the four binary sections by the initial segment of the
simplicial order of its cardinality. This preserves $A_1\subseteq A_0$,
$B_1\subseteq B_0$ and all four cross-union bounds $d$ for $(A_0,B_0)$,
$d-1$ otherwise. Indeed for down-sets the maximum cross-union size is
the maximum cross-distance. Harper's vertex isoperimetric theorem
preserves the cross-distance bounds under replacement, as explained
in [the binary proof](BINARY.md). Empty sections impose no constraint.

If the exceptional coordinate is free on one side, then maximality
makes it free on both, giving the second candidate. Otherwise
$D=A_0\setminus A_1$ and $E=B_0\setminus B_1$ are nonempty.
Shifting any binary coordinate to the exceptional one simultaneously
in both families preserves the union bound. Indeed a union can increase
only if one set moves and the other could have moved but its replacement
was already present. That replacement with the first original set already
has the larger union. Any actual move strictly increases the product,
so every possible replacement is already present.

If $S\in A_0,T\in B_0$ have $|S\cup T|=d$, they belong to $D,E$
respectively and must be disjoint, since shifting an overlapping element
to the exceptional coordinate on one side would increase the union.
For each $i$, we may therefore add the $i$-layer of $D$ to $A_1$,
deleting just the $(d-i)$-layer of $E$ from $B_0$, or interchange the
sides. For the two layer cardinalities divided by $M,N$ respectively,
denoted $h,k$, this gives
$$
 (1+wh)(1-k)\le1,\qquad (1+wk)(1-h)\le1.
$$
Thus $h\ge wk/(1+wk)$ and $k\ge wh/(1+wh)$. Substitution gives either
$h=k=0$ or $h,k\ge1-1/w$. Two nonempty layers require $w=2$,
$A_1=B_1=\varnothing$, and each nonempty layer accounting for half its
side. The down-sets $A_0,B_0$ would each consist of the empty set and
one singleton, with $d=1$. Their product $4$ loses to $9$ by leaving
the exceptional coordinate free.

Consequently $D,E$ occupy single layers $a,b$ with $a+b=d$. In
particular $|D|\ge (w^2-1)|A_1|$ and $|E|\ge (w^2-1)|B_1|$.
Since the sections are initial segments, both first-side sections
contain all sets of sizes below $a$, and neither has any above $a$.
The analogous assertion holds with $b$ on the second side. If $a=0$
then $A_0=\{\varnothing\}$ and $A_1=\varnothing$, so the union bound
gives full balls of radii $0,b$ by maximality. Similarly for $b=0$.

## The terminal levels

Suppose $a,b\ge1$. Write $x,u$ for the fractions of the $a$-level in
$A_0,A_1$ and $y,v$ for the fractions of the $b$-level in $B_0,B_1$.
Set
$$
 C=\frac{(1+w)F_{a-1}}{\binom ma},\qquad
 L=\frac{(1+w)F_{b-1}}{\binom mb}.
$$
The boundary inequalities give
$$
 1\ge x\ge(w-1)C+w^2u,\qquad
 1\ge y\ge(w-1)L+w^2v.                                      \tag{1}
$$
In particular $C,L\le1/(w-1)$. Since $C\ge(1+w)a/(m-a+1)$,
we have $m-a\ge w^2-2\ge w$ and therefore
$a/(m-a)\le C/w$. Likewise $b/(m-b)\le L/w$.

The terminal levels of $A_1,B_0$ are cross-intersecting, since their
cross-union bound is $d-1$. The disjointness inequality (1) in
[the binary proof](BINARY.md) gives
$$
 uy\le\lambda(1-u)(1-y),\qquad
 \lambda=\frac{ab}{(m-a)(m-b)}\le CL/w^2 .
$$
Thus $u\le(1-y)(\lambda+(1-\lambda)u)$, where by (1)
$$
 \lambda+(1-\lambda)u\le\lambda+u
 \le\frac{CL+1-(w-1)C}{w^2}\le\frac1{w^2}.
$$
Hence $1-y\ge w^2 u$ and, by symmetry, $1-x\ge w^2v$.
Since $1+L\le w/(w-1)\le w$, we obtain
$$
 \frac{wu}{1+C}\le\frac{1-y}{1+L},\qquad
 \frac{wv}{1+L}\le\frac{1-x}{1+C}.
$$
Adding proves
$$
 \frac{C+x+wu}{1+C}+\frac{L+y+wv}{1+L}\le2.
$$
By AM–GM the product of the two ratios is at most one. These ratios
compare the two cardinalities with full balls of radii $a,b$ respectively.
Balancing the radii can only improve the product, by log-concavity of
the partial sums of the coefficients of $(1+wz)(1+z)^m$. $\square$
