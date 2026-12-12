# Log-concavity near the maximum seaweed index

**Companion research draft.** Use the ordered pair of block reflections $u,v$ and the index $I$ in the [seaweed proof](SEAWEEDS.md). The number $a_{n,k}$ counts the pairs on $[n]$ of index $k$. We use the defect $h=n-I$.

**Theorem.** For every fixed $h\ge0$,

$$
a_{n,n-h}\sim 2^{n-1}\frac{(n/2)^h}{h!}.
$$

There is a constant $\epsilon>0$ such that for all sufficiently large $n$ and all $1\le h\le\epsilon n$,

$$
a_{n,n-h}^2>a_{n,n-h-1}\,a_{n,n-h+1}.
$$

This treats the high-index end of [Lu's Conjecture 5.5](https://arxiv.org/abs/2610.25547v1).

## 1. Defect controls the number of cuts

The index equals the number of cycles of $vu$, as follows by traversing the components of the diagram. Each nontrivial cycle of length $s$ contributes $s-1$ to $h$, so at most $2h$ vertices are **bad**, meaning that $u(i)\ne v(i)$.

Consider a pair with no common internal cut and $n>1$. If $h=0$ the two rows coincide, since successive decreases by one in the list of images characterize consecutive positions within a block. Thus each row consists of a single block.

Suppose $h>0$. At most $2h$ top blocks contain a bad vertex. A top block $[a,b]$ consisting entirely of good vertices can still occur, embedded concentrically inside a longer bottom block. Indeed $v(a)=b$ shows that the bottom block contains $[a,b]$ and has the same center, also when $a=b$. Equality of the two blocks would give a common internal cut or make both rows single blocks, contrary to our assumptions.

Charge each such good top block to the left endpoint $c$ of the strictly larger bottom block $[c,d]$. The endpoint is bad, since $u(c)=d$ would force a top block containing all of $[c,d]$, impossible in the presence of the smaller top block. No two good top blocks can charge the same bottom block, as they would have the same center. Hence the number of top blocks is at most $4h$, and the same bound holds for the bottom row.

## 2. A pole at defect zero

Let $U(x,y)$ sum $x^n y^h$ over nonempty pairs without common internal cuts. For $0<\delta<1$ and $|y|\le\delta$, the absolute weights at fixed $n$ sum to at most

$$
\left(1+\delta^{1/8}\right)^{2(n-1)}.
$$

Indeed the two cut sets together contain at most $8h$ positions with row labels, so give each selected position weight $\delta^{1/8}$ and sum over all subsets of the $2(n-1)$ possible labeled positions. This holds also at $h=0$ and $n=1$. Consequently $U$ is analytic on a neighborhood of $|x|\le R_0$, $|y|\le\delta$ for some $1/2<R_0<1$ and sufficiently small $\delta$.

Defect is additive across common cuts. Splitting at all such cuts gives

$$
\sum_{n\ge1}\sum_{h\ge0}a_{n,n-h} x^n y^h=\frac{U(x,y)}{1-U(x,y)},
\qquad U(x,0)=\frac{x}{1-x}.
$$

Here counts with out-of-range index are zero. We also have

$$
U_y(x,0)=\frac{2x^2}{1-x}.
$$

To see this, at defect one $vu$ is a transposition $(i\,j)$ with $i<j$. Its inverse $uv$ is equal to it, so both involutions commute with this transposition, and preserve its support. After possibly swapping rows, $u$ exchanges $i,j$ and $v$ fixes both. All other vertices are good. The top block containing $i,j$ must be exactly $[i,j]$. If it extended further, its two outer endpoints would be paired also in the bottom row, forcing a bottom block containing both fixed points, which is impossible. The bottom block centered at $i$ must be a singleton, since otherwise its endpoints are good and force a top block crossing the left boundary of $[i,j]$. Similarly $j$ is a bottom singleton. Absence of common cuts now gives $i=1,j=n$. The interior reflections agree, so the two rows are $(n)$ and $(1,n-2,1)$, omitting the zero part for $n=2$. Both orders work for every $n\ge2$.

## 3. Uniform coefficient extraction

Write $r_*=1/2$. The denominator $1-U(x,0)$ has just its simple zero $r_*$ in $|x|\le R_0$. As in Section 2 of the [seaweed proof](SEAWEEDS.md), for small complex $y$ the unique zero $R(y)$ there is analytic. Subtracting the pole gives, uniformly near $y=0$,

$$
r_*^n\,[x^n]\frac{U(x,y)}{1-U(x,y)}
=W(y)e^{n L(y)}+O\big((r_*/R_0)^n\big),
$$

where
$$
W(y)=\frac{1}{R(y)U_x(R(y),y)},\qquad L(y)=\log(r_*/R(y)).
$$

In particular $W(0)=1/2$ and $L(0)=0$, with

$$
L'(0)=\frac{U_y(r_*,0)}{r_* U_x(r_*,0)}=\frac12.
$$

Fixed-$h$ extraction gives the stated asymptotic and strict log-concavity for every fixed positive $h$. For $h\to\infty$ with $h/n$ small, this estimate has exactly the hypotheses of Sections 3–4 of the [seaweed proof](SEAWEEDS.md), replacing $j$ by $h$. Specifically, $W,L$ are real analytic with positive initial amplitude and positive first derivative of the exponent, and the error is exponentially small uniformly in a complex disk. The same saddle point estimate gives a centered second difference of the logarithm at most $-1/(2(h+1))+O(h^{-3/2})$, uniformly for $(h+1)/n$ sufficiently small. Together with the fixed-$h$ cases this proves the second claim. Reversing the index order preserves the inequality.
