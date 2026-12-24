# A weighted proof of the binary formula

The unweighted formula is due to [Matsumoto and Tokushige (1989)](https://doi.org/10.1007/BF01788667). We include the argument for use in [the one-exceptional-coordinate case](ONE.md). We make no priority claim for the weighted version.

Let $1\le r\le n$, $d=n-r$, $0<w\le1$, and put
$$
 F_i(m)=\sum_{j=0}^i\binom mj w^j,\qquad F_i=F_i(n).
$$

**Theorem.** For $A,B\subseteq 2^{[n]}$ such that $|S\triangle T|\le d$
whenever $S\in A,T\in B$, the maximum of
$\big(\sum_{S\in A}w^{|S|}\big)\big(\sum_{T\in B}w^{|T|}\big)$ equals
$$
 \begin{cases}
 F_k^2 & d=2k,\\
 \max\{F_kF_{k+1},\ (1+w)^2 F_k(n-1)^2\} & d=2k+1 .
 \end{cases}
$$
The first candidate in each line is attained by full balls around the
empty set with radii adding to $d$ and differing by at most one. For the
second candidate take both radii $k$ on the same $n-1$ coordinates,
leaving one coordinate free.

At $w=1$ the formula is the known Matsumoto–Tokushige theorem (1989), [DOI](https://doi.org/10.1007/BF01788667), after passage to down-sets. Thus it implies [Pach and Tardos, Conjecture 3](https://arxiv.org/abs/1405.2805)
when all alphabets have size two. It also gives the maximum product of
the $p$-biased measures of two cross-$r$-intersecting set families for
$1/2\le p<1$. Take $w=(1-p)/p$ and multiply the answer by $p^{2n}$.
Indeed the complements of sets from the two families have cross-union
size at most $d$, hence cross-distance at most $d$. Both constructions
satisfy this stronger cross-union condition.

## Compress to two terminal levels

By Harper's vertex isoperimetric theorem we may replace both families by
initial segments of the simplicial order (increasing size, then
lexicographic order). To see this, the radius-$(r-1)$ Hamming
neighborhood of $A$ avoids the family of complements of members of $B$.
For a fixed cardinality that neighborhood is minimized by an initial
segment and is itself then an initial segment. The complements of members
of an initial segment form a final segment, proving that the distance
constraint survives both replacements. Neither weight decreases, since
$w\le1$.

Let $a,b$ be the largest sizes in these two nonempty segments. Then
$a+b\le d+1$: otherwise, given an $a$-set on the first side, we can
choose a disjoint $(d+1-a)$-set on the other, since the latter contains
all sets of size less than $b$. Here $a\le d$ since both sides contain
the empty set. When $a+b\le d$ the first candidate bounds the product by
log-concavity of $F_i$, which follows by summing the consecutive-ratio
inequalities for the log-concave sequence $e_i=\binom ni w^i$.

Thus suppose $a+b=d+1$, so $a,b>0$. Write $x,y$ for the respective
fractions of the $a$- and $b$-levels present. These two levels are
cross-intersecting, so
$$
 xy\le \lambda(1-x)(1-y),\qquad
 \lambda=\frac{ab}{(n-a)(n-b)}\le1.                       \tag{1}
$$

For completeness, choose a uniform ordered pair of disjoint sets $S,T$
of sizes $a,b$. Let $K$ take a function of $T$ to its conditional mean
given $S$. Its adjoint under the uniform laws interchanges $a,b$.
For $|I|=j\le b$ the image of the function $1_{I\subseteq T}$ is
$$
 \frac{\binom bj}{\binom{n-a}j}\sum_{J\subseteq I}(-1)^{|J|}1_{J\subseteq S}.
$$
Consequently $K^*K$ preserves the span of inclusion indicators of degrees
at most $j$ and acts on its quotient by degrees below $j$ as multiplication
by
$\binom bj\binom aj/(\binom{n-a}j\binom{n-b}j)$ when $j\le a$,
and by zero when $j>a$. In the latter case the intermediate space on
the $a$-level is already spanned by degrees below $j$. These nested
spans exhaust the space. Self-adjointness gives the same eigenvalues
on successive orthogonal differences. For $j\ge1$ they are at most
$\lambda$ as $a+b\le n$. Applying Cauchy–Schwarz to the centered
indicators of the two subfamilies gives
$xy\le\sqrt{\lambda x(1-x)y(1-y)}$, since their joint probability is
zero. This gives (1).

## Optimizing the two fractions

Put $C_i=F_{i-1}/e_i$, so that after dividing by $e_a e_b$ we have to
bound $(C_a+x)(C_b+y)$. Assume $a\ge b$.

If $a>b$, then
$$
 C_a=\frac{a}{(n-a+1)w}(1+C_{a-1})
 \ge \frac{a}{n-a+1}(1+C_b)
 \ge \lambda(1+C_b).
$$
Here $C_i$ is nondecreasing by log-concavity of $e_i$ (sum the
successive ratios $e_{i-h}/e_i$ over $h\ge1$). The last inequality
uses $(n-a)(n-2b)\ge b$ since $n\ge a+b$ and $a>b$.
By (1), $1-y\ge x/(\lambda+(1-\lambda)x)$, so
$$
 (C_a+x)(C_b+y)-C_a(C_b+1)
 \le x\left(1+C_b-\frac{C_a+x}{\lambda+(1-\lambda)x}\right)\le0 .
$$
The last inequality follows by linear interpolation of
$C_a+x\ge (1+C_b)(\lambda+(1-\lambda)x)$ at $x=0,1$.
Thus the product is at most $F_{a-1}F_b$, as required by log-concavity.

Now $a=b=k+1$. Put $s=x+y$, $u=xy$, $C=C_a$. The quantity to maximize
is $C^2+Cs+u$. We have $s\le1$, $u\le s^2/4$, and
$(1-\lambda)u\le\lambda(1-s)$. For $s\le2a/n$ the first quadratic
bound gives at most $(C+a/n)^2$. For $s\ge2a/n$ and $\lambda<1$ the
linear bound gives at most the larger of the values at $s=2a/n$ and
$s=1$, namely $(C+a/n)^2$ and $C(C+1)$. If $\lambda=1$ the first
range already covers everything. Multiplying back, these are exactly
the two candidates, since sets containing a fixed coordinate form an
$a/n$ fraction of the $a$-level. $\square$
