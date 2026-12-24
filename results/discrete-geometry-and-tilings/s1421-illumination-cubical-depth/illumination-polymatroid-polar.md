# Antipodal illumination of polars of unconditional polymatroids

Let $E=[n]$, $n\ge1$. Suppose $f:2^E\to\mathbb R_{\ge0}$ is nondecreasing and submodular, $f(\varnothing)=0$, and $f(\{i\})>0$ for every $i$. Put
$$
 K_f=\left\{x:\sum_{i\in A}|x_i|\le f(A)\quad
          (\varnothing\ne A\subseteq E)\right\},\qquad P_f=K_f^\circ .
$$
No integrality or equal-singleton assumption is imposed.

**Theorem.** $P_f$ admits illumination by at most $2^{n-1}$ pairs of opposite directions. For $n\ge3$ the bound is strict unless $f$ is constant on nonempty sets. The ordinary illumination number equals $2^n$ precisely in the constant case, or when $n=2$ and $f(E)=f(\{1\})+f(\{2\})$. These exceptions are boxes and planar diamonds. In particular this proves the Hadwiger–Boltyanski bound with its equality case, and the X-ray bound, for these **polar** bodies.

The class includes the polars of signed independence polytopes of all loopless matroids, but is not confined to them. The proof here is different from that for [the signed matroid polytopes themselves](illumination-signed-matroids.md). The input for dimensions three and four is [Sun–Vritsiou, Theorem 1](https://arxiv.org/pdf/2407.11331#page=3), a strict antipodal bound for unconditional bodies other than parallelotopes.

## 1. Flats and response supports

The body $P_f$ is the convex hull of all signed vectors $\sigma_F/f(F)$ on nonempty supports $F$, where $\sigma_F$ has entries $\pm1$ on $F$ and zero elsewhere. Define
$$
 \operatorname{cl}(T)=\{i:f(T\cup i)=f(T)\}.
$$
By submodularity, a zero increment stays zero on supersets. Thus this is a closure operator preserving $f$, and a set equal to its closure is called a flat. For fixed signs on $F$, extending to $\operatorname{cl}(F)$ and averaging over the added signs recovers the original point. It therefore suffices to illuminate the signed vectors of nonempty flats: any convex combination containing an illuminated point with positive coefficient is illuminated by the same direction.

Given $C\subseteq F$ with $f(F\setminus C)<f(F)$, all signed generators on $F$ can be illuminated using the $2^{|C|}$ signed responses supported on $C$. Here response $y$ means motion in direction $-y$ and we choose the signs to match on $C$. Indeed any $x\in K_f$ with
$$
 \left\langle x,\frac{\sigma_F}{f(F)}\right\rangle=1
$$
has $\sum_{i\in F}|x_i|=f(F)$ and matching signs on its nonzero coordinates in $F$. Hence
$$
 \langle x,y\rangle=\sum_{i\in C}|x_i|
 \ge f(F)-f(F\setminus C)>0.
$$
This suffices since the finitely many supporting tests from vertices of $K_f$ that are not tight stay slack for small motions.

Group the coordinates into parallel classes: $i,j$ are equivalent when
$f(\{i,j\})=f(\{i\})=f(\{j\})$, equivalently when they have equal singleton closures. Every flat is a union of classes. Write $\ell$ for their number and $w_i$ for the size of class $i$, indexing the classes by $1,\ldots,\ell$. We henceforth evaluate $f$ on class subsets by taking their unions; closure on the class set has the same flat structure.

Spend $2^{w_i}$ responses on each individual class $i$. This covers all flats for which deleting a single class lowers the value. For each remaining nonempty flat $F$, choose a smallest class subset $J_F$ whose deletion lowers the value, and spend $2^{\sum_{i\in J_F}w_i}$ responses on that support. All these families are antipodally symmetric. If $m=|F|$ counts classes and $p=|J_F|$, then
$$
 2\le p\le m-1.
$$
Indeed, were $p=m$, every singleton in $F$ would already have value $f(F)$, identifying its classes. In particular $m\ge3$.

## 2. Counting the budget

For now count every class with weight one. The total nominal cost is
$$
 T=2\ell+\sum_F2^{p(F)},
$$
where the sum ranges over the remaining flats just described. A subset of $F$ of size at least $m-p+1$ spans $F$, i.e. its closure is $F$, by minimality of $p$. These sets have size at least two, and are disjoint families for distinct flats. Their number is
$$
 H(m,p)=\sum_{j=0}^{p-1}\binom mj .
$$
Except for $(m,p)=(3,2)$ we have $H(m,p)\ge (5/4)2^p$. Indeed for $p=2$ this is immediate at $m\ge4$, and for $p\ge3$ use
$H(p+1,p)=2^{p+1}-p-2\ge(5/4)2^p$.
In the exceptional case the three pairs and the triple all span their flat, paying exactly $4=2^p$; the number $q$ of these flats is at most $\binom\ell2/3$ by the disjoint pair count.

Consequently
$$
 T\le 2\ell+4q+\tfrac45(2^\ell-1-\ell-4q)<2^\ell
                    \qquad(\ell\ge6).
$$
For the strict step, $2^\ell-1-\ell-\frac43\binom\ell2>5(\ell-1)$ holds at six and then by taking differences.

For $\ell=5$, there is at most one remaining flat of size at least four. Two distinct size-four ones would share a triple spanning both, and if the full set is a remaining flat then every size-four set spans the full set. If $p=4$ on the full set, all pairs span it and the cost is $10+16<32$. Otherwise the large flat costs at most eight, and at most three exceptional triangles cost four each, giving $T\le10+8+12<32$.
For $\ell=4$, if $p=3$ on the full set then all pairs span it, giving $T=8+8=16$. Otherwise at most one remaining triangle and at most one remaining size-four flat cost at most four each, so $T\le16$ again.

The true cost divided by $2^n$ is
$$
 \sum_{i=1}^{\ell}2^{w_i-n}
 +\sum_F2^{-\sum_{i\notin J_F}w_i}.
$$
It is nonincreasing as each $w_i$ is increased starting at one, and strictly decreasing when $\ell\ge2$ by the first sum. Thus the desired strict inequality holds for $\ell\ge4$, except possibly $n=\ell=4$.

For $\ell=3$ there is at most one remaining flat, the full set with $p=2$. At total dimension five, class sizes $(3,1,1)$ and $(2,2,1)$ cost at most $12+16=28$ and $10+16=26$, respectively. By the same monotonicity this suffices for $n\ge5$. For $\ell=2$ only the individual classes are charged, giving strict inequality for $n\ge3$. When $\ell=1$, $f$ is constant on nonempty sets and $P_f$ is a box.

## 3. Small dimensions and parallelotopes

In the outstanding cases $3\le n\le4$ and $\ell\ge3$, $P_f$ cannot be a parallelotope. Indeed then $K_f$ would be a linear crosspolytope, with $2n$ vertices in $n$ opposite pairs represented by linearly independent vectors. Under independent coordinate sign flips a vertex of support size $s$ gives $2^{s-1}$ such pairs in an $s$-space, so $s\le2$. Each orbit spans its coordinate support, and distinct orbits have disjoint supports by independence. Every coordinate occurs, and the maximum absolute value of coordinate $i$ is $f(\{i\})$, attained already on its coordinate axis. Therefore an orbit has those respective maximal magnitudes on its support.

More explicitly, a crosspolytope with these orbits has defining inequalities
$$
 \sum_{O}\max_{i\in O}|x_i|/f(\{i\})\le 1,           \tag{1}
$$
where $O$ runs over the singleton or two-coordinate blocks. Its polar $P_f$ has vertices obtained by selecting exactly one coordinate in each block, with value $\pm1/f(\{i\})$. Equivalently these are its facet normals normalized for (1), as seen by writing the polar as a product of intervals and diamonds. Every such vertex must equal a signed generator on its support, forcing all selected singleton values to agree. There are at least two blocks when $n\ge3$, so all singleton values agree. Any two coordinates from different blocks occur together in such a generator; their pair value must then equal this common singleton value by monotonicity. Thus all elements belong to a single parallel class, contrary to $\ell\ge3$. Sun–Vritsiou now yields strictness.

In dimension two scale coordinates on the polar so the generators become $(\pm1,0),(0,\pm1),(\pm a,\pm b)$, where $a=f(\{1\})/f(E)$ and $b=f(\{2\})/f(E)$. Here $a,b\in(0,1]$ and $a+b\ge1$. The sum-one case is a diamond and $a=b=1$ gives a box. Otherwise, after a possible swap take $a<1$, and write
$$
 \lambda=(1-a)/b,\qquad \mu=(1-b)/a.
$$
The body has inequalities $|x|+\lambda|y|\le1$ and $\mu|x|+|y|\le1$ with $0<\lambda<1$, $0\le\mu<1$. The responses $(0,1),(1,-1),(-1,-1)$ illuminate: the first covers the upper corners and upper axis generator, the others cover their corresponding lower corners, horizontal axis generators and the lower axis generator. Four antipodally paired responses also suffice by §1 when $\ell=2$. In dimension one the body is an interval. Finally all parallelotopes require $2^n$ directions by their cube coordinates. $\square$
