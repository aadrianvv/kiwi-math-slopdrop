# A sharp subspace inequality and the linear entropy threshold

This note evaluates the entropy optimization of the [induced matching theorem](../../p7c-entropy.md) when the approximating entropy vectors come from linear maps on uniform finite vector spaces. A common field is used for all variables in a single law. Its size, characteristic and the dimensions may change from law to law.

**Theorem.** For every integer $r\ge 2$ let $I_r$ be the pattern with assigned and allowed sets both equal to the diagonal. Restrict its entropy optimization to linear laws as above. Then
$$
 \tau_{\rm lin}(I_r)
 =1-\frac{\lfloor r^2/2\rfloor}{r(r-1)}
 =\frac{\lceil r/2\rceil-1}{2\lceil r/2\rceil-1}.
$$
Thus the values for $r=3,4$ are $1/3$, for $5,6$ they are $2/5$, and for $7,8$ they are $3/7$. They tend to $1/2$. This gives upper bounds in the unrestricted problem and shows that any strict improvement on them needs genuinely nonlinear entropy vectors.

## A subspace inequality over every field

Let $U_i,V_i$ be complementary subspaces of an $N$-dimensional vector space $E$ for $1\le i\le r$. The dimensions may vary with $i$. Then
$$
 \sum_{i,j=1}^r\dim(U_i\cap V_j)
 \ \le\ \lfloor r^2/4\rfloor N.                                      \tag{1}
$$
This is sharp even in dimension one by taking $U_i=E$ on $\lfloor r/2\rfloor$ indices and zero elsewhere.

We can extend the field without changing any dimensions and pick distinct scalars $t_1,\ldots,t_r$. We use the following elementary polynomial fact. Let $W_i,Z_i$ be subspaces of a common space with $W_i\cap Z_i=0$. If a vector-valued polynomial $F(x,y)$ of degree at most $a$ separately in each variable has
$$
 F(t_i,y)\in W_i[y],\qquad F(x,t_i)\in Z_i[x],\qquad 2a<r,
$$
then $F=0$. Indeed $F(x,x)$ has $r$ roots so is zero. Divide by $x-y$. The quotient has degree at most $a-1$ separately in each variable and obeys the same constraints, as is seen by reducing modulo $W_i$ or $Z_i$ and cancelling the nonzero univariate scalar factor. Iteration proves the assertion.

Put $k=\lfloor r/2\rfloor$. Consider arrays $z=(z_{ij})$ with $z_{ij}\in U_i\cap V_j$. Send each array to its moments
$$
 R_{ib}=\sum_{j=1}^r t_j^b z_{ij}\in U_i,\qquad
 S_{aj}=\sum_{i=1}^r t_i^a z_{ij}\in V_j,\qquad 0\le a,b<k.
$$
This map is injective. To see it, the kernel of the scalar $k$-row moment matrix is the space of vectors
$$
 (w_i P(t_i))_{i=1}^r,\qquad
 w_i=\prod_{j\ne i}(t_i-t_j)^{-1},\quad \deg P\le r-k-1.
$$
Indeed their moments vanish by comparing the degree $r-1$ coefficient in Lagrange interpolation, and the dimensions agree. Applying this kernel description on both axes gives $z_{ij}=w_iw_j F(t_i,t_j)$ for one vector-valued polynomial of separate degrees at most $r-k-1$. Equivalently, the arrays killed on both axes form the tensor product of the two scalar kernels with $E$, by choosing a basis adapted to the kernel. Interpolating each row and column gives the polynomial fact's constraints with $W_i=U_i$, $Z_i=V_i$. Since $2(r-k-1)<r$, the array vanishes.

The target of the moment map has dimension $krN$, and the outputs obey the $k^2$ vector identities
$$
 \sum_i t_i^a R_{ib}-\sum_j t_j^b S_{aj}=0\quad (0\le a,b<k).
$$
They impose $k^2N$ independent scalar constraints. Indeed if functionals $\ell_{ab}\in E^*$ give a linear dependence on the full target, put $G(x,y)=\sum_{a,b}\ell_{ab}x^a y^b$. The coefficients of the independent $R_{ib}$ and $S_{aj}$ show that $G(t_i,y)\in U_i^\perp[y]$ and $G(x,t_i)\in V_i^\perp[x]$, with annihilators in the dual space. Since $U_i+V_i=E$, the two annihilators have zero intersection. The polynomial fact with $a=k-1$ gives $G=0$. Injectivity now bounds the domain dimension by $k(r-k)N$, proving (1).

## Entropy application

For a uniform finite vector space over $\mathbb F_q$, linear observables have joint entropy equal to the dimension of the sum of their row spaces times $\log q$. Write $M=m/\log q$ for the scale of the entropy optimization measured in dimensions. Thus the row spaces $U_i,V_i$ each have dimension $M+o(M)$, and each aligned sum $U_i+V_i$ has dimension $2M+o(M)$. For every $i\ne j$ one has
$$
 \dim(U_i\cap V_j)\ge (1-s)M-o(M).
$$
These relations hold even if $M$ stays bounded.

To apply (1) with these approximate hypotheses first extend the field to an infinite one. Project generically to dimension $N=\max_i\dim(U_i+V_i)=2M+o(M)$, injectively on each of the finitely many aligned sums. Such a map exists because each rank requirement is a nonempty Zariski open condition on the matrix entries. Projected intersections can only increase in dimension, since the maps are injective on the original intersections. For each $i$ remove the intersection with $U_i$ from $V_i$ by passing to a complement inside $V_i$, losing $o(M)$ dimensions, and extend the reduced $V_i$ to a complement of $U_i$ in the target. Each required crossing intersection has lost at most $o(M)$ dimensions. Equation (1) gives
$$
 r(r-1)(1-s)M-o(M)\le \lfloor r^2/4\rfloor (2M+o(M)),
$$
as desired.

Equality follows from balanced coordinate swaps. Take two independent strings of uniform field symbols indexed by all $k$-subsets of $[r]$. In pair $i$ swap the two symbols in precisely the coordinates containing $i$. Each aligned pair of strings has full joint entropy. For $i\ne j$ the fraction of coordinates where the first string of pair $i$ coincides as a random variable with the second string of pair $j$ is
$$
 \frac{2\binom{r-2}{k-1}}{\binom rk}=\frac{2k(r-k)}{r(r-1)}.
$$
All other coordinates use independent symbols, giving the claimed value after repeating the construction independently to any scale. This is the balanced-cut instance of the coordinate swap method of [Alon, Moitra and Sudakov, §2.2](https://arxiv.org/abs/1111.0253).

More generally, define $C_{\rm lin}(s)$ as in the main theorem with the linear restriction. Applying (1) to the $b$ assigned positions of any pattern, with repeated row or column spaces allowed, gives
$$
 (1-s)(b^2-bd^2)\le \lfloor b^2/2\rfloor.
$$
Indeed, for each first assigned position, at most $d^2$ choices of the second have an allowed cross position from the first row to the second column. All others give the necessary lower bound on intersection dimension. Hence
$$
 C_{\rm lin}(s)\ge\frac{1-2s}{2(1-s)}\quad(0\le s<1/2).
$$
Equality holds at each $s=(k-1)/(2k-1)$ by $I_{2k}$. In particular the linear threshold for vanishing is exactly $1/2$, corresponding to power $4/5$ of the deficit. This last assertion concerns the restricted entropy formula. The entropy extraction in the unrestricted graph theorem does not impose linearity.

The [diagonal reduction](diagonal.md) determines the value between these points too.

## Separation from the polymatroid relaxation

Already at five pairs the linear answer exceeds the Shannon relaxation. On ten elements $X_i,Y_i$ indexed by $1\le i\le5$ define a rank $h(S)=22$ whenever $S$ contains an aligned pair. Otherwise let $h(S)=22-d_{ij}$ for $i$ first entries and $j$ second entries in $S$, using the following symmetric table with rows and columns indexed from zero.
$$
 d=\begin{pmatrix}
 22&11&4&1&0&0\\
 11&7&3&1&0&0\\
 4&3&2&1&0&0\\
 1&1&1&0&0&0\\
 0&0&0&0&0&0\\
 0&0&0&0&0&0
 \end{pmatrix}.
$$
Entries beyond $i+j=5$ are immaterial. This is a normalized, nondecreasing submodular function. Indeed $d$ decreases in each coordinate. On the triangle $i+j\le 5$ the table is convex in each coordinate and satisfies $d_{ij}\ge d_{i+1,j}+d_{i,j+1}$ whenever $i+j\le4$, by inspection. These facts give all the two-element submodularity inequalities. Two additions on the same side with no completed pair use convexity. Opposite additions with neither individual addition completing a pair use the displayed inequality, since the final deficiency is nonnegative. If either addition alone completes a pair, monotonicity suffices.

Each singleton has rank 11, each aligned pair rank 22 and every other cross pair rank 15. Thus the Shannon relaxation permits $s=4/11<2/5$. The five-pair submodularity calculation in the earlier transition proof gives the reverse bound on this relaxation. This example makes no assertion of almost entropic realizability.

For a second example satisfying every Kinser inequality on unions, see the [finite certificate](KINSER.md). See also the [source review](NOVELTY.md).
