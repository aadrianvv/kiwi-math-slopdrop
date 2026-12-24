# The number of perfect matchings of a random graph modulo eight

Here $N$ tends to infinity through even integers. Let $A$ be the adjacency matrix of $G(N,1/2)$, put $d=\dim\ker_{\mathbb F_2}A$, and write $P$ for the number of perfect matchings, the integer hafnian of $A$.

**Theorem.** Conditional on each fixed even $d$, the limiting law of $P\bmod8$ is given by the table.

| Binary nullity | Limit |
|---|---|
| 0 | Uniform on $1,3,5,7$ |
| 2 or 4 | Uniform on $0,2,4,6$ |
| 6 | Uniform on $0,4$ |
| 8 | Mass $(1-2^{-35})/2$ at 4 and the remaining mass at 0 |
| At least 10 | Always 0 |

For $d=0,2,4$ the same uniformity within the indicated parity class holds modulo **every fixed power of two**. The [high-bit supplement](supporting/algebra/HAFNIAN-HIGH.md) also gives uniformity on multiples of four at nullity six for every fixed power of two. The unconditional limit is the mixture with weights
$$
 \pi_d=\frac{2^{-d(d-1)/2}}{\prod_{i=1}^{d}(1-2^{-i})}
          \prod_{j\ge1}(1-2^{1-2j})\quad(d\ge0\text{ even}).
$$
We also give a finite limiting law for the first potentially nonzero bit at every fixed nullity. The method is related to the earlier [bipartite calculation](p14c-binary-permanent.md). See the [source notes](supporting/algebra/HAFNIAN-PRIOR.md) for scope.

## 1. Alternating forms

Vectors and matrices in the proof are binary except where integer lifts are specified. The graph matrix is a uniform alternating form, so $N-d$ is even. Conditional on $d$, the kernel $K$ is a uniform $d$-space by invariance under invertible changes of basis. Given $K$, the form induced on $E=\mathbb F_2^N/K$ is uniform nonsingular alternating. The number of $d$-spaces is
$$
 2^{d(N-d)}\frac{\prod_{i=N-d+1}^N(1-2^{-i})}{\prod_{i=1}^d(1-2^{-i})}.
$$
For even $m$ the probability of nonsingularity of a uniform alternating form in dimension $m$ is $\prod_{j=1}^{m/2}(1-2^{1-2j})$. Indeed the first row is nonzero with probability $1-2^{1-m}$, and after fixing a partner the complementary block remaining by alternating elimination is uniform of size $m-2$. Multiplying the subspace count by the number of nonsingular alternating forms on $E$ and dividing by $2^{\binom N2}$ gives the weights in the limit, with summable bound $O(2^{-d(d-1)/2})$.

Choose a uniform ordered basis $v_1,\ldots,v_d$ of $K$. Write $W=K^\perp=E^*$ for the column space, using the coordinate dot product, and use $U=\mathbb F_2^d$ with projection
$$
 q(x)=(x\cdot v_i)_{i=1}^d .
$$
Let $a\odot b$ denote coordinatewise product. Set $p_{ij}=v_i\odot v_j$ for $i\ne j$. Define a four-form indexed by four-element subsets by
$$
 T_{ijkl}=p_{ij}^TAp_{kl}+p_{ik}^TAp_{jl}+p_{il}^TAp_{jk}.
 \tag{1}
$$
We regard $T$ as an element of $\bigwedge^4 U$. For $s\ge0$, let $F_s(T)\in\bigwedge^{4s}U$ be the sum of products over unordered selections of $s$ distinct coordinate monomials of $T$, including their coefficients. Thus the entry for a set of size $4s$ sums the products over its partitions into fours, and $F_0=1$.

**General first-bit law.** Every graph satisfies $2^{\lceil d/4\rceil}\mid P$. This deterministic divisibility bound is sharp for every even $d$. Use $s$ disjoint copies of $K_{3,3}$ at $d=4s$ and add a disjoint four-cycle at $d=4s+2$, since these graphs have $(d,P)=(4,6)$ and $(2,2)$ respectively. Isolated edges may be added freely. In the following limiting laws take $T$ with independent fair entries.

* For $d=4s$, the limiting law of $P/2^s\bmod2$ is that of $F_s(T)$ in the one-dimensional top exterior power.
* For $d=4s+2$ with $s\ge1$, the limiting probability that $P/2^{s+1}$ is odd equals $\tfrac12\Pr(F_{s-1}(T)\ne0)$.

## 2. Deterministic identities

Choose a basis $L_1,\ldots,L_m$ of $W$, $m=N-d$, in pairs indexed by $a=1,\ldots,m/2$, so that
$$
 A=\sum_a (L_{2a-1} L_{2a}^T+ L_{2a} L_{2a-1}^T).
$$
This is the alternating normal form. Paired indices will be denoted $i,i^*$. Choose dual vectors $\lambda_i$ satisfying $L_j\cdot\lambda_i=\mathbf1_{i=j}$.

In the integer algebra on commuting $x_1,\ldots,x_N$ with $x_i^2=0$, let $e_j(L)$ be the elementary symmetric sum of degree $j$ on the coordinates supported by $L$. The polynomial of all matchings, marking their covered vertices, is $\prod_{i<j}(1+A_{ij}x_ix_j)$. Use binary lifts of the $L_i$, and write the actual upper triangular entries as the displayed paired sums over the integers plus an even correction $2C_{ij}$. Then the matching polynomial factors as
$$
 \prod_{i<j}(1+2C_{ij}x_ix_j)\;
 \prod_a\left(\sum_{j\ge0} j!\, e_j(L_{2a-1}) e_j(L_{2a})\right).     \tag{2}
$$
Indeed adding weights on the same edge multiplies the corresponding factors. For a single paired contribution, choose disjoint source and target sets of size $j$ in the two supports, and a bijection between them. The top coefficient is $P$.

Take a term using $h$ corrections and choices $j_a$ from the other factors. Then $h+\sum_a(j_a-1)=d/2$ and its valuation is at least $h+\sum_a\nu_2(j_a!)$. Since $2\nu_2(j!)\ge j-1$, divisibility follows. Equality in the last inequality occurs only for $j=1,3$, and excess one only for $j=0,2$, by counting multiples of two and four.

Modulo two the algebra is the exterior algebra, and $e_1(L)=L$, $e_3(L)=L e_2(L)$. Put
$$
 S_a=e_2(L_{2a-1})e_2(L_{2a}),\qquad S=\sum_a S_a.
$$
The operation $F_s$ on four-forms commutes with linear maps and satisfies the divided power addition identity $F_s(B+D)=\sum_{j=0}^s F_j(B)F_{s-j}(D)$. Indeed in the integer exterior algebra it is the integral polynomial $B^s/s!$, by expansion on monomials of degree four. These polynomial identities reduce modulo two. For a product of two two-forms all $F_j$ with $j\ge2$ vanish in characteristic two, since each two-form's integer $j$th power is divisible by $j!$. Thus $F_s(S)$ sums exactly the products of $s$ distinct $S_a$.

The $ij$ coordinate of the projection of $e_2(L)$ under $q$ is $(L\cdot v_i)(L\cdot v_j)+L\cdot p_{ij}$. This follows by removing the equal-coordinate terms in the product. For $L\in W$ only the last term remains. Consequently $q(S)=T$ by the paired expansion of $A$, using the same letter $q$ on exterior powers. When $d=4s$, equality in the valuation count needs no corrections, with $s$ pairs using $j=3$ and all others $j=1$. Since $3!/2$ is odd, after division by $2^s$ the bit is the top coefficient of
$$
 L_1\cdots L_m\,F_s(S),
$$
which equals $F_s(T)$ as projection along $W$ gives the quotient top coordinate. This proves the claimed finite identity, including $d=0$.

### The residual formula for $d=4s+2$

Suppose $s\ge1$ and $F_s(T)=0$. Write $B_A$ for the inverse alternating pairing on $W=E^*$, and extend it to ambient vectors by projecting onto $W$ along any fixed complementary space. Call this extended pairing $B'$. For each triple $I=\{i,j,k\}$ put
$$
 Z_I=v_i\odot A p_{jk}+v_j\odot A p_{ik}+v_k\odot A p_{ij}.
$$
Then the bit of $P/2^{s+1}$ is
$$
 \sum_{\{I,J\}} (F_{s-1}(T))_{[d]\setminus(I\cup J)}\,B'(Z_I,Z_J),
 \tag{3}
$$
over unordered disjoint triples. The complement for the projection can be chosen from $K$ alone.

To prove this choose the duals $\lambda_i$ to vanish on the chosen complement. For each basis pair with indices $u,u^*$ project along all other basis rows to the quotient of dimension $d+2$, using coordinates $q$ and the two extra coordinates $\lambda_u,\lambda_{u^*}$ acting by dot product. The components of $S$ involving just one extra coordinate, say $\lambda_u$, have triple coefficients $\lambda_u\cdot Z_I$. Indeed the mixed coefficient of $e_2(L_j)$ is $L_j\cdot(v_i\odot\lambda_u)$ in positions $i,\lambda_u$, by the same equal-coordinate calculation. Summing over the paired rows gives the assertion.

Only one unit of excess is available in the doubled valuation count. A single correction contributes zero since it multiplies $F_s(T)$. With no correction one distinguished pair takes $j=0$ or $j=2$ and all others take $j=1,3$. For that distinguished pair the two cases together give the top coordinate of the projection of $F_{s+1}(S)$ just described. In the first case choose $s+1$ occurrences of $S_a$ excluding the distinguished pair. In the second include its $S_a$ and choose $s$ others. This uses $2!/2=1$ and $3!/2=3$. In the projected divided power the term using a four-form entry with both extra coordinates again contains $F_s(T)$ and vanishes. The remaining terms use one entry with each extra coordinate and $s-1$ ordinary entries. Summing over distinguished pairs gives (3), since
$$
 B'(z,w)=\sum_{u=1}^m (\lambda_u\cdot z)(\lambda_{u^*}\cdot w).
$$

## 3. Random columns and inverse pairings

We record two facts for a uniform nonsingular alternating form in even dimension $m\to\infty$. All indicated numbers of vectors are fixed.

1. Its restriction to any fixed number of independent vectors tends in total variation to a uniform alternating form on those vectors. For a nontrivial Fourier character of the restriction choose a basis starting with the tested vectors so the character involves the first row. Given the form off that row and column, the remaining odd matrix must have a one-dimensional radical, and the first row is uniform subject to pairing to one with the radical generator. By symmetry this generator is uniform nonzero. Unless it equals the prescribed nonzero coefficient vector of the character in the first row, the average is zero. This bounds the bias by $1/(2^{m-1}-1)$.
2. Suppose we fix all pairings with a subspace $H$ of bounded dimension, compatibly with nonsingularity. The first fact still holds on any fixed list independent modulo $H$, uniformly over the prescribed values. To see this, take a nondegenerate complement to the radical $R$ within $H$, and work in its orthogonal complement. Here the remaining prescribed rows are those of $R$. Take a complementary space $D_0$ to $R$ in its orthogonal space within this reduced ambient space, and choose a final space $D_1$ pairing perfectly with $R$ of dimension $\dim R$. In coordinates $R,D_0,D_1$ the first block row is $(0,0,I)$. The free alternating block on $D_0$ must be nonsingular, and the $D_0,D_1$ cross block and alternating block on $D_1$ are free, by expansion along the first rows and columns. The projections of the tested vectors to $D_0\oplus D_1$ are independent. The form there has asymptotically uniform restriction to the span of their $D_0$ projections together with $D_1$, by the first fact and independence of the other blocks. Adding the fixed entries involving $H$ gives the assertion.

The following discussion applies to either parity of the ambient order, provided $m$ is even. For fixed $d$ the columns of the matrix of kernel basis rows $v_i$ exhibit every binary $d$-vector with frequency $2^{-d}+o(1)$ with probability tending to one. Indeed its law is independent uniform columns conditioned on full row rank, an event of probability tending to one. In particular the $p_{ij}$ are independent modulo $K$, by testing a dependence first at columns of weight one and then of weight two. By fact 1 the pairings of their distinct classes under $A$ are asymptotically independent fair bits. Formula (1) takes sums on disjoint triples of entries, so $T$ tends to a uniform four-form.

Expose the columns $Y_{ij}=A p_{ij}$, and write $H$ for their span in $W$. Choose the complement $W'$ used in (3) from $K$ alone. With probability tending to one the vectors $Z_I$ are independent modulo $H+W'$. Here and below a statement about an empty list is vacuous. For a proof, fix a typical kernel basis as above. Before the nonsingularity conditioning, the column variables have the law of independent uniform ambient binary vectors subject to a bounded number of linear constraints. These require membership in $W$ and alternation on the span of the $p_{ij}$ modulo $K$. Indeed, precisely such column data extend to an alternating form by completing those classes to a basis. Conditioning on nonsingularity costs at most a constant factor.

For any nonempty sum of $Z_I$, plus any sum of $Y_{ij}$, one of the vectors $Y_{jk}$ occurs with coordinatewise multiplier a nonconstant affine binary function of the kernel labels. This follows by choosing $\{i,j,k\}$ in the first sum and inspecting the coefficient of $v_i$ for that pair. The multiplier is one on at least a third of the coordinates for large orders. In the independent ambient model the probability of hitting any one specified vector is therefore at most $2^{-N/3}$. Taking a union bound over the boundedly many sums and elements of $W'$ proves the assertion.

Given the columns, the inverse alternating pairing $B_A$ on $W$ is uniform nonsingular subject to
$$
 B_A(Y_{ij},w)=p_{ij}\cdot w \quad (w\in W).
$$
Indeed inversion is a bijection and these equations prescribe exactly the exposed columns of the original form. Thus fact 2 applies to the projections of $Z_I$ onto $W$ along $W'$. All the pairings in (3) are now asymptotically independent fair bits given typical column data. Since $T$ is already determined, when $F_s(T)=0$ and $F_{s-1}(T)\ne0$ the displayed bit is asymptotically fair. To see a nonzero coefficient, partition the six indices complementary to a nonzero entry of $F_{s-1}$ into two triples. If $F_{s-1}=0$ the formula gives zero. This settles the residual case.

## 4. A final vertex

For $d>0$ the joint distribution of $P,T$ at fixed nullity is unchanged up to $o(1)$ in total variation by requiring the last column of kernel labels to equal the last unit vector of $U$. In fact $P,T$ are invariant under simultaneous permutation of graph vertices and coordinates of the kernel basis. Conditioning weights their law proportionally to the empirical frequency of that label, which converges in mean to $2^{-d}$.

Under this additional requirement the exact model is
$$
 A=\begin{pmatrix}B&Bx\\ x^TB&0\end{pmatrix},
 \qquad v_i=(u_i,0)\ (i<d),\quad v_d=(x,1).
$$
Here $B$ is a uniform alternating matrix on $N-1$ vertices with nullity $d-1$, the $u_i$ are a uniform basis of its kernel, and $x$ is an independent uniform binary vector. This follows by the bijection with matrices and ordered kernel bases having the specified last label, since the rank of the bordered matrix is the rank of $B$. In particular the final incident vector $Y=Bx$ is uniform in the image of $B$.

Write $T^0$ for (1) on the first $d-1$ indices. These entries are determined by $B$ and its kernel basis. The remaining entries are **linear** in $x$:
$$
 T_{ijkd}=x\cdot Z_{ijk}(B) .                                     \tag{4}
$$
This follows immediately from (1), since every coordinatewise product of two distinct kernel vectors has last coordinate zero. Fixing those entries thus amounts to a bounded number of linear conditions.

We recall a mixing observation. For integer coefficients $w_i$ with at least $cN$ odd entries, any character of fixed order $2^j$, $j\ge2$, evaluated on the integer sum $\sum_i w_i Y_i$ has exponentially small average, even multiplied by the indicator of specified values in (4). Expand those indicators in binary linear characters of $x$. Each such character averages to zero on the fibers of $B$ or factors through $Y$ as a linear sign. Expand the bounded-codimension condition $Y\in\operatorname{im}B$ into linear signs as well. Averaging over independent uniform bits now gives a factor at most $\cos(\pi/2^j)$ per odd coefficient, regardless of inserted signs.

Let $w_i$ be the hafnian of $B$ deleting vertex $i$. Then $P=\sum_i w_iY_i$ in integers.

### Nullity $4s+2$, including two

Fix a four-form value $T$ with $F_s(T)\ne0$. Permute its index labels if needed so that a nonzero entry of $F_s$ omits the last index. The ordered basis is uniform, so this relabeling is harmless before imposing the last-label requirement. In particular $F_s(T^0)\ne0$.

All $w_i$ are divisible by $2^s$ because the nullity after deleting $i$ is at least $4s$. For the column of labels $b_i=((u_j)_i)_{j<d}$ one has
$$
 w_i/2^s\equiv b_i\wedge F_s(T^0)\pmod2                              \tag{5}
$$
in the top exterior coordinate on $d-1$ labels. Indeed if $b_i=0$, deletion lowers rank by two, since the coordinate hyperplane contains the radical and maps to a hyperplane of the nondegenerate quotient. Thus the nullity becomes $4s+2$ and both sides vanish. Otherwise the radical of the restriction is exactly the old radical intersected with the coordinate hyperplane, and the nullity is $4s$. Use a kernel basis whose first $4s$ members vanish at $i$ and last member is one there. Formula (1) defines an alternating multilinear form on the kernel, since a repeated input leaves a kernel vector in one term and equal remaining terms. The four-form for the deletion is its restriction to those first $4s$ members. The deterministic identity from §2 and naturality of divided powers give (5). Top exterior coordinates are invariant under all binary basis changes.

With high probability a positive fraction of $b_i$ give one on the right, by the label frequencies and $F_s(T^0)\ne0$. Apply mixing to $P/2^s$. This sum is always even, and its characters of order at least four vanish asymptotically even with the chosen $T$ indicator. Thus $P/2^{s+1}$ is asymptotically uniform modulo every fixed power of two on this event. This argument and §3 prove the claimed general first-bit law, since $F_{s-1}=0$ implies $F_s=0$ by expanding a partition at a fixed index.

### Nullities four and zero

For $d=4$ the $w_i$ are even by divisibility. Put $z_i=w_i/2\bmod2$. The deterministic identity for $P/2$ and (4), for **every** $x$, give
$$
 Bz=Z_{123}(B).
$$
By §3 the right side is outside the column span $H$ of the three pair labels, with high probability. It belongs to the image of $B$. Given the exposed columns and kernel of $B$, the coset of $z$ modulo $\ker B$ is the functional on $\operatorname{im}B$ obtained by pairing with this right side under the inverse form. With probability tending to one every representative has weight at least $cN$ for some absolute $c>0$. Indeed under an unrestricted alternating form with the prescribed rows on $H$, pairing a vector outside $H$ against the other free basis vectors gives at least $N-O(1)$ independent bits. Conditioning this form to be nonsingular costs only a bounded factor by the block argument of §3. The number of vectors of weight below $cN$ is $o(2^{N-O(1)})$ for sufficiently small $c$. Thus mixing applies to $P/2$, and the order-two character is balanced since $Bz\ne0$. This gives the stated uniformity.

For $d=0$ the matrix off the last vertex necessarily has nullity one, and its radical generator is uniform nonzero by symmetry. Its entries equal the cofactor parities by the same restriction argument as in (5), using the nullity-zero identity. The final row is uniform subject to pairing to one with this generator. The generator has weight concentrated around half the order, so mixing again applies, with parity fixed to one.

Finally $F_2$ in dimension eight sums 35 products of disjoint pairs of independent bits, one product per complementary pair of four-sets. Thus its parity bias is $2^{-35}$. This completes the table.
