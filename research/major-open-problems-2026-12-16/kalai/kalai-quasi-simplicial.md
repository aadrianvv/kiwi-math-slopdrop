# The quasi-simplicial theorem without uniform Gale data

**Theorem.** Suppose $P=-P$ is a quasi-simplicial $d$-polytope with $n=d+r$ antipodal vertex pairs $\pm v_j$, $r\ge1$ and $d\ge10^6 r$. Then $s(P)>3^d$. Here quasi-simplicial means that all proper faces other than facets are simplices. Neither linear nor affine general position of the representatives is required. This is a structural extension of the separate [uniform linear-Gale theorem](kalai-uniform-gale.md), whose numerical bound is stronger in its own range.

We use the [equivariant link restriction lemma](kalai-link-restriction.md). We first give a finite-dimensional substitute for the uniform product-basis argument.

## 1. A Walsh matrix with vector columns

Let $v_S$ be nonzero vectors in a real space of dimension at most $D$, indexed by **distinct** subsets $S\subset[b]$ from some family. Let linear functionals $\lambda_x$ be indexed by **distinct** words $x\in\{\pm1\}^b$ from some set $X$. Suppose for each $x\in X$, at least $B$ of the numbers $\lambda_x(v_S)$ are nonzero. Then
\[
        \operatorname{rank}\bigl(x_S\lambda_x(v_S)\bigr)_{x,S}
                       \ \ge\ \frac{|X|B}{2^b D},\qquad
                       x_S=\prod_{j\in S}x_j .                   \tag{1}
\]

To see this, take a nonzero subspace of maximal density (number of vectors in it divided by its dimension). One can take the span of vectors it contains. Remove these vectors and repeat on the images of the others in the quotient by this subspace, through exhaustion. This gives blocks of vectors, in spaces $U_j$ of dimensions $D_j$ (subspaces of successive quotients), with sizes $N_j$. The densities $N_j/D_j$ are nonincreasing: otherwise the inverse image of the next chosen subspace would have larger density than its predecessor. Assign a row to the first block on which the functional is not identically zero. The row vanishes on earlier blocks, so it induces a linear functional on $U_j$. For every occupied block its density is at least $B/D$: all the nonvanishing columns of an assigned row occur in this block or later, and the sum of all the dimensions is at most $D$. The whole matrix is block triangular in this assignment, so it suffices to show that each diagonal block has rank at least its row count times $N_j/(2^bD_j)$.

Within a block let $N=N_j$, $p=D_j$ and use its vector representatives in $U_j$. There are invertible changes of coordinates $G$ for which
\[
            \sum_S\Pi_{G v_S}\ \longrightarrow\ (N/p)I,
\]
where $\Pi$ projects onto the indicated line in a fixed Euclidean structure. Here is a short proof. The constant vector $p/N$ on the indices belongs to the convex hull of basis indicators: for every subset the sum of these weights is at most its rank by the density bound, and the total weight is $p$. For any linear objective order indices by decreasing coefficient. The greedy basis realizes the rank in every initial segment, hence dominates the constant vector by summation by parts. Separation proves the claim. The function
\[
              \sum_S\log\|Gv_S\|-(N/p)\log|\det G|
\]
is therefore bounded below by the determinant inequality applied to each basis and averaged with the convex combination. Its derivative along $e^{tJ}G$, $J$ symmetric, is the pairing with $\sum_S\Pi_{G v_S}-(N/p)I$ at $t=0$. The second derivative is uniformly bounded for $\|J\|_F=1$, since the squared norm is a positive sum of exponentials with rates in $[-2,2]$. On a minimizing sequence all these derivatives tend uniformly to zero by taking a short descent step otherwise, proving the limit.

In the Hilbert space of $U_j$-valued functions on the word cube, the projection onto the direct sum of the channels $x_S G v_S$ has each diagonal block $2^{-b}\sum_S\Pi_{G v_S}$ by orthogonality. Compose with the projection at each assigned row-word onto the kernel complement of its nonzero functional precomposed by $G^{-1}$, and project to zero at all other words. The resulting rank equals the diagonal block rank of the matrix. It is at least the trace of the product of the two projections, since the latter is the squared Frobenius norm of their product. Taking the limit gives the desired block bound and proves (1).

## 2. Proper flats and grouped facets

Let $A=(a_1,\ldots,a_n)$ have rows a basis of the relations on $v_1,\ldots,v_n$. For a nonsimplex facet $F$, its missing set $T$ consists of pairs neither of whose vertices is in $F$. Its other vertices are $\epsilon_j v_j$, $j\notin T$. Put $t=|T|$. Then $t<r$ and the columns on $T$ are independent, since $\ker A$ is the evaluation space of the $v_j$ and the vertices of $F$ span $\mathbb R^d$. Write $\alpha_j$ for the remaining columns in the quotient by $\operatorname{span}\{a_j:j\in T\}$, of dimension $q=r-t$. Regard them also as linear forms in a polynomial ring in $q$ variables. The quotient defining $D_F$ is precisely the result of sending the selected variables $x_{\epsilon_j v_j}$ to $\epsilon_j\alpha_j$ and imposing the boundary nonfaces, as follows directly from the linear relations. Equivalently the full space of affine dependences of the vertices of $F$ consists of $(\epsilon_j w(\alpha_j))_{j\notin T}$, where $w$ ranges over the dual of this quotient space; linear dependences are affine because a supporting linear functional takes value one throughout $F$.

**Flat observation.** In any proper linear subspace, the signed projected columns it contains admit a common strictly positive functional. Otherwise some nonempty collection in that subspace has a positive dependence. Extend its positive coefficients by zero on the other indices. By orthogonality to all affine dependences, these are evaluations of an affine function on the vertices of $F$. Its zero set exposes a nonempty proper face of $F$ (the columns span the whole quotient, so there is an outside index). But the vertices on this zero set are dependent, by taking a nonzero $w$ annihilating the chosen proper subspace. This contradicts that $F$ is simplicial. In particular no projected column is zero; in dimension one the same argument uses the zero subspace.

Set $L=\sum_{j=0}^r\binom nj\le (en/r)^r\le2^{d/40000}$. The last inequality follows from $3(x+1)\le2^{x/40000}$ at $x=d/r\ge10^6$, by evaluation and comparison of logarithmic derivatives. Consequently every degree-$i$ component of the polynomial ring in $q$ variables for $i\le m=\lfloor(d-1)/2\rfloor$ has dimension at most $L$. Each signed projected proper flat can occur with at most $2L$ sign patterns, by the flat observation and the central hyperplane arrangement bound $2\sum_{j<q}\binom{n-1}j$.

For each fixed $T$ put $u=\lfloor d/40\rfloor$. Repeatedly delete the remaining indices lying in a proper subspace if there are at least $u$ of them, until no such subspace remains. These choices use only the projected columns, not their signs. There are at most 41 rounds, since $n/u<41$. Group the facets by $T$ and all the signs on deleted blocks. The total number of groups is at most
\[
                G=L(2L)^{41}\le2^{d/500}.
\]
The remaining set $C$ has cardinality $b$ determined by $T$, and the remaining signs distinguish all members of the group. On $C$ every proper subspace contains fewer than $u$ columns.

## 3. The rank from a group

Suppose $b>d/3$, put $c=b-u$, and take $1\le i\le\min(m,c+1)$. Consider any collection of $N$ facets of this group with $g_i(F)>0$. For each such facet choose a nonzero functional on $(D_F)_i$, then pull it back to a functional $\lambda_F$ on the degree-$i$ forms on $q$ variables. There are at least $\binom c{i-1}$ subsets $S\subset C$ of size $i-1$ for which
\[
                   \beta\longmapsto\lambda_F\left(\beta\prod_{j\in S}\alpha_j\right)
\]
is not the zero linear functional. Indeed start from the nonzero functional on degree $i$. At each successive choice, the linear forms whose multiplication kills the current functional on the next lower degree lie in a proper subspace, since products span. After $k$ choices there remain at least $c-k$ good unused columns, giving the stated bound after dividing by $(i-1)!$. One can take a single linear form $\beta$ avoiding all the finitely many prohibited hyperplanes for the good pairs $(F,S)$.

Now apply (1) to $v_S=\beta\prod_{j\in S}\alpha_j$ and the remaining sign words. This matrix factors through the anti-invariant simultaneous map of the link lemma: multiply $\prod_{j\in S}(x_{v_j}+x_{-v_j})$ by a linear combination of the differences $x_{v_j}-x_{-v_j}$ realizing $\beta$ (the projected columns span). At each facet the result is exactly the sign character times $v_S$ in the quotient. Thus
\[
                  R_i\ge \frac{N}{2^b L}\binom c{i-1}.           \tag{2}
\]
If many groups use degree $i$, the maximum of their lower bounds is at least the sum divided by $G$. Hence one can allocate from $2^{d-i}\Delta_i$ to each selected facet in a given group the amount
\[
                   \frac{2^{d-b}}{GL}\binom c{i-1}2^{-(i-1)}.   \tag{3}
\]

## 4. Long, intermediate and short local Hilbert functions

For each group with $b>d/3$ use the two distinct degrees $i_H=\lfloor(c+1)/3\rfloor+1$ and $i_L=\lfloor(c+1)/6\rfloor+1$, both between 2 and $m$. They may vary between groups, but within each group no facet is charged twice.

If $g_{i_H}(F)>0$ then (3) in that degree covers the full cost $g_F(2)-1\le2^{d/2+1}L$. Indeed its binomial factor is at least $(3/2)^c/(c+1)$ by the binomial mode. We have $b\le n$, $u\le d/40$, and
\[
 \log_2\big(2^{d-b}(3/2)^c\big)
       \ \ge\ d-b+(29/50)(b-u)\ >\ .56d ,
 \qquad GL^2(n+1)\le2^{.01d}.
\]
Here $3/2>2^{29/50}$ and the second estimate follows directly from the displayed bounds on $G,L$ and $d\ge10^6$.

If $g_{i_H}(F)=0$ but $g_{i_L}(F)>0$, its cost is at most $2^{i_H}L$ since $D_F$ is standard graded and its degree-$i_H$ component vanishes. Use (3) at $i_L$. With $k=i_L-1$ the binomial factor is at least $(6/5)^c(5/2)^k/(c+1)$ by the mode with weight $1/5$. Since $6/5>2^{1/4}$ and $5/2>2^{5/4}$, the log of the numerator including $2^{d-b}$ is at least $d-b+11c/24-5/4>.44d$, which suffices as $i_H\le n/3+2$.

If $g_{i_L}(F)=0$, some subset $B$ of at most $i_L$ vertices is a nonface of $\partial F$; otherwise the quotient before imposing nonfaces, a polynomial ring in $q>0$ variables, would still be nonzero in that degree. The remaining signed projected columns outside $B$ have no strictly positive dependence using every one of them, since such coefficients extended by zero would expose the missing face. By separation there is a nonzero functional nonnegative on those columns (if their span is proper, use the flat observation directly). On the subspace of its zeros the flat observation permits a perturbation to strict positivity. Perturb once more to avoid zeros everywhere. Hence the signs outside $T$ differ on at most $i_L$ indices from a strict chamber word. With $J=\lfloor n/6\rfloor+2$ all such facets, over all groups, number at most $2L^2(6/5)^n5^J$ by choosing $T$, the chamber, and at most $J$ sign changes. Their cost is bounded by $2L^3(6/5)^n10^J$.

Finally, groups with $b\le d/3$ have total cost at most $G2^{d/3}2^{d/2+1}L$. The sum of this and the preceding short-facet bound is less than $2^d$ by the bounds on $L,G$ and $6/5<2^{4/15}$, $10<2^{10/3}$. This is strictly covered by the still unused $2^{d-1}\Delta_1=r2^d$. By the link restriction lemma this proves the claim.
