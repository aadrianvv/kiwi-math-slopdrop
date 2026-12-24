# Classifying middle $g$-number one below the missing-face threshold

Research draft. Proposed proof, pending external review. The numerical input is the [two-form injection theorem](MODIFIED-G.md), part 1; the stress argument below does not require the stress-reconstruction result.

**Theorem.** Let $k\ge3$ and let $\Delta$ be a simplicial $(2k-1)$-dimensional $\mathbb F_2$-homology sphere, including the homology-sphere conditions on links. Suppose all missing faces (inclusion-minimal nonfaces) have dimension at most $k-1$. Then $g_k=h_k-h_{k-1}=1$ if and only if
$$
 \Delta=\partial\sigma^{a_1}*\partial\sigma^{a_2}*\partial\sigma^{a_3},
 \qquad a_1+a_2+a_3=2k,\qquad 2\le a_j\le k-1.
 \tag{1}
$$
Here $\sigma^a$ denotes an $a$-simplex.

This answers [Novik–Zheng, Question 6.3, v2](https://arxiv.org/pdf/2601.10072v2#page=19). Their Theorem 5.6 covers $k=3$, and their Theorem 4.1 already treats the case where the largest missing-face dimension is exactly $k$. The [January 2026 version, Question 6.3](https://arxiv.org/pdf/2601.10072v1#page=18) asked more restrictively for just the models $K(i,2k-1)$. That list is too short, as reflected in the revised question: for example $k=6$ allows $3,4,5$, whereas the models in the indicated range have a repeated factor. The contribution here is the necessity of (1), not the observation about this earlier list.

## 1. A rank-one edge-link implication

We prove
$$
 g_k(\Delta)=1\quad\Longrightarrow\quad
 g_{k-1}(\operatorname{lk}_\Delta(uv))=1
 \quad\text{for every edge }uv.                            \tag{2}
$$
We use the two-star construction of [Novik–Zheng, Lemmas 3.1 and 3.3](https://arxiv.org/pdf/2601.10072v2#page=9). Their argument obtains a nonzero stress. For (2) we must control **rank over the enlarged coefficient field**, not just nonvanishing on vectors over a smaller field. We give the construction and the extra rank argument explicitly. We do not assume a general inequality between these two $g$-numbers.

### Stress spaces and the two lifts

Write $d=2k$. Over a characteristic-zero function field take $d$ generic linear parameters $\theta$ on the face ring of $\Delta$, plus an additional generic linear form $\ell$. For any subcomplex $\Gamma$ of $\Delta$ denote by $S_j(\Gamma)$ the dual of degree $j$ of its face ring modulo $\theta$. Thus these functionals are evaluated on monomials, and are zero at all monomials with support outside $\Gamma$; absent vertices are set to zero. Inclusion gives inclusions of these dual spaces. Write $\partial_\ell$ for the dual of multiplication by $\ell$, sending $S_j$ to $S_{j-1}$. The kernel on $S_k(\Delta)$ has dimension $g_k(\Delta)$ by generic Lefschetz. These are the usual linear and affine stress descriptions, up to a harmless diagonal rescaling taking $\ell$ to a sum of variables.

We use the standard face-ring theorem and generic Lefschetz for mod-two homology spheres over the characteristic-zero generic field, by [Karu–Xiao, Theorems 1.2–1.3](https://arxiv.org/pdf/2204.07758#page=3). In particular,
$$
 \partial_\ell:S_k(\operatorname{st}(w))\longrightarrow S_{k-1}(\operatorname{st}(w))
 \tag{3}
$$
is an isomorphism at every vertex $w$. Indeed, elimination of the cone variable identifies the parameter reduction with that of the link, of socle degree $2k-1$, and $\ell$ induces a generic form. The same elimination for an edge star gives the parameter reduction of the edge link. These assertions about genericity follow also by pivoting the parameter matrix in the columns of the cone vertices: after fixing the invertible pivot block and eliminating those columns, the remaining parameter rows on the link and the induced additional linear form have generic coefficients.

Fix $uv$ and write $L=\operatorname{lk}_\Delta(u)$, $D=\operatorname{st}_L(v)$. Work in coordinates obtained by row operations on $\theta$, and normalization of $\ell$, in which the first $d-1$ parameters $\theta'$ involve only variables other than $X_u$, and
$$
 \theta_d=X_u-\sum_{i\ne u}z_i X_i,\qquad
 \ell=X_u+\sum_{i\ne u}(c_i-z_i)X_i.
$$
The entries of $\theta'$, the $c_i$ and the $z_i$ are jointly independent indeterminates. Indeed this chart is obtained by dividing a generic last parameter by its coefficient at $u$, subtracting multiples from the other rows and dividing $\ell$ by its coefficient at $u$. On retaining the original pivot-column coefficients as extra parameters the change is rationally invertible, and those extra parameters are not needed.

Let $K=\mathbb Q(\theta',c)$, $F=K(z)$, with $c$ also denoting the form $\sum_{i\ne u} c_i X_i$. Temporarily denote by $S'_j$ the analogous spaces on $L$ and $D$ with $d-1$ parameters $\theta'$ over $K$. The map $\partial_c:S'_k(L)\to S'_{k-1}(L)$ is an isomorphism. Let
$$
 W=(\partial_c)^{-1}\big(S'_{k-1}(D)\big)\subseteq S'_k(L),
 \quad U\ \text{a $K$-linear complement of }S'_k(D)\text{ in }W.
$$
Then
$$
 q:=\dim_K U
 =h_{k-1}(\operatorname{lk}(uv))-h_k(\operatorname{lk}(uv))
 =g_{k-1}(\operatorname{lk}(uv)).
$$
Here $D$ is the cone on the edge link and that link has socle degree $2k-2$. Also $q\ge1$ by part 1 of the [two-form theorem](MODIFIED-G.md), applied to the link with $(a,b)=(0,k-1)$ and missing-face cap $k-1$. The cap passes to links, since a minimal nonface of a link must be contained in a minimal nonface of the original complex obtained by adjoining the linking face.

For $\lambda\in U$ let $\lambda^u\in S_k(\operatorname{st}(u))$ be the lift by eliminating $X_u$, so that
$$
 \lambda^u(X^A)=\lambda(X^A),\qquad
 \lambda^u(X_u X^M)=\sum_i z_i\lambda(X^M X_i)                \tag{4}
$$
for monomials in the other variables of degrees $k,k-1$, respectively. All monomials here may have repetitions. Since $\ell$ reduces to $c$, the stress $\partial_\ell\lambda^u$ comes from the lift of $\partial_c\lambda$ and lies in $S_{k-1}(\operatorname{st}_\Delta(uv))$: the cone on $D$ is precisely that star. Hence it lies also in $S_{k-1}(\operatorname{st}(v))$. Use (3) to take its unique inverse image $\lambda^v$ there. Thus
$$
 \lambda^u-\lambda^v\in\ker(\partial_\ell:S_k(\Delta)\to S_{k-1}(\Delta)).
$$

### The rank argument

As $g_k(\Delta)=1$, the matrix of these differences, with columns indexed by a basis of $U$ and rows by degree-$k$ monomials, has rank at most one over $F$. Keep just the following rows; they are unaffected by $\lambda^v$.

* For every degree-$k$ monomial $X^A$ outside $\operatorname{st}_\Delta(v)$ not involving $u$, keep the constant row $\lambda\mapsto\lambda(X^A)$.
* For every degree-$(k-1)$ monomial $X^M$ outside $D$ not involving $u$, keep the row for $X_u X^M$. Indeed $X_u X^M$ has support in $\operatorname{st}_\Delta(v)$ exactly when $X^M$ has support in $D$. Its row is the linear polynomial in (4).

We include zero rows, for example for nonfaces. These rows jointly separate the vectors of $U$ over $K$. To see this, a nonzero $\lambda\in U$ cannot be supported on $D$, so some $X^A$ with support $A$ in $L$ but not in $D$ has nonzero value. If $A\cup\{v\}$ is not a face of $\Delta$, we have a nonzero constant evaluation. Otherwise $A\cup\{u,v\}$ is a nonface but $A\cup\{u\}$ and $A\cup\{v\}$ are faces. A minimal nonface in $A\cup\{u,v\}$ must be $\tau\cup\{u,v\}$ for some $\tau\subseteq A$ of size at most $k-2$. Delete any occurrence from $X^A$ retaining $\tau$ in the support. The resulting $X^M$ is outside $D$ and its linear-polynomial row evaluates nontrivially at $\lambda$, since the coefficient corresponding to that deleted occurrence is $\lambda(X^A)$.

Here is the elementary rank-one fact used next. In a nonzero matrix of constant or homogeneous linear rows in $K[z]^q$, rank one over $K(z)$ implies either all rows are polynomial multiples of a single nonzero constant row, or all rows are **constant** multiples of a single linear row with at least two nonproportional entries. Indeed a constant direction of any row gives the first alternative, by reading off one coordinate to compute the multiples. Otherwise pick a row with two nonproportional linear entries; its entries have no common nonconstant factor, so by unique factorization every proportional polynomial row is a polynomial multiple, and the degree bound makes the multiples constant.

In the first alternative separation over $K$ forces $q=1$. Suppose instead that the second holds. All constant rows vanish, and there are constants $b_M\in K$ and linear functionals $d_i\in U^*$ with
$$
 \lambda(X^M X_i)=b_M d_i(\lambda)
 \quad\text{for all the second-kind rows and all }i\ne u.
 \tag{5}
$$
Here $\sum_i z_i d_i$ is the common linear row and the $d_i$ span a space of dimension at least two.

Choose $M,i_0$ with $b_M d_{i_0}\ne0$. Since the constant rows vanish, the support $A$ of $X^M X_{i_0}$ satisfies $A\cup\{v\}\in\Delta$. Also $A\in L$ and $\operatorname{supp}(M)\notin D$. As above there is a minimal nonface $\tau\cup\{u,v\}$, now chosen inside $\operatorname{supp}(M)\cup\{u,v\}$, with $|\tau|\le k-2$. Choose an occurrence $j$ of $X^M$ which can be removed while retaining $\tau$. For **every** $i\ne u$, $X^{M'}=X^M X_i/X_j$ still contains $\tau$ in its support and is therefore outside $D$, so its row is present, even if zero. By symmetry of monomials and (5),
$$
 b_M d_i=b_{M'}d_j\qquad(i\ne u).
$$
As $b_M\ne0$ this contradicts the required dimension of the span of the $d_i$. Thus $q=1$, proving (2).

## 2. Forcing the number of vertices

Fix $v$ with $m$ neighbors. The link has dimension $2k-2$. By (2) and McMullen's identity,
$$
 m=\sum_{w\in\operatorname{lk}(v)}g_{k-1}(\operatorname{lk}(vw))
   =(k+1)g_{k-1}(\operatorname{lk}(v)).
$$
The sum is over link vertices. Indeed the general identity in a $(D-1)$-sphere at index $j$ is $(j+1)g_{j+1}+(D-j+1)g_j$ for the sum of the link $g_j$'s; take $D=2k-1$, $j=k-1$ so $g_k=0$ by symmetry. See [Novik–Zheng, Lemma 2.6](https://arxiv.org/pdf/2604.16905#page=6). By part 1 of the two-form theorem for this odd-socle link at indices $1,k-1$,
$$
 m\ge(k+1)g_1(\operatorname{lk}(v))=(k+1)(m-2k).
$$
Hence $m\le 2k+2=d+2$. With $n=f_0(\Delta)$, part 1 of the same theorem for $\Delta$ at indices $1,2$ gives $g_2\ge g_1$. Therefore
$$
 (d+1)n-\binom{d+2}2\le f_1(\Delta)\le\frac{(d+2)n}{2},
 \qquad n\le\frac{(d+1)(d+2)}d<d+4.
$$
On the other hand $n\ge d+3$ by [Goff–Klee–Novik, Theorem 3.1](https://sites.math.washington.edu/~novik/publications/missing-faces.pdf#page=5), since $\lceil 2k/(k-1)\rceil=3$. Thus $n=2k+3$.

## 3. The three factors

For clarity we do not require an equality characterization from a minimal-vertex theorem. Write $r_1,\ldots,r_b\le k$ for the sizes of the missing faces. The codimension-three Gorenstein Hilbert numerator gives
$$
 (1-t)^3 h(\Delta,t)=1-\sum_{j=1}^b t^{r_j}
                   +\sum_{j=1}^b t^{n-r_j}-t^n.              \tag{6}
$$
Indeed, in a parameter reduction the three remaining polynomial variables present an Artinian Gorenstein algebra of socle degree $2k$. The first Koszul homology on these variables has one generator in each degree $r_j$, counting multiplicities: a minimal free resolution of the face ring stays exact and minimal upon reducing by the regular linear parameters, by the parameter Koszul resolution and homogeneity. The first homology thus records the minimal nonface generators. Pairing complementary exterior powers and complementary degrees in the Artinian algebra gives perfect duality between Koszul homologies $p$ and $3-p$ in internal degrees adding to $2k+3=n$ (the differentials are adjoint up to sign). The alternating sum of Hilbert series gives (6).

Differentiating at $1$ gives $\sum_j(n-2r_j)=n$. Taking the coefficient of $t^k$ after dividing (6) by $(1-t)^2$ gives
$$
 1=g_k=k+1-\sum_j(k+1-r_j).
$$
As $n-2r_j=2(k+1-r_j)+1$, these equations give $b=3$. The three minimal nonfaces must be pairwise disjoint: otherwise two vertices would meet all three, leaving a face of size $n-2>d$. They cover all vertices, since a vertex in none would be a cone point. Thus $\Delta$ is the join of the three simplex boundaries of dimensions $a_j=r_j-1$, with sum $2k$ and each $a_j\le k-1$, which forces every $a_j\ge2$.

Conversely the join in (1) has the required missing-face bound and $h$-polynomial $\prod_j (1+t+\cdots+t^{a_j})$. Its coefficient difference $g_k$ is $k+1-\sum_j(k-a_j)=1$, since any two $a_j+1$ sum to more than $k$. This proves both directions.