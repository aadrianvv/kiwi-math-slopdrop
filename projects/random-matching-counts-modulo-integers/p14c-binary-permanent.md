# The limiting law of the permanent modulo eight

**Research draft, 12 December 2026.** Proposed proof, AI-assisted and unrefereed. This concerns the number of perfect matchings of the uniform **bipartite** graph with $n$ vertices on each side.

## 1. Statement

Let $A$ be uniform on $\{0,1\}^{n\times n}$, let $P$ be its integer permanent and let $d=n-\operatorname{rank}_{\mathbb F_2}A$. Write $c_j=\prod_{i=1}^j(1-2^{-i})$ with $c_0=1$, and $c_\infty=\lim_j c_j$.

**Theorem.** The law of $P\bmod 8$ converges to the mixture with weights $\pi_d=2^{-d^2}c_\infty/c_d^2$ of the following laws. These are also the limiting laws conditional on each fixed $d$.

| Binary corank $d$ | Limit modulo 8 |
|---|---|
| 0 | Uniform on $1,3,5,7$ |
| 1 or 2 | Uniform on $0,2,4,6$ |
| 3 | Uniform on $0,4$ |
| 4 | Mass $(1-2^{-18})/2$ at $4$, remaining mass at $0$ |
| At least 5 | Always $0$ |

In particular modulo four the limiting masses at $1$ and $3$ are each $\pi_0/2$, the mass at $2$ is $(\pi_1+\pi_2)/2$, and the rest is at $0$. For $d=0,1,2$ the same conditional uniformity within the required parity class holds modulo **every fixed power of two**.

We also obtain a formula in every fixed corank for the first potentially nonzero bit. Its distribution is given by a finite random tensor in Sections 3 and 6.

The exact corank probabilities are $2^{-d^2}c_n^2/(c_d^2c_{n-d})$. Indeed for rank $m=n-d$, factor a matrix as a full-column-rank $n\times m$ matrix times a full-row-rank $m\times n$ matrix. Each has $\prod_{i=0}^{m-1}(2^n-2^i)$ choices, and each product occurs $\prod_{i=0}^{m-1}(2^m-2^i)$ times by change of basis. The probabilities are bounded by $c_\infty^{-3}2^{-d^2}$, so conditional limits give the stated mixture.

## 2. A random basis and the divisibility bound

Unless specified, vectors and matrices below are over $\mathbb F_2$. We use $\odot$ for coordinatewise product and $\langle\ ,\ \rangle$ for the ordinary dot product. For fixed $d>0$, set $m=n-d$. Conditional on corank $d$, for statistics invariant under row permutation we may impose the further condition that the first $m$ rows are independent, with an $o(1)$ error in probabilities.

Here is the justification. The left kernel is a uniform $d$-space by invariance under invertible row operations. The first $m$ rows are independent exactly when projection of this kernel onto the last $d$ coordinates is invertible. Let $F$ denote the fraction of $d$-subsets having this property. A matrix of $d$ independent uniform binary rows conditioned on full rank generates the kernel. Before conditioning, each $d$-subset has success probability $c_d$, and disjoint subsets give independent indicators. The proportion of pairs meeting is $O_d(1/n)$, so $F\to c_d$ in mean square, also after the conditioning of probability $1-o(1)$. For any invariant event $E$ the extra conditioning therefore changes its probability to $\mathbb E[\mathbf1_E F]/\mathbb EF=\Pr(E)+o(1)$.

Under the extra condition the first $m$ rows $L_1,\ldots,L_m$ form a uniform ordered basis of a uniform subspace $W$ of codimension $d$. The final $d$ rows are independent uniform elements of $W$. Write them as

$$
L(X_a)=\sum_{i=1}^m X_{ai}L_i,\qquad 1\le a\le d,
$$

where the coefficient vectors $X_a$ are independent uniform binary $m$-vectors. Choose a uniform basis $v_1,\ldots,v_d$ of $W^\perp$.

Work first in $\mathbb Z[x_1,\ldots,x_n]/(x_j^2:j\le n)$, using binary vectors also for linear forms with their $0,1$ lifts. The product of all rows equals $P x_1\cdots x_n$. Write each extra lifted row as the integer linear combination $\sum_i X_{ai}L_i$ plus $2Q_a$. Reduction modulo two gives

$$
Q_a=\sum_{i<j}X_{ai}X_{aj}(L_i\odot L_j)\pmod2. \tag{1}
$$

This follows coordinatewise since $(b-(b\bmod 2))/2\equiv\binom b2\pmod2$ for a sum $b$ of bits.

For a binary row $L$, write $e_j(L)$ for the sum of all degree $j$ squarefree monomials on its support. Then $L^j=j!e_j(L)$. If a term of the expansion uses $h$ correction terms $2Q_a$ and assigns $k_i$ further copies to row $L_i$, it is divisible by

$$
2^{h+\sum_i \nu_2((k_i+1)!)}.
$$

Since $\nu_2((k+1)!)\ge\lceil k/2\rceil$, we have $2^{\lceil d/2\rceil}\mid P$. This deterministic argument works for any matrix of binary corank $d$ by reordering the rows first. In particular $d\ge5$ is settled.

## 3. Even corank and the first bit

After division by the displayed powers, we can compute leading terms in the binary square-zero algebra, which is the exterior algebra in characteristic two. Top coefficients of products of linear forms are determinants there. Identify $\mathbb F_2^n/W$ with $K=\mathbb F_2^d$ via

$$
q(u)=(\langle u,v_j\rangle)_{j=1}^d.
$$

Multiplying by the product of the basis rows and extracting the top coefficient is precisely projection to the top exterior coordinate of $K$. This follows by completing the rows to a basis, since the only nonzero binary determinant is one. Put

$$
t(L)=\big(\langle L,v_b\odot v_c\rangle\big)_{b<c}\in\bigwedge^2 K,
\qquad t_i=t(L_i).
$$

For $L\in W$, this is exactly the image of $e_2(L)$ under $q$. Indeed its $bc$ coordinate is $q(L)_b q(L)_c+\langle L,v_b\odot v_c\rangle$. In particular this projection is linear on $W$.

Suppose $d=2s>0$. To contribute modulo two after division by $2^s$ one needs $h=0$ and all nonzero $k_i=2$. An odd $k_i$ would give an excess over $k_i/2$, and any even $k_i\ge4$ costs at least one further factor of two from the multiple of four. Each selected pair assigned to $i$ replaces $L_i^3/2$ modulo two by $e_3(L_i)=L_i e_2(L_i)$. Thus define

$$
T_{ab}=\sum_i X_{ai}X_{bi}t_i \quad(a<b).
$$

Then

$$
\frac{P}{2^s}\equiv
  \sum_{\mathcal P}\ \prod_{\{a,b\}\in\mathcal P} T_{ab}
  \quad\text{in }\bigwedge^d K\simeq\mathbb F_2, \tag{2}
$$

where $\mathcal P$ ranges over pair partitions of $[d]$ and products are exterior products. Repeated assignments of two pairs to the same $i$ vanish in the product because $t_i^2=0$. Intrinsically, if $u_a$ is the left kernel vector with first $m$ coordinates $X_a$ and last $d$ coordinates the $a$th unit vector, then

$$
(T_{ab})_{jk}=(u_a\odot u_b)^T A (v_j\odot v_k)
\quad\text{for the coordinate }j<k.
$$

**Distribution of $T$.** With probability tending to one the columns of the binary matrix with rows $v_j$ contain every vector of $K$ with proportion $2^{-d}+o(1)$. This is the law of large numbers for independent uniform columns before conditioning on full rank, an event of probability tending to one. In particular the $v_j$ and $v_j\odot v_k$ for $j<k$ are jointly independent as vectors, by evaluating their linear relations at columns of weights one and two. Thus $t:W\to\bigwedge^2 K$ is surjective. For any surjective linear map from $W$ to a fixed-dimensional binary space, its values on a uniform ordered basis are a uniform full-row-rank matrix of labels, by the transitive change-of-basis action. This distribution is within $o(1)$ in total variation of independent uniform labels. The same applies to the labels $t_i$.

Independently, with probability tending to one the $\binom d2$ vectors $X_a\odot X_b$ are independent by the same column-pattern argument. Hence, replacing the labels by independent uniform ones at cost $o(1)$, the entries $(T_{ab})_{jk}$ converge jointly to independent fair bits. Formula (2) now gives the promised finite law for each even $d$.

For $d=4$ the scalar in (2) is a sum of 18 products of disjoint pairs of fair bits in the limit. Indeed, there are three pair partitions on the row side, and for each, six choices of a column pair for its first pair, with the complementary column pair for the second. Each of the 36 entries occurs once. The parity bias is $(1-2/4)^{18}=2^{-18}$, proving the fourth-corank entry.

## 4. Mixing for coranks zero, one and two

For $d=0,1$ first take $n-1$ independent rows in the linear algebra sense, as justified in Section 2 for $d=1$. For $d=0$ their independence is necessary. In either case these rows are uniform among the independent systems. The integer cofactor vector $w$ for the final row reduces modulo two to the nonzero normal vector $v$ of their span, by determinant expansion. This vector is uniform nonzero, so its support has size at least $n/3$ with probability tending to one. The final row is uniform subject to one parity constraint, $v\cdot Y=1$ for $d=0$ and $0$ for $d=1$.

For any character of order $2^j$ with $j\ge2$ fixed, conditioning uniform independent bits on one such parity constraint gives two Fourier terms, with and without the parity sign. Both decay exponentially on the above event. Indeed on every odd coefficient $w_i$ the modulus of the bit average is at most $\cos(\pi/2^j)<1$, even with a sign $(-1)^{Y_i}$ inserted. The order-two character is fixed by parity. This proves the claimed limits by Fourier inversion.

For $d=2$, write the two extra rows as $L(X),L(Y)$. Fix the basis and $X$. Every integer cofactor $w_i$ for the final row is even since the first $n-1$ rows have binary rank at most $n-2$. Let $z=w/2\bmod2$. Formula (2), valid for every $Y$, gives

$$
\langle L_i,z\rangle=X_i t_i,
$$

identifying $\bigwedge^2 K$ with $\mathbb F_2$. With probability tending to one at least $m/3$ labels $t_i$ equal one. On that event the right side as a vector over $i$ has every atom bounded by $2^{-m/3}$ over the choice of $X$. Therefore with probability tending to one every vector in $z+W^\perp$ has weight at least $\delta n$ for some absolute $\delta>0$. Indeed all these vectors have the same dot products against the $L_i$, and the number of vectors of weight below $\delta n$ is $o(2^{m/3})$ for small $\delta$, by the binomial bound.

The final row is uniform in $W$. For $P/2$ the order-two character averages to zero on the good event since $z\notin W^\perp$. For higher orders use the same bit average as above, expanding the subspace condition with the four parity signs indexed by $W^\perp$. Each term decays exponentially since $z$ has at least $\delta n$ nonzero coordinates. This proves uniformity of $P/2$ modulo every fixed power of two.

## 5. Corank three

Here we must compute $P/4\bmod2$. Write $X,Y,Z$ for the three independent coefficient vectors, and use the identification $\bigwedge^2 K\simeq K^*$ given by multiplication into $\bigwedge^3 K\simeq\mathbb F_2$. For a coefficient vector $Z$ put

$$
U_{XY}=L(X\odot Y),\qquad T_{XY}=t(U_{XY}),\qquad
Q(Z)=\sum_{i<j}Z_iZ_j(L_i\odot L_j).
$$

Choose dual vectors $\lambda_j$ with $\langle L_i,\lambda_j\rangle=\delta_{ij}$. Define

$$
M_{ij}=\langle t_j,q(\lambda_j\odot L_i)\rangle.
$$

We claim that the bit in question equals

$$
\sum_{\rm cyc}
\left[
\left\langle T_{XY},q\left(Q(Z)+\sum_j Z_j(\lambda_j\odot L_j)\right)\right\rangle
+(X\odot Y)^T M Z
\right], \tag{3}
$$

with the three cyclic orders of $(X,Y,Z)$.

To verify this, a term with one correction must assign the other two extra rows to the same basis row. By (1) these give the terms involving $Q(Z)$. With no correction only assignments of type $2+1$ can contribute, since $4!$ is divisible by eight. For the pair at $i$ and singleton at $j\ne i$, dividing by four leaves

$$
e_2(L_i)e_2(L_j)\prod_{a\ne j}L_a
$$

modulo two. Pass to the four-dimensional quotient by all basis rows except $L_j$, with coordinates $(q,\lambda_j)$, the last coordinate being dot product against $\lambda_j$. The two-form from row $L_i$ has pure $K$ component $t_i$ and mixed component $q(\lambda_j\odot L_i)$, by the same computation as in Section 3. The same holds for row $L_j$. Thus the top coefficient is

$$
\langle t_i,q(\lambda_j\odot L_j)\rangle+
\langle t_j,q(\lambda_j\odot L_i)\rangle.
$$

This vanishes when $i=j$, so summing over all $i,j$ with weights $X_iY_iZ_j$ and cycling gives (3).

### 5.1. Some pair has nonzero label

Split the bias of (3) according to the finitely many possible triples $(T_{XY},T_{YZ},T_{ZX})$. Fix a triple and substitute those constants in (3), retaining its indicator. If, say, $T_{XY}=\tau\ne0$, condition on $X,Y$. The remaining two label constraints are linear in $Z$, so expand their indicators in linear characters. The only quadratic term in $Z$ is $\langle\tau,q(Q(Z))\rangle$. Its polar matrix is

$$
C\operatorname{diag}(a) C^T,\qquad
a=\sum_{b=1}^3\tau_b v_b,
$$

where $C$ has rows $L_i$. The diagonal vanishes since $a\in W^\perp$. With high probability every such nonzero $a$ has weight at least $n/3$ by the column-pattern argument. The rank is at least $|\operatorname{supp}a|-6$, losing at most three dimensions at each multiplication. A binary quadratic with polar rank $r_0$ has bias at most $2^{-r_0/2}$ under any linear perturbation. Squaring the bias and averaging over shifts leaves only the radical of the polar form. This proves vanishing contribution for all nonzero triples.

### 5.2. All three labels vanish

On this event (3) reduces to the cyclic cubic
$\sum_{\rm cyc}(X\odot Y)^T M Z$. Expand the indicator of the three zero labels in characters. Each added term is a sum of bilinear forms on the pairs with diagonal matrices, since $T_{XY}=\sum_i X_iY_i t_i$. After fixing $Z$, the matrix of the bilinear part in $X,Y$ is

$$
\operatorname{diag}(M Z)+\operatorname{diag}(Z)M+M^T\operatorname{diag}(Z)+D, \tag{4}
$$

with $D$ diagonal. It suffices to find disjoint sets $I,J$ of indices with $Z_i=1$ on $I$, $Z_j=0$ on $J$, and $M_{I,J}$ of rank tending to infinity with high probability. Indeed (4) restricted to those rows and columns equals $M_{I,J}$, and the bias of a bilinear form of rank $r_0$ with arbitrary affine terms is at most $2^{-r_0}$ by averaging one vector first.

Fix a nonzero label $\tau\in K^*$ and let $a=\sum_b\tau_b v_b$. As before, with high probability $t:W\to K^*$ is surjective and both the support of $a$ and its complement have size at least $n/3$. Work with such a $W$ and chosen normal basis. From the indices $i\le\lfloor m/2\rfloor$ satisfying $Z_i=1$ take a set $I$ of size $\lfloor m/200\rfloor$, using $Z$ alone. From the second half take $J$ of size $\lfloor m/50\rfloor$ with $Z_j=0$ and $t_j=\tau$. Use the first available indices in both choices. With probability tending to one these choices are possible by the label distribution from Section 3 and independence of $Z$.

Write $B=\operatorname{span}\{L_i:i\in I\}$ and $D_a u=a\odot u$. With high probability both $D_a$ and $1-D_a$ are injective on $B$. Before inspecting the labels, $I$ depends only on $Z$, so each nontrivial combination of these basis rows is uniform on $W\setminus\{0\}$. Its chance of vanishing on either block of at least $n/3$ coordinates is at most $O(2^{3-n/3})$, sufficient for a union bound. In particular for $0\ne u\in B$ we have $D_a u\notin B$, since otherwise a nonzero vector in $B$ vanishes on the complementary block.

Now condition on $Z$, all labels and the actual rows indexed by $I$. Let
$H=\operatorname{span}\{L_j:j\notin J\}$.
For every fixed $x\in W\setminus B$,

$$
\Pr(x\in H\mid Z,(t_i)_i,(L_i)_{i\in I})\le 2^{4-|J|}. \tag{5}
$$

Indeed the conditional basis law is invariant under automorphisms of $W$ fixing $B$ pointwise and preserving $t$. Choose a functional $\ell$ vanishing on $B$ with $\ell(x)=1$. For any $y\in\ker t\cap\ker\ell$, the involution $u\mapsto u+\ell(u)y$ has the required properties and sends $x$ to $x+y$. These at least $2^{m-4}$ points have equal membership probability, and $H$ has size $2^{m-|J|}$.

Apply (5) to $x=D_a u$ for all nonzero $u\in B$ with $D_a u\in W$. The failure probability is at most $2^{|I|+4-|J|}=o(1)$. The subspace of $u\in B$ with $D_a u\in W$ has dimension at least $|I|-3$. On this subspace the map
$u\mapsto(\langle D_a u,\lambda_j\rangle)_{j\in J}$ is injective, since zero would imply $D_a u\in H$. Its matrix on the full space $B$ in the given basis is $M_{I,J}$ up to transpose, by $t_j=\tau$ on $J$. Thus (4) has rank at least $|I|-3$ with probability tending to one. This proves vanishing bias on the zero-label event as well, completing the corank-three case and the theorem.

## 6. The first possible bit for all odd coranks

There is a general form of Section 5. For $d=2s+1\ge3$ use the same tensor $T$ as in Section 3, with $K=\mathbb F_2^d$. For any even subset $B$ of $[d]$ let $F_B$ be the sum over its pair partitions of the products of the corresponding $T_{ab}$ in the exterior algebra of $K$. Put $F_\varnothing=1$, and use $F_{-a b c}$ for $F_{[d]\setminus\{a,b,c\}}$, and similarly $F_{-c}$.

**Corollary.** For fixed binary corank $d=2s+1\ge3$,

$$
\lim_{n\to\infty}\Pr(P/2^{s+1}\text{ is odd}\mid d)
=\tfrac12\Pr\big( F_B\ne0\text{ for some }|B|=d-3\big),
$$

where on the right all entries of the finite tensor $T$ are independent fair bits. Together with (2) and the cases $d=0,1$ this gives a finite limiting law for the first potentially nonzero bit at every fixed corank.

**Proof.** In the basis model of Section 2 the leading bit equals the following element of $\bigwedge^d K$.

$$
\begin{aligned}
&\sum_c F_{-c}\left(q(Q(X_c))+\sum_j X_{cj}q(\lambda_j\odot L_j)\right)\\
&\quad+\sum_{a<b,\ c\notin\{a,b\}}
 F_{-a b c}\sum_{i,j} X_{ai}X_{bi}X_{cj}\,t_j\,q(\lambda_j\odot L_i).
\end{aligned} \tag{6}
$$

Here products of forms are exterior products. Indeed equality in the valuation count at $s+1$ allows one correction with $s$ pairs, or one singleton with $s$ pairs. A multiplicity of three costs three factors of two in $4!$, and any larger multiplicity also exceeds the available budget. The correction contribution follows as in (2). For a singleton assigned to $j$, pass to $(q,\lambda_j)$ as in Section 5. There are $s+1$ two-forms from the singleton and the pairs. Exactly one supplies the mixed component. Taking it from the singleton gives the rest of the first line. Taking it from the pair $a,b$ assigned to $i$ gives the second line. One may sum unrestricted assignments since a repeated row makes the product of two equal two-forms zero, including all its mixed contributions together.

Fix all the tensor entries and insert their values in the $F$ factors of (6), keeping the indicator of the prescribed entries. The indicators expand in characters of diagonal bilinear forms on the pairs of coefficient vectors. If some $F_{-c}\ne0$, its product with a vector defines a nonzero functional on $K$. Section 5.1 applies with $X_c$ as the quadratic variable. All other terms have degree at most one in $X_c$, and the polar rank is at least $n/3-2d$ with high probability. Hence the signed contribution of this tensor value tends to zero.

Suppose all $F_{-c}$ vanish but $F_{-a b c}=F\ne0$ for some three indices. Fix every coefficient vector except $X_a,X_b$. As before, terms pairing $a,b$ give diagonal matrices in these two variables. The off-diagonal terms in row $i$, column $j$ come from the pairs $a,e$ with singleton $b$ or $b,e$ with singleton $a$, for $e\notin\{a,b\}$. Restrict rows to indices $i$ where $(X_{ei})_{e\ne a,b}$ equals the unit vector at $c$, and columns to indices $j$ where $(X_{ej})_{e\ne a,b}=0$. Only the pair $a,c$ with singleton $b$ survives, giving the matrix

$$
\left(F\,t_j\, q(\lambda_j\odot L_i)\right)_{i,j}.
$$

Choose a label $\tau\in\bigwedge^2 K$ for which $F\tau\ne0$. Such a label is obtained by taking two of the three complementary indices to a nonzero coefficient of $F$. Further restrict columns to $t_j=\tau$. The entries are now $\langle D_v L_i,\lambda_j\rangle$ for a fixed nonzero combination $v$ of the normal basis vectors, corresponding to the functional $F\tau$.

The proof of Section 5.2 applies with the following constants. Put $D=\binom d2$ and $\beta=2^{-d-D-4}$. Take $\lfloor\beta m\rfloor$ rows in the first half and $\lfloor 3\beta m\rfloor$ columns in the second. The required patterns have probabilities $2^{-(d-2)}$ and $2^{-(d-2)-D}$ respectively in the independent label model, so these choices exist with probability tending to one. The rows are selected without inspecting labels. In (5) the bound becomes $2^{D+1-|J|}$ by the same transvections. The dimension loss in imposing $D_v u\in W$ is at most $d$. Thus the restricted matrix again has rank tending to infinity. The bias tends to zero for each indicator character. All these estimates are over the unrestricted basis and coefficient vectors after expanding the indicator, so no independence conditional on a prescribed tensor is needed.

Finally, if all $F_{-a b c}=0$, all $F_{-c}$ vanish too by expanding a pair partition at one index. Then (6) vanishes identically. Summing over the finitely many tensor values and applying Section 3 proves the corollary.

## Prior work and scope

[Hunter, Kwan and Sauermann, arXiv:2603.15856](https://arxiv.org/abs/2603.15856) and [Sun, Yang and Zeng, arXiv:2608.06391](https://arxiv.org/abs/2608.06391) study finite-field permanent laws. Over a field of characteristic two the permanent equals the determinant. The integer residues modulo four and eight retain additional information. The square-zero representation is also used in the latter paper and in the [Kiwi Wave 10.3 proof](../../results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md). The binary rank law is classical and was included for completeness.

Targeted arXiv and web searches for random permanents modulo four and eight, together with the Kiwi catalog and the comparison repository's listings, did not identify this law. The searches do not establish priority. No claim is made here for nonuniform bits, ordinary nonbipartite graphs, or a full law modulo sixteen or higher.

## Finite sanity check

The following Python 3.10+ block compares (2) and (6) to direct permanent enumeration at order 10. Binary vectors are masks, exterior elements are sets of monomial masks, and symmetric difference adds them. The 2,500 seeded comparisons passed. They test finite identities only. From the repository root, extract and run the block with

```sh
sed -n '/^```python$/,/^```$/p' projects/random-matching-counts-modulo-integers/p14c-binary-permanent.md | sed '1d;$d' | python3
```

```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import xor
from random import Random

rng = Random(260812)
def dot(a, b):
    return (a & b).bit_count() % 2

def inverse(rows):
    n = len(rows)
    A = [x | 1 << (i+n) for i, x in enumerate(rows)]
    for j in range(n):
        k = next((i for i in range(j, n) if A[i] >> j & 1), None)
        if k is None:
            return None
        A[j], A[k] = A[k], A[j]
        for i in range(n):
            if i != j and A[i] >> j & 1:
                A[i] ^= A[j]
    return [sum((x >> (n+j) & 1) << i for i, x in enumerate(A))
            for j in range(n)]

def permanent(A):
    @lru_cache(None)
    def f(S):
        k = S.bit_count()
        if k == len(A):
            return 1
        return sum(f(S | 1 << j) for j in range(len(A))
                   if (A[k] & ~S) >> j & 1)
    return f(0)

def wedge(A, B):
    return reduce(xor, ({a | b} for a in A for b in B if not a & b), set())

def check(d, n=10):
    m = n - d
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        dual = inverse(rows)
        if dual:
            break
    L, V = rows[:m], dual[m:]
    X = [rng.getrandbits(m) for _ in range(d)]
    def act(c):
        return reduce(xor, (x for j, x in enumerate(L) if c >> j & 1), 0)
    def q(u):
        return {1 << i for i in range(d) if dot(u, V[i])}
    def t(u):
        return {(1 << i) | (1 << j) for i, j in combinations(range(d), 2)
                if dot(u, V[i] & V[j])}
    @lru_cache(None)
    def F(B):
        if not B:
            return {0}
        a = min(B)
        return reduce(xor, (wedge(t(act(X[a] & X[b])), F(B - {a, b}))
                            for b in B - {a}), set())
    D = frozenset(range(d))
    answer = F(D) if d % 2 == 0 else set()
    if d % 2:
        for c in D:
            J = [j for j in range(m) if X[c] >> j & 1]
            Q = reduce(xor, (L[i] & L[j] for i, j in combinations(J, 2)), 0)
            for j in J:
                Q ^= dual[j] & L[j]
            answer ^= wedge(F(D - {c}), q(Q))
            for a, b in combinations(D - {c}, 2):
                U = act(X[a] & X[b])
                for j in J:
                    answer ^= wedge(F(D - {a, b, c}),
                                    wedge(t(L[j]), q(dual[j] & U)))
    bit = int((1 << d) - 1 in answer)
    p = permanent(L + list(map(act, X)))
    scale = 1 << ((d+1)//2)
    assert p % (2 * scale) == scale * bit

for d in range(2, 7):
    for _ in range(500):
        check(d)
print("2500 comparisons passed")
```
