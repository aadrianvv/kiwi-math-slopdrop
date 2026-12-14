# Linear step and quadratic socle ranges for a squarefree equation

Corrected research companion to [eventual unimodality](PROOF.md), pending independent review. The earlier version had a linear-polar indexing error and did not establish a linear whole-vector threshold. This version strengthens the step and eventual growth ranges under a different hypothesis on one equation; it is not a separate solution of the unrestricted codimension-four problem.

In the same notation, suppose $I$ contains a nonzero **squarefree** homogeneous equation $F$ of degree $m$. Here $m$ need not be the initial degree. We claim
$$
 1\le i\le\lfloor e/2\rfloor,\qquad (i\ge 6m\ \text{or}\ 2e\ge(m+4)i+4m)
 \ \Longrightarrow\ a_i\ge a_{i-1}.
 \tag{1}
$$
In particular the Hilbert function is unimodal whenever $e\ge3m^2+14m$. Geometric squarefreeness is meant; a reducible equation is allowed. The assumptions do not constrain other generators.

The method combines the component test of [PROOF](PROOF.md) with two kernel-degree estimates. We include these estimates here, since applying separate square-matrix estimates to the two restricted kernels would not yield the required bound.

## 1. A cross of rows and columns

Let $M$ be a matrix of linear forms in the coordinates of a vector $\ell$. Distinguish a set of columns and a set of rows. Denote the respective submatrices by $C$ and $R$, and their common block by $B$. All ranks are over the rational function field. For a generic kernel subspace let its degree mean the degree of its homogeneous Plücker vector divided by the common factor of its coordinates, with degree zero for a zero-dimensional kernel. If $t,t'$ are the degrees for $\ker C,\ker R^{\mathsf T}$, then
$$
 t+t'\le \operatorname{rank} C+\operatorname{rank}R-\operatorname{rank}B.
 \tag{2}
$$

Indeed write $c,r,b$ for the three ranks. By a pivot of size $b$ in $B$, there are $c-b$ outside rows and $r-b$ outside columns such that a minor of size $c+r-b$ using exactly those outside indices is nonzero. For clarity, after eliminating the pivot, the block among remaining distinguished indices is zero. Choose $c-b$ independent outside rows on the remaining distinguished columns and $r-b$ independent outside columns on the remaining distinguished rows; their two square pivots together give an invertible off-diagonal block matrix regardless of the remaining outside-outside entries. These operations express the stated minor by Schur complementation.

Fix these outside indices and vary the $c$ distinguished columns and $r$ distinguished rows in that minor. Regard the minors as a bihomogeneous alternating array, choosing the outside indices last. It vanishes on inserting any kernel vector of $C$ in a distinguished column slot, or one of $R^{\mathsf T}$ in a distinguished row slot. Each quotient therefore has dimension equal to its number of slots. The nonzero array is a scalar times the product of the two complementary Plücker vectors, with the usual signs. The scalar is polynomial since the two vectors are primitive over a unique factorization domain. Comparison of degrees proves (2).

## 2. Kernel degree from the powers of a linear form

Work over the algebraic closure. Let $V=S_1$ and let $\mathcal U_\ell\subset S_k^*$ be a rational family of subspaces, viewed as homogeneous forms in $Y\in V$ by evaluation on $Y^k$. Suppose they are killed by $\ell\cdot\partial_Y$, and write $t$ for their Plücker degree. For a general $\ell$ and $Y$,
$$
 t\ \ge\ \sum_{j=0}^{k-1}
 \operatorname{rank}\big(\mathcal U_\ell\longrightarrow S_j^*,\
 \phi\longmapsto [s\mapsto\phi(Y^{k-j}s)]\big).
 \tag{3}
$$

To prove this, at a general $(\ell,Y)$ choose independent evaluation functionals on $\mathcal U_\ell$, of the types $\phi\mapsto\phi(Y^{k-j}s)$ for fixed $s\in S_j$, successively completing a basis as $j$ increases from $0$ to $k$. These spaces of functionals are nested by multiplication by $Y$. Apply the chosen functionals as slots to the primitive Plücker polynomial, now allowing $(\ell,Y)$ to vary while the chosen $s$ stay fixed. This gives a nonzero polynomial of $\ell$-degree $t$ and $Y$-degree equal to the sum in (3), by counting a slot of index $j$ with weight $k-j$. It is killed by $\ell\cdot\partial_Y$.

A nonzero bihomogeneous polynomial of degrees $t,u$ killed by $E=\ell\cdot\partial_Y$ has $t\ge u$. Indeed with $G=Y\cdot\partial_\ell$, the commutator $[E,G]$ acts by $t-u$. Thus $EG^a$ on the polynomial gives $a(t-u-a+1)G^{a-1}$ applied to it. Take the first $a\ge1$ for which $G^a$ kills it, proving the assertion in characteristic zero. This gives (3), also trivially true for the zero family.

For an irreducible homogeneous polynomial $P$ of degree $r$ with integral general plane section, set
$$
 N(j)=\dim(S/(P))_j,\qquad L(j)=N(j)-N(j-1),\qquad N(-1)=0.
$$
Let $u_k$ be the dimension of the image of $I_k$ in $S/(P,\ell)$ for general $\ell$. For the family $\mathcal U_\ell=(S/(I,P,\ell))_k^*$ we have $\dim\mathcal U_\ell=L(k)-u_k$ and (3) gives
$$
 t+\dim\mathcal U_\ell\ \ge\
 N(k)-\mathcal E(k),\qquad
 \mathcal E(k)=\sum_{j=0}^k\min(L(j),u_k).
 \tag{4}
$$
Indeed multiplication by $Y^{k-j}$ in $S/(P,\ell)$ is injective for general $Y$, and passing to the degree-$k$ quotient loses at most $u_k$ dimensions.

## 3. Choosing a factor and the two kernels

Induct on $e$ with squarefree equations of all degrees. Assume a drop at $i$ in (1); $i=1$ is immediate, so take $i\ge2$. Put $D=e-i$ and $s=D-i$. If $I_i$ is contained in $(P)$ for some irreducible factor $P$ of $F$, then $S/(I,P)$ does not decrease at $i$ since it agrees with $S/(P)$ through that degree. Use the component reduction in §3 of [PROOF](PROOF.md). If $P\notin I$, the polar ideal $I:P$ contains the squarefree equation $F/P$ of degree $m-r>0$, $r=\deg P$. Induction applies at $i-r$ when $i>r$, since $i\ge6m$ implies $i-r\ge6(m-r)$ and the alternative inequality is preserved as in that reduction. The shifted increment is $1$ if $i=r$ and zero if $i<r$. Thus such containment is impossible.

The early-step argument in §3 of [PROOF](PROOF.md), using this noncontainment for the original ideal, proves the assertion whenever $2e\ge(m+4)i+4m$. Hence we may assume $i\ge6m$. The general linear polar still has the equation $F$, so its Hilbert function $c$ satisfies $c_{i-1}\le c_i$ by induction at the same index $i$ if $2i<e$, or by symmetry if $2i=e$. Hence the general plane quotient has $b_{D+1}>b_D$, since
$$
 0<a_{i-1}-a_i=c_{i-1}-c_i+b_{D+1}-b_D .
$$

Use the plane setup of §§1–2 of [PROOF](PROOF.md), now writing $\ell$ for the cutting plane. Let $U$ and $U^+$ be the images of $I_D,I_{D+1}$ on the plane modulo $f=F|_{\ell=0}$ in the common affine coordinates. We have
$$
 U+xU+yU\subseteq U^+,\qquad
 \dim U^+-\dim U\le a:=m-1.
$$
Apply the plane expansion lemma in §1 there. Use its quotient $E'$ and its matrix $H$, but with the image of $U^+$ as target in each slot. Injectivity is unchanged, and the dimension difference per slot is still at most $a$ because $U\subseteq U^+$. The cokernel calculation therefore gives a factor $P$ of $F$, of degree $r$, and a $K(x)$-basis $\lambda_\nu$ on its section with
$$
 \dim_K\sum_{\nu=1}^r \lambda_\nu U^+_h\le ra,
$$
where $h=P|_{\ell=0}$ in plane coordinates. In particular $u_{D+1}\le ra$. Also $u_i\le r\max(0,a-s)$: as in §2 there, multiply the image in degree $i$ by $1,\ldots,x^s$ to land in the image in degree $D$, and use the rank-$r$ expansion after multiplying by the $\lambda_\nu$. Here and below all generality conditions can be imposed for every factor before this selection.

If $s\ge a$, (4) of [PROOF](PROOF.md) would give $I_i\subseteq (P)$, already excluded. Hence $0\le s<a$.

Apply (2) to multiplication $M:A_{i-1}\to A_i$ by $\ell$. Distinguish columns spanning $(0:P)_{i-1}$ in $A$, and rows spanning $(A/PA)_i^*$ in the target dual, choosing adapted constant bases. The first space identifies with $(A/PA)_{D+1}^*$ by Gorenstein duality. The two kernels in (2) are precisely the families in (4) for $k=D+1,i$, respectively, by the transpose of multiplication. These identifications are fixed linear embeddings, so preserve Plücker degrees. Write $T_j$ for the image of $I_j$ in $S/(P)$.

The common block $B$ represents multiplication from $(0:P)_{i-1}$ to $(A/PA)_i$. Write $Q=F/P$. Because $F$ is squarefree, $Q$ is nonzero in the integral ring $S/(P)$. Every class $Qv$ of degree $i-1$ belongs to the distinguished column space. Hence
$$
 \operatorname{rank}B\ \ge\ N(i-1-m+r)-\dim T_i
$$
by injectivity of multiplication by $\ell Q$ in $S/(P)$ before quotienting by $T_i$. This is precisely where squarefreeness is used.

The distinguished column and row counts are $N(D+1)-\dim T_{D+1}$ and $N(i)-\dim T_i$. Thus combining (2) and (4), adding back both kernel dimensions, and cancelling terms yields the necessary inequality
$$
 N(i-1-m+r)\le \mathcal E(D+1)+\mathcal E(i).
 \tag{5}
$$

## 4. The contradiction

We have $a\ge1$, $D\ge6m$ and $i=D-s$ with $0\le s<a$. The bound $L(j)\le r(j+1)$ gives
$$
 \mathcal E(D+1)+\mathcal E(i)
 \le r\left[a(D+2)-\binom a2+(a-s)(i+1)-\binom{a-s}2\right].
$$
On the other hand, summing $r$ consecutive three-variable degree-count layers,
$$
 N(i-1-m+r)=\sum_{\nu=0}^{r-1}\binom{i-1-m+r-\nu+2}{2}
 \ \ge\ r\binom{i-m+2}{2}.
$$
Subtract the preceding upper bound from this lower bound and divide by $r$. The result is
$$
 \tfrac12\left[D^2-6Da+D+3a^2-9a+2(a+1)s\right]>0
$$
since $D\ge6(a+1)$ and $a\ge1$. This contradicts (5) and proves (1).

## 5. A domain consequence

In particular, take a characteristic-zero standard graded Gorenstein **domain** of codimension four, given in a minimal polynomial presentation, with least equation degree $m$ and $h$-polynomial degree $e\ge3m^2+14m$. Its $h$-vector is unimodal. This addresses just this range of [Stanley's domain conjecture as quoted by Migliore–Nagel–Zanello, Conjecture 1.1](https://arxiv.org/pdf/math/0703901#page=2).

Indeed a nonzero equation of least degree in the homogeneous prime ideal is irreducible over the base field, hence geometrically squarefree in characteristic zero. After passing to the algebraic closure, cut by as many general linear forms as the dimension of the graded ring, leaving four polynomial variables. The equation remains nonzero and squarefree: by Bertini, each reduced irreducible hypersurface component has reduced general linear section, distinct components remain distinct by dimension, and a general cutting space is not contained in the equation. No lower-degree relation can arise in the resulting polynomial presentation, since its ideal is the image of the original one. The cutting forms are a homogeneous system of parameters, hence a regular sequence by Cohen–Macaulayness. Thus the Artinian Gorenstein reduction has Hilbert series equal to the original $h$-polynomial and socle degree $e$. Apply (1).
