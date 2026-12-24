# A linear feasibility test for missing faces from polynomial stresses

Research draft. Proposed proof, pending external review.

**Theorem.** For $2\le k\le \lfloor d/2\rfloor$, let $P$ be an arbitrary convex simplicial $d$-polytope with labeled vertices $(p_v)$. Its $(k-1)$-skeleton and space of affine $k$-stresses, given as **full homogeneous polynomials**, determine the entire boundary complex. No assumptions on the sizes of missing faces or on genericity are needed.

This addresses the polynomial-stress formulation of [Novik–Zheng, Conjecture 1.1 and §3](https://arxiv.org/pdf/2208.06693#page=3). There is a genuine input distinction: the earlier [Novik–Zheng, Conjectures 1.1 and 4.2](https://arxiv.org/pdf/2106.09284) ask about the squarefree parts and even their sign patterns. A stress is determined by its squarefree part **at a given realization**, but this does not supply an extension procedure independent of the unknown coordinates. We do not assert the squarefree-only or sign-only statement here. For $k=2$ the stronger sign-vector theorem is already due to Novik–Zheng, who also treat neighborly cases; see also [their later Theorem 6.8](https://arxiv.org/pdf/2208.06693#page=21) under a missing-face bound.

## 1. The test

Let $L\subset\mathbb R^n$ consist of vectors $x$ such that the directional derivative in direction $x$ kills every given affine $k$-stress. With the stress space given as full polynomials this is known by linear algebra. For any set $F$ with
$$
 k+1\le |F|\le d-k+1
$$
all of whose proper subsets are faces, we claim $F$ is a face if and only if
$$
 \text{there exists }x\in L\text{ with }x_v=0\ (v\in F),\quad x_v>0\ (v\notin F).
 \tag{1}
$$
Necessity is immediate by taking an exposing affine function. The test is a linear feasibility problem, since after scaling one can replace the strict inequalities by $x_v\ge1$. Starting with the given skeleton, test in increasing cardinalities; sets with a nonface proper subset are automatically nonfaces. This recovers at least the $\lfloor d/2\rfloor$-skeleton, which determines the complex by the Perles–Dancis reconstruction theorem (see [Novik–Zheng, p. 1](https://arxiv.org/pdf/2106.09284#page=1)).

## 2. A dual class supported on a missing simplex

Suppose $F$ is missing; let $j=|F|$. Its vertices are affinely independent: an affine dependence would give intersecting convex hulls of two disjoint proper subsets, contradicting that these are disjoint faces. Put $o=\sum_{v\in F}\alpha_v p_v$, where $\alpha_v>0$ and $\sum\alpha_v=1$. Then $o$ is interior to $P$, since otherwise a proper face would contain every vertex in $F$, impossible for a simplicial polytope.

Use the angular face algebra
$$
 A=\mathbb R[\partial P]\Big/\Big(\sum_v(p_v-o)_i X_v:1\le i\le d\Big),
 \qquad \ell=\sum_v X_v,\qquad m=k-1,\quad r=d-2m .
$$
Here $r\ge2$. This is the Artinian Gorenstein algebra of the simplicial normal fan of the polar of $P-o$, of socle degree $d$, with $\ell$ strictly convex. We use hard Lefschetz and the Hodge–Riemann relations for it and the analogous quotient fans of its rays (McMullen–Timorin; see [Karu, Theorems 0.1–0.2](https://arxiv.org/pdf/math/0112087#page=2), grading divided by two). Normalize $\deg$ positively on facets. In particular
$$
 H(a,b)=\deg(\ell^r a b)
$$
is nondegenerate on $A_m$. By the differential pairing for affine stresses, $x\in L$ means precisely $x A_m\subseteq \ell A_m$, where we also write $x=\sum x_v X_v$; indeed the affine $k$-stress space is dual to $(A/(\ell))_k$ (see [Murai–Novik–Zheng, §2](https://arxiv.org/pdf/2306.09816)).

Quotienting by all variables outside $F$ gives
$$
 A/(X_v:v\notin F)\simeq \mathbb R[t]/(t^j),\qquad X_v\mapsto \alpha_v t\ (v\in F),\quad \ell\mapsto t .
$$
Indeed the induced complex is the simplex boundary and the angular parameters on these vertices have rank $j-1$ with sole dependence proportional to $\alpha$. Write $\rho$ for the coefficient of $t^m$ on $A_m$, and take $y\in A_m$ with $H(y,a)=\rho(a)$ for all $a$. This class is nonzero.

Suppose (1) holds. Define $T:A_m\to A_m$ by $\ell T a=x a$, uniquely by hard Lefschetz. It is self-adjoint for $H$ since $H(Ta,b)=\deg(\ell^{r-1} x a b)$. As $x$ restricts to zero and $m+1<j$, we have $\rho(Ta)=0$ for every $a$. By self-adjointness $Ty=0$, hence
$$
 xy=0.                                                       \tag{2}
$$

## 3. Signs on the exterior vertex links

For any $v\notin F$ and $b\in A_{m-1}$, $\deg(\ell^r y X_v b)=\rho(X_v b)=0$. Restrict to the star of the ray $v$ and quotient by that ray. Write $y_v,\ell_v$ for the restrictions to the fan algebra of the link, of socle degree $d-1$. This restriction is surjective: eliminate $X_v$ by a parameter nonzero there and take the remaining parameters from linear functions vanishing on the ray. Multiplication by $X_v$ factors through restriction since it kills monomials outside the star. On top degree of the link it gives, after applying $\deg$, a **positive** multiple of the link degree, as one sees on any facet monomial of the link.

By perfect pairing on the link, $\ell_v^r y_v=0$. Thus $y_v$ is primitive, since $(d-1)-2m+1=r$. Hodge–Riemann now gives
$$
 (-1)^m\deg(\ell^{r-1} X_v y^2)\ge0,
$$
with equality only when $y_v=0$. By (2), the sum of the left sides with the strictly positive exterior weights $x_v$ is zero. Consequently $y_v=0$ and hence $X_v y=0$ for every $v\notin F$.

But the quotient supported on $F$ vanishes in degree $d-m$, since $d-m=d-k+1\ge j$. Thus $y$ annihilates $A_{d-m}$, contradicting perfect pairing and $y\ne0$. This proves the test.