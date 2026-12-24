# Unimodality of graded Artinian Gorenstein Hilbert functions in four variables

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r402.md). This is not peer review or formal verification.

Research draft, pending independent review. The argument is standalone. It concerns **unimodality**, not the stronger Stanley–Iarrobino property.

**Theorem.** Over any field of characteristic zero, every standard graded Artinian Gorenstein quotient of a polynomial ring in four variables has unimodal Hilbert function.

This is the codimension-four question discussed in [Migliore, Nagel and Zanello, p. 2, and Remark 3.4](https://arxiv.org/pdf/math/0703901#page=2), with earlier references there including Stanley (1996, p. 66) and Valla (1998, Problem 2.19). Their Theorems 3.3 and 4.1 give unimodality under a numerical small-value hypothesis and SI for fourth entry at most $33$; [Seo and Srinivasan, Theorem 1.1](https://arxiv.org/pdf/1011.2732#page=2) establish unimodality if the initial degree is at most four. The hyperplane and polar reduction below is classical. We use a moving family of **binary inverse forms** arising from the second cut. Its span is square-zero; the main argument estimates this span by mixed jets on the Grassmannian.

## 1. A minimal dip and the square-zero span

We may work over $\mathbb C$: choose a finitely generated subfield of definition, embed it in $\mathbb C$ and extend scalars. The graded dimensions and the ranks expressing the Gorenstein pairings are unchanged. Write $S=\operatorname{Sym}(V^*)$ where $\dim V=4$. For $A=S/I$ of socle degree $e$ write $a_j=\dim A_j$. This includes presentations with linear relations. Suppose the theorem false and take a counterexample of smallest $e$. By symmetry choose
$$
 1\le i\le\lfloor e/2\rfloor,\qquad a_{i-1}>a_i,\qquad k=e-i+1 .
$$
In particular $k\ge i+1$. Take a general linear form $L$. With $b,c$ the Hilbert functions of $A/LA$ and $S/(I:L)$ respectively, $a_j=c_{j-1}+b_j$. The polar is Gorenstein of socle degree $e-1$ by precomposing the socle functional with multiplication by $L$; a general $L$ is nonzero in $A$. Thus
$$
 0<a_{i-1}-a_i=a_k-a_{k-1}=c_{i-1}-c_i+b_k-b_{k-1}.
$$
Here $c_{i-1}\le c_i$, by minimality at the **same** index $i$ if $2i<e$, and by symmetry if $2i=e$. Hence $b_k>b_{k-1}$. For a second general linear form $M$, this gives $(S/(I,L,M))_k\ne0$.

Put $\lambda=\ker L\cap\ker M$, a general two-dimensional subspace of $V$. Select, rationally in $\lambda$, a nonzero
$$
 G_\lambda\in (S/(I,L,M))_k^*
     = A_k^*\cap\operatorname{Sym}^k\lambda\ \subset S_k^*.
$$
Such a selection exists by solving a linear system on a constant-rank open chart of $\operatorname{Gr}(2,V)$. Let $E$ be the span of the selected vectors over the general planes $\lambda$ (shrinking the nonempty open set does not change it). Identify $A_k^*$ with $A_{i-1}$ by a fixed perfect socle pairing.

**This span satisfies $E^2=0$ in $A$.** Indeed $G_\lambda$ is killed, under that identification, by $L,M$, by testing against degree $k-1$. For two general planes, the two pairs of linear forms together span $S_1$. The product of the selected vectors is therefore killed by all linear forms. Its degree $2i-2$ is strictly below the socle, so it vanishes. This holds identically by rational dependence on the two planes, proving the assertion about the span.

Let $J\supset I$ be the homogeneous preimage of the annihilator of $E$ in $A$, and let $h_l=\dim(S/J)_l$. Then $h_k=\dim E$: indeed in degree $k$ the annihilator is exactly the common kernel of the functionals $E$. Since $E^2=0$,
$$
 \dim E+h_{i-1}\le a_{i-1}\le\dim S_{i-1}.
 \tag{1}
$$
The normalized Hilbert function $h_l/\dim S_l$ is nonincreasing. For example pass to a monomial initial ideal, choose a uniform degree-$(l+1)$ monomial and delete a uniformly random letter from its multiset. The result is uniform in degree $l$ by summing the four multiplicity weights, and a divisor of a standard monomial is standard. Since $k>i-1$, (1) implies
$$
 \dim E<\tfrac12\binom{k+3}3.
 \tag{2}
$$

## 2. Binary data and transverse jets

For a general $\lambda$ let $b$ now denote the least positive degree of a nonzero element in the binary apolar ideal of $G_\lambda$ in $\operatorname{Sym}(\lambda^*)$. This ideal in degree $n\le k$ consists of the forms $F$ for which $G_\lambda(FH)=0$ for all $H$ of degree $k-n$. We keep $b$ constant by shrinking the open set. The dimensions of the binary apolar quotient are
$$
 h^{\rm bin}_n=\min(n+1,b,k-n+1),\qquad b\le(k+2)/2 .
 \tag{3}
$$
Indeed they are symmetric by the product pairing. They begin with the full values through $b-1$ and are nonincreasing thereafter, since the dimension of a nonzero system of binary forms increases by at least one upon multiplication by all linear forms (dehomogenize and use the highest degree). Symmetry now gives (3).

Fix a general $\lambda=U$, choose a complement $W$ in $V$, and parametrize nearby planes by graphs of $A:U\to W$. In this and the next two sections $A$ in a local coordinate expression denotes the $2\times2$ parameter matrix. Consider the linear map from $S_k$ to germs at $A=0$ given by
$$
 F\longmapsto G_{\operatorname{graph} A}(F).
$$
Its rank is $\dim E$. Write $B_n$ for the space of homogeneous degree-$n$ Taylor terms obtained from germs with all lower terms zero. Then $\dim E\ge\sum_{n=0}^k\dim B_n$ by filtration.

Testing on $F(u,w)=H(u)Q(w)$, $\deg Q=n,\ \deg H=k-n$, gives germs vanishing to order at least $n$, with degree-$n$ term
$$
 G_U\big(H(u)Q(Au)\big).
 \tag{4}
$$
On substituting $A=w\otimes\xi$ of rank at most one this becomes $Q(w)G_U(H\xi^n)$. As $H$ varies the latter factor has span dimension $h^{\rm bin}_n$ by polarization and the pairing in (3). Thus (4) gives at least $(n+1)h^{\rm bin}_n$ dimensions, all killed by
$$
 \mathcal D=\partial_{A_{11}}\partial_{A_{22}}
            -\partial_{A_{12}}\partial_{A_{21}},
$$
since $\mathcal D$ kills each $Q(Au)$ for fixed $u$. Their sum over $n$ is
$$
 S_0=\sum_{n=0}^k(n+1)\min(n+1,b,k-n+1)
     =\frac{k+2}{2}b(k-b+2),
 \tag{5}
$$
by symmetry and summation. If $b\ge(k+2)/4$ this already exceeds the upper bound (2): $b(k+2-b)\ge3(k+2)^2/16>(k+1)(k+3)/6$. Hence assume
$$
 b<(k+2)/4 .
 \tag{6}
$$

## 3. Support points and a fixed surface part

In this range the degree-$b$ apolar equation is unique up to scalar by (3), and rational in $\lambda$. On the projective line $\mathbf P(\lambda)$ its roots have multiplicities $m_\nu$ summing to $b$. Work locally near a general $U$ on the Grassmannian, with the distinct roots separately labelled and analytic. This is possible by first taking the squarefree part over the rational function field, then avoiding its discriminant; the multiplicities are locally constant. Choose coordinates with all roots finite and write $u(t)=(1,t)$, so their representatives on the graph plane are
$$
 (u(t_\nu(A)),A u(t_\nu(A))).
$$
For every $F\in S_k$ we have
$$
 G_{\operatorname{graph} A}(F)=
 \sum_\nu\sum_{h=0}^{m_\nu-1} c_{\nu h}(A)
 \left.\partial_t^h F\big(u(t),Au(t)\big)\right|_{t=t_\nu(A)} .
 \tag{7}
$$
Indeed these evaluations form a basis of the dual of the binary degree-$k$ quotient by the single equation of degree $b$, by univariate interpolation with multiplicities. The coefficients are analytic by elimination, and each $c_{\nu,m_\nu-1}$ is nonzero at a general flag: otherwise deleting one copy of that root gives an apolar equation of smaller degree.

We classify the roots by their algebraic families. The reduced root incidence over the open Grassmannian is finite étale after shrinking, and each component has dimension four. Its image in $\mathbf P(V)$ has closure of dimension at least two, since lines through one point have dimension two. If the closure is a surface, the component is dense in the full incidence of that irreducible surface with lines through its points: the latter is irreducible of dimension four, by the projective-plane fibres over the surface. Thus a general line meets that surface in exactly the roots belonging to this component, with one common multiplicity in the binary equation. A general line meets each such surface transversely and avoids intersections of distinct surfaces. Put $P$ equal to the product of their homogeneous defining equations taken to these multiplicities, with empty product $1$.

All other components dominate $\mathbf P(V)$. At a general root of any such component the point map has differential of rank three, by characteristic zero and generic smoothness, using the étale local coordinates above. In particular, writing
$$
 u_\nu=u(t_\nu(0)),\qquad \ell_\nu(A)=d t_\nu(0)[A],
$$
the linear form $\ell_\nu$ is independent of the two coordinates of $A u_\nu$: the three affine coordinates of the point have precisely those differentials. Each dominant point is off $P=0$ at a general flag.

Let $s$ be the number of distinct dominant roots in a general fibre and $a$ their total multiplicity. In particular $\deg P=b-a$. We first rule out $s>0$.

## 4. Mixed jets in the presence of a dominant point

Relabel the dominant roots $1,\ldots,s$. Fix $r\ge1$ and $n\le k$ with $n\ge2r+s-1$, and put
$$
 d=k-b+s-n-(s-1)r.
$$
When $d<0$ take no contribution. Otherwise test (7) on
$$
 F(u,w)=P(u,w)\,Q(w)\,H(u)
 \prod_{\nu=1}^s (u_2-t_\nu(0)u_1)^{r+m_\nu-1},
 \qquad \deg Q=n-r,\quad\deg H=d .
 \tag{8}
$$
This is homogeneous of degree $k$ since the product has degree $sr+a-s$. All the surface terms vanish identically because of $P$. At a dominant root, every $t$-derivative of $Q(Au(t))$ is of order at least $n-r$ in $A$. The corresponding root factor in (8) has order at least $r$ after at most $m_\nu-1$ differentiations in $t$ and evaluation at $t_\nu(A)$. Thus the germ vanishes below degree $n$. Only the highest derivative at each dominant point, with all its differentiations on that root factor, can contribute in degree $n$. The resulting element of $B_n$ is
$$
 \sum_{\nu=1}^s \tau_\nu H(u_\nu)\,Q(Au_\nu)\,\ell_\nu(A)^r
 \tag{9}
$$
for nonzero constants $\tau_\nu$, by (7), distinctness and avoidance of $P=0$.

For a linear form $\ell(A)=\sum l_{ij}A_{ij}$ and a fixed $u=(u_1,u_2)$, the product rule gives
$$
 \mathcal D\big(Q(Au)\ell(A)^r\big)
 =r(\partial_v Q)(Au)\ell(A)^{r-1}
 +r(r-1)\det(l_{ij})Q(Au)\ell(A)^{r-2},
$$
where $v=(u_1l_{22}-u_2l_{21},\,u_2l_{11}-u_1l_{12})$ and the second term is omitted for $r=1$. Thus $\mathcal D^{r+1}$ kills (9), and $\mathcal D^r$ sends it to
$$
 r!\sum_{\nu=1}^s \tau_\nu H(u_\nu)
        (\partial_{v_\nu}^r Q)(Au_\nu).
$$
Here $v_\nu\ne0$ by the differential independence in §3. Each map $Q\mapsto\partial_{v_\nu}^r Q$ is onto the binary forms of degree $n-2r$. The summands indexed by distinct $\nu$ lie in independent spaces: on $A=w\otimes\xi$ they have factors $\xi(u_\nu)^{n-2r}$, independent by the Vandermonde determinant since $n-2r\ge s-1$. The values of $H$ on any $\min(s,d+1)$ of the points are arbitrary. Projecting to these summands and varying both $H$ and $Q$, the span thus has dimension at least
$$
 (n-2r+1)\min(s,d+1).
 \tag{10}
$$
This rank is additive to the earlier contributions: $\mathcal D^r$ kills (4) and all terms obtained for smaller positive $r$ at this same $n$.

For clarity the sum of (10) can be bounded without any numerical search. Put $M=k-b$ and $l=n-2r$. Then $l\ge s-1$ and $d+1=M-l+s+1-(s+1)r$. Conversely, positive contributions at these $l,r$ have $n\le k$ since $s\le b$. For each $l$ the successive contributions after division by $l+1$ are
$$
 \min(s,M-l),\quad \min(s,M-l-(s+1)),\quad\ldots
$$
stopping before nonpositive terms. Thus the additional rank is at least
$$
 \begin{aligned}
 S_1&=\sum_{l=s-1}^{M-1}(l+1)\left(M-l-\left\lfloor\frac{M-l}{s+1}\right\rfloor\right)\\
 &\ge \tfrac12\left[\binom{M+2}3-M\binom{s}2\right].
 \end{aligned}
$$
In fact $2(S_0+S_1)\ge\binom{k+3}3$. Subtract the latter binomial, use $\binom{k+3}3-\binom{M+2}3\le(b+1)\binom{k+2}2$ and $M\binom{s}2\le k\binom b2$. The resulting lower bound for the difference is
$$
 \frac{b-1}{2}\big[(k+2)(k-2b+1)-kb\big]\ge0
$$
by (6). This contradicts (2), excluding every dominant component, including nonreduced ones.

## 5. All roots on fixed surfaces

Now $P$ has degree $b$ and $P E=0$ by (7), i.e. $P\in J$. Set $R=S/(P)$ and $N(l)=\dim R_l$, using zero for negative indices. We first prove
$$
 \dim\operatorname{im}(J_l\to R_l)\le\binom{b+1}3
 \qquad (0\le l\le k).
 \tag{11}
$$
On a general projective line $\mathbf P(\lambda)$ take an affine coordinate $t$ with all the roots finite. In
$$
 C=\mathbb C[t]/(P|_\lambda(1,t))
$$
the image of $J_k$ lies in the kernel of the functional (7), which contains **no nonzero ideal**. Indeed each nonzero ideal contains the last nonzero power of the maximal ideal in at least one local factor, supported on that factor, and (7) is nonzero on each of those one-dimensional socles. In a simple factor this means the entire factor. Dehomogenizations of $J_l$ lie in this same kernel, by multiplying by a suitable power of the dehomogenizing coordinate to reach degree $k$. Fixed-degree binary forms modulo the homogeneous restriction of $P$ embed into $C$, since the point at infinity is off the divisor.

We give the two-cut lifting argument. In a homogeneous ring $B$ take a fixed subspace $T\subset B_l$ and a general nonzerodivisor linear form $H$. Define
$$
 T_j=\{v\in B_{l-j}:H^jv\in T\},\qquad U_j=T_j\bmod H.
$$
Then $\dim T=\sum_{j=0}^l\dim U_j$, since the kernels are $HT_{j+1}$. Further $B_1 U_j\subset U_{j-1}$ for $j\ge1$: extend a solution $v$ rationally at a general $H$ to a nearby solution by constant-rank elimination. Vary $H$ in a direction $D$ and differentiate to get $H^{j-1}(jDv+H\dot v)\in T$, proving the inclusion modulo $H$ in characteristic zero.

Use this first on the image of $J_l$ in $R_l$ with a general projective plane as cut. Restrict each resulting $U_j$ further to a general line of this plane and view it in $C$, writing $W_j$ for this image. Thus $\dim W_0\le b-1$, $W_0$ contains no nonzero ideal, and $(1,t)W_j\subset W_{j-1}$, meaning the span of both products. A nonzero subspace in $W_0$ expands strictly on adjoining its $t$-multiple; otherwise it is an ideal. Hence $\dim W_j\le\max(0,b-1-j)$. Apply the same lifting argument to each $U_j$ in the plane ring, with that general line as cut. Its successive images start at $W_j$ and satisfy the same strict enlargement rule. Consequently
$$
 \dim U_j\le\binom{b-j}2\quad(0\le j<b-1),
 \qquad U_j=0\quad(j\ge b-1).
$$
Summing proves (11). The cuts are nonzerodivisors on the respective hypersurface rings since they contain no component, even with repeated factors. All conditions can be imposed on a general flag, choosing the line general for the finitely many $U_j$ and in the open set used for (7).

As $P\in J$, (11) gives
$$
 \dim E=h_k\ge N(k)-\binom{b+1}3 .
 \tag{12}
$$
On the other hand project $E\subset A_{i-1}$ to $(A/PA)_{i-1}$. Its image has dimension at most $\binom{b+1}3$ by (11), since $E\subset J_{i-1}/I_{i-1}$.

The kernel lies in $(0:P)\cap PA$ in degree $i-1$. Put $l=i-1-b$. For $l<0$ or $P\in I$ it is zero. Otherwise set $A'=S/(I:P)$, $A''=S/(I:P^2)$, writing $a',a''$ for their Hilbert functions (the unit-ideal quotient has zero function). Under multiplication by $P$ from $A'_l$ into $A_{i-1}$ the subspace killed by $P$ has dimension $a'_l-a''_l$. When $A''$ is nonzero it is Gorenstein of socle degree $e-2b$, and $2l\le e-2b$. Minimality of $e$ thus gives $a''_l\ge a''_{l-b}$, using zero in negative degree. Consequently the kernel is bounded by
$$
 a'_l-a''_l\le a'_l-a''_{l-b}=\dim(A'/PA')_l\le N(l).
$$
Combining with (12), and using $l\le k-b-2$, gives
$$
 N(k)-N(k-b-2)\le 2\binom{b+1}3 .
$$
This is impossible: by (6) the left side is the sum of the $b+2$ first differences $b(j-(b-3)/2)$ for $k-b-1\le j\le k$, hence equals $b(b+2)(k-b+1)>2\binom{b+1}3$.

Both types of moving support lead to contradictions. There is no first counterexample, proving the theorem.

## Consequence and scope

In particular the $h$-vector of a standard graded Gorenstein ring of codimension four in characteristic zero is unimodal: reduce by a general linear system of parameters, which is a regular sequence by Cohen–Macaulayness. The Hilbert series of the resulting Artinian Gorenstein algebra in four variables is the original $h$-polynomial. This includes the codimension-four case for domains. We make no unrestricted SI claim, and do not assert any Lefschetz map has maximal rank.

## Reviewed companion from the December campaign

# K1583: PASS; existing-entry support only  Source: pinned campaign 3354ebe, algebra/codimension-four-gorenstein-unimodality-high-characteristic.md. Target: R402.  ## Scope Unimodality and sharp generic two-cut maximum ≤ floor(e/2) for socle e and p>floor(e/2)+1 (including char0), no smaller-characteristic or SI assertion.  ## Proof audit Square-zero span of plane-supported inverse functionals; elementary binary jet rank sum forces small first relation degree b. Two generic cuts lifting relation via derivative H^a (a<p) and ideal-free local functional give dimension losses. Dominant root incidence excluded by generic point-plane flag and bound dim J_j<S0. Remaining surface components identify fixed P, double cuts bound dim J_l/(P), polar induction yields contradiction. Then unimodality by general first polar and binary cutoff. Compressed evaluations give attainment.  ## Literature audit Migliore–Nagel–Zanello math/0703901 Remark3.4, Stanley 1996 p66 and Valla 1998 Problem2.19; char0 partial results before R402. Large-characteristic proof via different incidence; no matching recent wider theorem found. Keep Lean badge covering only previous exact formal scope.  Targeted current solved-conjectures, AI catalogue, primary source searches did not locate an exact equivalent; independent audit not external refereeing. See [codimension-four-gorenstein-unimodality-high-characteristic](supporting/codimension-four-gorenstein-unimodality-high-characteristic.md).
