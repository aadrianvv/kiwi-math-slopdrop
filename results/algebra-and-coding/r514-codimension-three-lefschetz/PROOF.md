# Codimension-three weak Lefschetz through socle degree eight

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r514.md). This is not peer review or formal verification.

Proposed proof, pending external review.

**Theorem.** Every standard graded Artinian Gorenstein algebra of embedding dimension at most three and socle degree at most eight over a field of characteristic zero has the weak Lefschetz property: multiplication by a general linear form has maximal rank between each pair of successive degrees.

The new case targeted here is socle degree seven, especially the compressed Hilbert vector $(1,3,6,10,10,6,3,1)$. The even step to eight is a standard consequence. This is a bounded-degree result, **not** the full codimension-three problem of [Migliore–Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). See [Boij–Migliore–Miró-Roig–Nagel–Zanello](https://arxiv.org/pdf/1302.5742) for reduction to odd compressed algebras and the result through five, and [Javadekar, Introduction](https://arxiv.org/pdf/2608.27232#page=1) for background and other special cases.

## 1. Reduction

Work over an algebraically closed field $K$ of characteristic zero. Nonvanishing of a suitable product of minors over the algebraic closure suffices over the original infinite field. Use three variables, permitting linear relations. Write $V=K^3$, $S=\operatorname{Sym}V=K[x,y,z]$. A Gorenstein quotient of socle degree $e$ is given by a nonzero functional $F:S_e\to K$ with annihilator
$$
 I_j=\{a\in S_j:F(aS_{e-j})=0\},\qquad j\le e.
$$
Indeed compose the quotient with a socle identification and use perfect pairing. Conversely the displayed definition, with all terms above degree $e$ killed, gives perfect pairings and a Gorenstein quotient.

For $e=2d-1$, the only map to test is the middle one. Injectivity there implies injectivity earlier, by multiplying a hypothetical nonzero kernel element up to a nonzero one in degree $d-1$ using perfect pairing and generation. Surjectivity later follows by duality. On $W=S_{d-1}$ put
$$
 C(a)(Y)=F(a Y^d),\qquad H_\ell(a,b)=F(\ell ab),
 \qquad Y,\ell\in V,\quad a,b\in W.
$$
Thus $C:W\to S_d^*$, identifying functionals with homogeneous polynomials by evaluation on pure powers. The goal is $\operatorname{rank}H_\ell=\operatorname{rank} C$ generically.

It suffices to rule out failure when $C$ is injective. Indeed, if its rank is $r<\dim W$, add to $F$ an evaluation at a point $L\in V^*$ with $L^d\notin\mathrm{im}\,C$ and $L^{d-1}$ not vanishing identically on $\ker C$. Such choices form a nonempty open set since powers span and the target dimension exceeds $\dim W$. This rank-one addition increases the rank of $C$ by one (intersect kernels), but increases the rank of each $H_\ell$ by at most one. Thus failure would persist to the injective case. This is the compressed reduction.

For $e=2d$ apply the odd case of degree $2d-1$ to the nonzero polars $a\mapsto F(v a)$ for $v$ in a basis of $V$. Choose one $\ell$ good for all of them. The intersection of the polar annihilators is $I$ through degree $2d-1$, by generation. Hence multiplication by $\ell$ on $S/I$ is injective from $d-1$ to $d$ and this suffices by the same reasoning. Degrees zero and one are immediate.

## 2. A small-degree kernel

Assume $2\le d\le4$, $C$ injective, and $H_\ell$ singular over the rational function field of the three coordinates of $\ell$. Write $N=\dim W=\binom{d+1}{2}$ and $c\ge1$ for the generic corank. The Plücker vector of the kernel can be written with relatively prime homogeneous polynomial entries of common degree $t$ satisfying
$$
 2t\le N-c.                                                     \tag{1}
$$
Indeed the matrix of all $(N-c)$-minors is symmetric of rank one over that field. Its column line is the exterior power of the image, which identifies by complementary minors and signs with the exterior power of the kernel since $H_\ell$ is symmetric. Divide a nonzero column by its common factor to obtain a primitive homogeneous vector $v$. The matrix is $\sigma v v^{\mathsf T}$ with $\sigma$ polynomial: a denominator prime in lowest terms could not divide all the diagonal products of primitive entries. This proves (1) without any constant-rank hypothesis at special $\ell$.

For $a$ in this kernel, $C(a)(Y)$ is killed by $\ell\cdot\partial_Y$, since $F(a\ell Y^{d-1})=0$. Apply the exterior power of $C$ to the kernel vector. For $c=1$ this gives a nonzero polynomial $G(\ell,Y)$ of bidegree $(t,d)$ killed by $\ell\cdot\partial_Y$. For $c\ge2$ contract $c-2$ slots by suitable constant functionals to obtain a nonzero alternating tensor, a polynomial $G(\ell,Y,Z)$ of multidegree $(t,d,d)$ alternating in $Y,Z$ and killed by both $\ell\cdot\partial_Y$ and $\ell\cdot\partial_Z$. These equations, first valid generically, are polynomial identities.

In either case $t\ge d$. In fact, for $U=\ell\cdot\partial_Y$, $D=Y\cdot\partial_\ell$, we have $[U,D]=t-d$ on the indicated bidegree. If $UG=0$, induction gives
$$
 U D^j G=j(t-d-j+1)D^{j-1}G.
$$
Taking the first $j\ge1$ with $D^jG=0$ proves the claim and shows that $DG=0$ when $t=d$. The same holds for $Z$.

Thus (1) excludes $d=2,3$, and when $d=4$ gives $c\le2$ and $t=4$. If $c=2$, the equal-degree identities show invariance under shears in either direction between $\ell$ and either of $Y,Z$. These generate $\mathrm{SL}_3$ on the three slots (commutators give the remaining elementary operations). On invertible triples $G$ therefore depends only on the determinant, and by homogeneity it is a multiple of $\det(\ell,Y,Z)^4$. This is symmetric, a contradiction.

Hence $c=1,\ t=4$. Let $A(\ell)\in S_3$ be the primitive polynomial kernel vector. The same shear invariance in the two slots gives a single nonzero ternary quartic $f$ with
$$
 C(A(\ell))(Y)=G(\ell,Y)=f(\ell\times Y).                       \tag{2}
$$
Here $\times$ means the three signed two-by-two minors. Indeed independent pairs with the same cross product are related by $\mathrm{SL}_2$. On each chart of a nonzero cross product one can choose a pair regularly, e.g. $(1,0,-u/w),(0,w,-v)$ for cross product $(u,v,w)$ with $w\ne0$. Thus the function of the cross product is rational with no poles off zero, hence polynomial by unique factorization; homogeneity gives degree four. Arbitrary linear changes of $(u,v,w)$ are allowed: a common change $M$ on the two input vectors induces $(\det M)M^{-\mathsf T}$ on their cross product, and every invertible $3\times3$ matrix occurs this way over $K$.

## 3. The quartic constraints

Let $U$ be the span in $S_4^*$ of the polynomials on the right of (2) as $\ell$ varies. Put $r=\dim U$. We have
$$
 U\subseteq C(W)=I_4^\perp,\qquad r\le10.
$$
In particular when $r=10$ the annihilator of $U$ is exactly $I_4$. Also $I_3=0$ by compression.

Use the matrix
$$
 B_f=\left([\ell^\alpha Y^\beta]f(\ell\times Y)\right)_{\alpha,\beta},
$$
where both indices run over the degree-four triples sorted by increasing first and then increasing second entry, numbered $0$ to $14$. Its rank is $r$ by taking the coefficient span in (2). A column vector $b$ in its kernel gives the annihilating quartic
$$
 \sum_\beta b_\beta\,\frac{x^{\beta_1}y^{\beta_2}z^{\beta_3}}{\beta!},
 \qquad \beta!=\beta_1!\beta_2!\beta_3!.
 \tag{3}
$$
Indeed the differential pairing with a polynomial $Y\mapsto F(aY^4)$ is $4!$ times the ordinary pairing with $F(a\,\cdot)$. This specifies all normalizations.

**Binary case.** Write $E$ for the span of first derivatives of $U$, a space of cubics, and $e'=\dim E$. If $e'<r$, then
$$
 r+e'\le 10.                                                    \tag{4}
$$
To see this set $D=C^{-1}U$, of dimension $r$. For every $\ell$, $H_\ell D\subset E$ when $W^*$ is written as cubics. Thus $H_\ell$ maps $\operatorname{ann} E$ into $\operatorname{ann}D$, from dimension $10-e'$ to $10-r$. Its kernel there is nonzero. Corank one for general $\ell$ implies $A(\ell)\in\operatorname{ann}E$, and these vectors span $D$ by (2). This proves (4).

If $f$ depends only on $u,v$, then for $\ell=(a,b,c)$, $Y=(X,Y_2,Z)$ the output is $f(bZ-cY_2,cX-aZ)$. Its coefficient span is
$$
 U=\bigoplus_{j=0}^4 Z^{4-j}U_j ,
$$
where $U_j$ is the span of the order $4-j$ derivatives of the binary form $f(-Y_2,X)$. This follows by Taylor expansion, extracting the coefficients of $a,b,c$. Similarly $E=\bigoplus_{j=0}^3 Z^{3-j}U_j$ by differentiating also in $Z$. Hence $e'=r-1$. If the binary form is not a fourth power then $\dim U_1=\dim U_3=2$ (transpose derivative maps), so $r\ge7$, contradicting (4).

For a fourth power take $f=w^4$. Then $U$ is all binary quartics in $X,Y_2$, $E$ all binary cubics. We have $D\subseteq zS_2$ by the argument for (4), and $zD\subseteq I_4$ since $U$ is killed by $\partial_Z$. Thus the socle-five polar $F(z^2\,\cdot)$ has a quotient with degree-two dimension at most one, since the five independent elements of $D/z$ annihilate it. Its degree one has dimension three since $I_3=0$. This is impossible: degree two of dimension at most one forces every later degree to have dimension at most one (if nonzero, take a square spanning degree two and multiply by variables inductively), whereas degree four must have dimension three.

## 4. The nonlinear-component calculation

Suppose $f$ has a nonlinear irreducible factor of multiplicity one. Choose a smooth point on that component away from all the others with tangent contact exactly two. Such a point exists in characteristic zero: on an affine chart a nonlinear plane curve can locally be written over a separating coordinate $t$ with other coordinate $s$, and $d^2s/dt^2$ is not identically zero in its function field. Otherwise $s$ would be linear in $t$, since the constants of this derivation are $K$ (a nonconstant element also gives a separating coordinate). At a general smooth point this gives the required contact.

Place that point at $(1:0:0)$ with tangent $w=0$ in coordinates $(u,v,w)$. The coefficients of $u^3 w,u^2 v^2$ are nonzero and can both be normalized to one. Triangular substitutions $u\mapsto u+\alpha v+\beta w$, $v\mapsto v+\gamma w$ eliminate successively $uv^3,u^2vw,u^2w^2$: the new coefficients involve the fresh parameters with nonzero coefficients $2,2,3$, respectively. Thus
$$
 f=u^3w+u^2v^2+p uv^2w+q v^4+r_0 uvw^2+s v^3w
        +t uw^3+b v^2w^2+c vw^3+h w^4 .
$$
The following small coefficient calculation is included explicitly. Put
$$
 H=(0,1,2,3,4,5,6,7,8,11),\qquad J=(9,10,12,13,14),
 \quad D=B_f[H,H].
$$
Then $\det D=-81$. For $R=B_f[J,J]-B_f[J,H]D^{-1}B_f[H,J]$, indexing its rows and columns from zero, the entries below are:
$$
\begin{array}{c|l}
00& 2(2p+9q)/3\\
01& -(7r_0+9s)/3\\
02& -2(p^2-t+b)/3\\
11& 4(3t+b)\\
03& (p r_0+3c)/3\\
13& -(8pt-r_0^2+24h)/3\\
04& (2pb+3qt-3qb-3r_0s-2h)/3
\end{array}
$$
One way to reproduce these identities with just polynomial operations: expand the three binomials in each monomial of $f(\ell\times Y)$ and compute the determinant on $H$ and the seven bordered determinants (append $J_i$ to the row list, $J_j$ to the column list), dividing the latter by $-81$. See also the [exact replay](check_quartic.py) and [expected output](check_quartic.out). Run `python3 check_quartic.py` without optimization; the script uses only the Python standard library. The replay matched the expected output byte-for-byte on Python 3.12.16.

By $r\le10$ these entries vanish. Successively,
$$
 q=-2p/9,\quad s=-7r_0/9,\quad t=p^2/4,\quad b=-3p^2/4,\quad
 c=-p r_0/3,\quad h=(r_0^2-2p^3)/24,\quad 8p^3=9r_0^2.
$$
If $p=0$ this leaves $f=u^3w+u^2v^2$. Otherwise substitute $(u,v,w)\mapsto(u,\lambda v,\lambda^2w)$ and divide by $\lambda^2$; we may set $p=2,r_0=8/3$ by choosing the square root's sign. With $U'=3u-2v-w$, $V'=v+w$, the result factors as
$$
 27 f=U'\big((U')^2 w+3U'(V')^2+12(V')^3\big).
$$
Shifting $V'$ by a multiple of $U'$ removes $U'(V')^2$ inside the parentheses; the other lower terms are absorbed into $(U')^2$ times a new third coordinate. Up to invertible changes and scale this is $u^3 v+v^3w$.

## 5. The finite list and contradictions

If no nonlinear factor occurs simply, the remaining possibilities are a squared irreducible conic or a product of lines. A product depending on three variables either has three independent lines with one repeated, or four distinct lines with either three concurrent or none concurrent. The normal forms in the table follow by linear changes: three distinct lines in a pencil can be taken to the factors of $u^3+v^3$. The other cases depending on at most two variables were handled in §3.

Here are principal minors of $B_f$, with indices as in §3. They can be calculated by the same binomial expansion. The first two already contradict the rank bound. In every remaining row $r=10$, so any annihilating quartic in (3) belongs to $I_4$.
$$
\begin{array}{c|c|r}
 f & \text{indices} & \det\\ \hline
 (uv+w^2)^2 & 0,\ldots,14 & -16384\\
 uvw(u+v+w) & 1,2,3,5,6,7,8,9,10,11,12 & 6\\
 u^2vw & 1,2,3,5,6,7,8,9,10,11 & -4\\
 w(u^3+v^3) & 1,\ldots,10 & -729\\
 u^3v+v^3w & 0,1,2,3,5,6,7,8,9,10 & -729\\
 u^3w+u^2v^2 & 0,1,2,3,4,5,6,7,8,11 & -81
\end{array}
$$

For clarity we list the few necessary annihilators. Each follows by applying the indicated differential operator to $f(\ell\times Y)$ and obtaining zero identically in $\ell$.

* For $u^2vw$ and $u^3w+u^2v^2$, the three elements $x^4,x^3y,x^3z$ annihilate, so $x^3\in I_3$ by perfect pairing.
* For $u^3v+v^3w$ the elements $y^4,x^2y^2,2x^3z+3y^2z^2,x^3y-y^3z$ annihilate. In the quotient $x^3yz=y^3z^2$ and $2x^3yz+3y^3z^2=0$, so $y^3z^2=0$. Every degree-four monomial is divisible by $y,x^2$ or $z^2$. Hence $y^3 S_4\subset I_7$, forcing $y^3\in I_3$.
* For $w(u^3+v^3)$ the elements $z^4,x^2y^2,z(x^3-y^3),4x^3y+y^4,x^4+4xy^3$ annihilate. Thus $x^3yz=y^4z=-4x^3yz$, giving $x^3yz=0$, and $x^4y=-4xy^4=16x^4y$, giving $x^4y=0$. Every degree-four monomial is divisible by $y,z^4,xz$ or $x^2$. Hence $x^2y S_4\subset I_7$, forcing $x^2y\in I_3$.

Each case contradicts $I_3=0$. This excludes the kernel in §2 and completes the proof.
