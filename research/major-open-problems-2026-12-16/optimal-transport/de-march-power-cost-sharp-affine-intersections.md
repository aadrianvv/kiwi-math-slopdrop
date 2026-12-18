# Sharp power-cost affine intersection counts, and counterexamples to De March’s 2018 cardinality claim

Research manuscript. Independently checked within the project; not externally refereed. The sharp count is for the open cyclic affine class defined below, not a convention for positive-dimensional intersections.

## 1. Scope, main theorem and exact antecedent

Let \(d\ge 1\), \(1<p<\infty\), \(p\ne2\), and let \(H\) be a real \(d\times d\) matrix, \(b\in\mathbb R^d\). Define
\[
S(H,b)=\{y\in\mathbb R^d:\ |y|^{p-2}y=Hy+b\},
\]
interpreting the left side as zero at zero. This is exactly the affine-gradient intersection in the source for \(c(x,y)=|x-y|^p,\ x_0=0,\ A(y)=-p(Hy+b)\). Call \((H,b)\) cyclic if \(b,Hb,\dots,H^{d-1}b\) span \(\mathbb R^d\). This is an open dense condition (a nonzero polynomial determinant); it in particular implies \(b\ne0\). Impose \(0\in\operatorname{int}\operatorname{conv}S(H,b)\). Set
\[
m=\begin{cases}
(2-p)^{-1},&1<p<2,\\
1+(p-2)^{-1},&p>2,
\end{cases}\qquad
\ell=\min\{d-1,\lceil m\rceil-2\}.
\]
Then **the maximum number of points is exactly \(2d+1+2\ell\)**. The upper bound also counts multiplicities in the one-variable equation below. It is attained by cyclic pairs with all roots simple, and the exact count and strictly enclosing simplex persist under sufficiently small changes of the affine coefficients. In particular the claimed \(2d+1\) is the correct cyclic maximum exactly for \(d=1\), \(1<p\le3/2\), or \(p\ge3\). In the other cyclic ranges, the examples with more than \(2d+1\) exist in every \(d\ge2\). No assertion for \(p\le1\) or for noncyclic and potentially positive-dimensional intersections is made.

The exact antecedent is [H. De March, arXiv:1805.09469v2 (2018), pp. 15–16 and 28–29](https://arxiv.org/pdf/1805.09469v2#page=15): Theorem 2.22, Remarks 2.23–2.24 and its proof at (3.18)–(3.19). The theorem says the intersection “contains” \(2d+1\) points counted with possible degeneracy for \(1<p<8/5\) or \(p>8/3\); the proof explicitly asserts **exactly** \(2d+1\) positive roots, and Remark 2.23 explicitly gives generic cardinality equality. Remark 2.24 conjectures the same result for \(8/5\le p\le8/3,\ p\ne2\). Our result refutes that conjectured cardinality, the asserted root upper bound, and the generic equality in the parts of the earlier ranges where \(3/2<p<3\). It does not refute the lower bound \(2d+1\); in fact the lower bound with multiplicity also follows in the cyclic class. The preprint's signed-polynomial reduction is prior; the error is the undercount of exponents **outside** the alternating block. In \(d=2\), already a shift \(9/2\) puts all three terms of the second block above the first block. This is separate from the older Ghoussoub–Kim–Lim conjecture discussed and refuted by De March. Targeted exact-title, theorem-number and cardinality searches did not locate an earlier correction or this sharp formula.

## 2. Centering forces simple positive poles in the cyclic class

First take \(1<p<2\) and hence \(m=(2-p)^{-1}>1\). A nonzero solution has parameter \(t=|y|^{p-2}>0\) and satisfies \((tI-H)y=b\). No eigenvalue \(t\) of \(H\) can satisfy this linear equation: a nonzero real left eigenvector at \(t\) would annihilate \(b\), hence all \(H^j b\), violating cyclicity. Thus every solution corresponds bijectively to a root
\[
t^m\bigl|(tI-H)^{-1}b\bigr|=1,\qquad t>0,\ t\notin\operatorname{spec}H. \tag{2}
\]
The map from a root to its point is injective because \(t=|y|^{p-2}\), and \(y=0\) is impossible.

Use any finite convex combination \(\sum_{j=1}^{q}w_j y(t_j)=0\) with \(w_j>0,\ \sum_jw_j=1\), combining repeated points and sorting \(0<t_1<\dots<t_q\). Multiplying by the invertible product \(\prod_j(t_jI-H)\) shows that the polynomial
\[
K(z)=\sum_jw_j\prod_{k\ne j}(t_k-z)
\]
vanishes at \(H\) applied to \(b\). Since it commutes with \(H\), it vanishes at \(H\) on the full spanning Krylov list. Hence the degree-\(d\) minimal and characteristic polynomials (equal by cyclicity) divide \(K\). On each \((t_j,t_{j+1})\), \(\sum_j w_j/(t_j-z)\) is strictly increasing from \(-\infty\) to \(+\infty\). This gives \(q-1\) simple positive zeros, accounting for every root of \(K\), which has degree \(q-1\). Therefore \(H\) has \(d\) different positive eigenvalues \(a_1<\dots<a_d\). Furthermore every pole interval \((0,a_1),(a_1,a_2),\dots,(a_d,\infty)\) contains some \(t_j\): distinct selected zeros lie in distinct gaps between successive \(t_j\)'s. Each pole is genuine because in an eigenbasis the \(d\) components of \(b\) are all nonzero, by cyclicity.

Conversely, if a root \(t_j\) is selected in each of the \(d+1\) successive pole intervals, numbered \(j=0,\dots,d\), their points \(y(t_j)\) form a simplex strictly enclosing zero. Indeed, partial fractions of \(\prod_i(z-a_i)/\prod_j(z-t_j)\) have positive residues \(\omega_j=\prod_i(t_j-a_i)/\prod_{k\ne j}(t_j-t_k)\) by strict interlacing. They sum to one by the coefficient at infinity, and \(\sum_j\omega_j/(t_j-a_i)=0\) upon evaluation at \(z=a_i\). In eigen-coordinates these say \(\sum_j\omega_j y(t_j)=0\). For affine independence, if other real coefficients \(v_j\) sum to zero and \(\sum_j v_j y(t_j)=0\), then the numerator of \(\sum_j v_j/(z-t_j)\) has degree at most \(d-1\) and vanishes at all \(d\) distinct \(a_i\), so every \(v_j=0\).

## 3. The upper bound and attainment

Put \(P(t)=\det(tI-H)=\prod_i(t-a_i)\) and \(N(t)=\operatorname{adj}(tI-H)b\). Then \(|N(t)|^2=Q(t)\) is a real polynomial of degree \(2d-2\) with positive leading coefficient \(|b|^2\). Equation (2) is
\[
P(t)^2-t^{2m}Q(t)=0. \tag{3}
\]
At a pole its left side is nonzero: a genuine simple pole gives \(N(a_i)\ne0\). The coefficients of \(P^2\) are nonzero of alternating sign at every exponent \(0,\dots,2d\), as all \(a_i>0\). Initially suppose \(2m\notin\mathbb Z\). The exponents of the second block are spaced by integers: at most one can be inserted between each consecutive pair of first-block exponents, without increasing the number of variations between these opposite signs. At most
\[
L=\min\{2d-1,\lceil 2m\rceil-2\}
\]
second-block exponents lie strictly above \(2d\). Their final coefficient is negative, whereas the coefficient of \(t^{2d}\) in \(P^2\) is positive, so the contribution is at most the largest odd integer \(\le L\), namely \(2\ell+1\). At integer \(2m\), order tied terms as if the whole second block had been shifted slightly left. The strictly-above count is unchanged, and combining adjacent coefficients at equal exponents, deleting zeros, cannot increase sign variations (a nonzero sum has one of the two original signs). Thus the same bound holds.

For completeness, Descartes' rule for real exponents bounds the number of positive zeros with multiplicities by the sign variations after zero coefficients are removed. Induct on the number of terms, multiplying by a positive power of \(t\) or its reciprocal so that the first exponent is zero. Differentiation removes the first coefficient and preserves the other signs. Rolle's theorem counts at least all but one of the zeros with multiplicity. If the first two signs coincide there is one additional derivative zero before the first positive zero: the function and derivative have the same sign near zero, but the function must turn back to hit zero. This gives precisely the needed induction in both sign cases. Hence (3) has at most \(2d+1+2\ell\) positive roots with multiplicities. A lower bound of \(2d+1\) follows for every centered cyclic pair: the left side of (2) before subtracting one is zero at \(0+\), infinite at each genuine pole from either side, and infinite at \(+\infty\) since \(m>1\) and \(b\ne0\). Each pole interval contains a root by Section 2; all but the first contain at least two counted with multiplicity (a lone root must be tangential). 

For attainment fix the poles \(a_i=i\). Construct \(N(t)\) as a vector of \(d\) real polynomials of degree \(\le d-1\). Its first component before an overall scale \(C^{-1}\) is
\[
N_0(t)=t^{d-1-\ell}\prod_{j=1}^{\ell}(1-t/c_j),\qquad c_j=4^j T.
\]
The other components are \(\varepsilon\) times a basis completion of \(N_0\) in the space of polynomials of degree \(\le d-1\). For any \(\varepsilon>0\), the residue vectors \(u_i=N(i)/P'(i)\) are linearly independent: evaluation at the \(d\) distinct poles is an isomorphism on this polynomial space. Set \(Hu_i=i u_i\), \(b=\sum_i u_i\). This pair is cyclic by the Vandermonde matrix, and its resolvent is \(N(t)/P(t)\) by partial fractions. The normalization \(C^{-1}\) means comparing \(t^m\) times the unscaled vector norm over \(|P(t)|\) to \(C\).

Take one fixed midpoint in each gap \((i,i+1)\), and the fixed point \(d+1\) in the last interval. For \(T>d+1\) large enough all these points are below the \(c_j\), where the product factors have absolute values at most one. Choose \(C>0\), independent of \(T\), strictly larger than the resulting first-coordinate upper bounds at all these points, then choose \(T\) large. At \(t=T\) or any \(t=2c_j\) the factors already passed have absolute values at least one and the unpassed factors at least \(1/2\); \(P(t)\le t^d\). Thus the unscaled norm ratio there is at least \(2^{-\ell}t^{m-1-\ell}>C\) once \(T\) is large, since \(m-1-\ell>0\). At each \(c_j\) the first coordinate vanishes. Once \(T\) is fixed, make \(\varepsilon>0\) sufficiently small that the initial fixed tests and all the \(c_j\)'s have ratio \(<C\). The ratio is infinite at each pole with \(\varepsilon>0\), and zero at \(0+\). There is one crossing before the first pole, two per bounded gap between poles, and \(2+2\ell\) in the last interval: from infinity at its left pole, below at \(d+1\), above at \(T\), then below at each \(c_j\) and above at each \(2c_j\). This gives \(2d+1+2\ell\) distinct roots, all simple by the upper bound. Interlaced roots enclose zero by Section 2. Simplicity gives persistence, as do cyclicity and the enclosing simplex; the same upper bound applies nearby.

For \(p>2\), make the scalar reciprocal reduction, but first justify that \(H\) is invertible. The convex-combination argument of Section 2 only uses \(t=|y|^{p-2}>0\) and \((tI-H)y=b\), so again its eigenvalues are simple and positive. If \(s=1/t\) then
\[
(tI-H)^{-1}b=s(sI-H^{-1})^{-1}(-H^{-1}b).
\]
Cyclicity persists (the spans coincide, by invertibility and Cayley–Hamilton), and multiplying each candidate point by its own positive scalar preserves whether zero is in the interior of its convex hull. Indeed, a separation through zero is unaffected by these scalings, and the converse follows the same way. Hence (2) now holds in the variable \(s\) for \((H^{-1},-H^{-1}b)\) and exponent \(m=1+1/(p-2)\). This is the formula for \(p'=p/(p-1)\in(1,2)\). The transformation is involutive, preserves multiplicity and transfers all statements.

## 4. Small exact certificates and generic contradiction

In \(d=2\), put \(M=40^4,\ c=2M,\ C=16c\). Take eigenvectors
\[
u=(c-1,-1),\qquad v=(2-c,1)
\]
of \(H\) with eigenvalues \(1,2\), respectively, and \(b=(u+v)/C=(1,0)/C\). Their determinant is \(1\) and \(b\) is cyclic. Then
\[
(tI-H)^{-1}b=\frac{(t-c,1)}{C(t-1)(t-2)} .
\]
For every \(9/4\le m\le3\) the ratio before division by \(C\) crosses \(C\) in the seven intervals with consecutive endpoints \(0,1,3/2,2,3,M,c,2c\). At the poles it is infinite. At \(3/2\) and \(3\) it is \(< (27/2)c < C\) using \(t^m\le t^3\) and \(\sqrt{(t-c)^2+1}<c\); at \(M\) it is \(>M^{m-2}c/2\ge20c\); at \(c\) it is \(\le4c^{m-2}\le4c\); at \(2c\) it is \(>(2c)^{m-2}c>16c\). The limit at \(0\) is zero. These signs and the general upper bound give precisely seven simple intersections. At \(m=9/4\) the alleged \(2d+1=5\) upper bound fails already at \(p=14/9\) in the first proved range, and reciprocation gives \(p=14/5\) in the second proved range. At \(m=3\) we get \(p=5/3\) and reciprocally \(5/2\), inside the conjectured range. All matrices and vectors in this explicit example are rational. For \(m=9/4\), substituting \(t=s^2\) into (3) also gives a direct ordinary-polynomial certificate with seven sign changes.

The enclosing simplex and all transverse intersections persist. In fact the map sending an affinely independent simplex of data \((y_0,\dots,y_d)\) near the selected simplex to its affine interpolant for the values \(c_x(0,y_j)\) is continuous by the invertible affine-coordinate matrix. Nearby data also enclose zero, and their interpolants remain in the open set with exactly seven intersections in the planar examples. This refutes the **almost all data** equality of Remark 2.23, rather than relying on nongeneric repeated or spherical intersections.

## 5. Separate maximizing martingale-transport application

The preceding theorem concerns the entire algebraic/geometric intersection. To turn an attaining example into an optimizer with exactly \(k=2d+1+2\ell\) support points in every conditional law, one can apply the converse [De March, Theorem 2.2(ii)](https://arxiv.org/pdf/1805.09469v2#page=6); we give an explicit argument to keep this application and its hypotheses separate. The cost is smooth near the pairs \((0,y_j)\) because every \(y_j\ne0\). Also the derivative in \(y\) of \(c_x(0,y)-A(y)\) is invertible at each solution. Indeed, dividing by \(-p\), the derivative is \(tI-H+(p-2)t\,yy^\top/|y|^2\). The determinant lemma and \(y'(t)=-(tI-H)^{-1}y(t)\) identify its determinant divided by \(\det(tI-H)\) with
\[
-(p-2)t\,\frac{d}{dt}\log\bigl(|y(t)|\,t^{-1/(p-2)}\bigr).
\]
This is nonzero by simplicity in the scalar equation (also after reciprocation).

Write \(A(y)=a+B y\), use \(h(x)=B^\top x\), \(\phi(x)=a\cdot x+J|x|^2/2\), and consider \(G(x,y)=\phi(x)+h(x)\cdot(y-x)-c(x,y)\). By taking \(J\) large, \(x\mapsto G(x,y)\) is uniformly strictly convex in a small closed ball \(K\) about zero, for all \(y\) in small disjoint neighborhoods of the \(y_j\)'s. At \(x=0,y=y_j\), its \(x\)-gradient is \(A(y_j)-c_x(0,y_j)=0\), with invertible mixed derivative. The implicit function theorem in both variables gives pairwise disjoint smooth local diffeomorphisms \(T_j(x)\) with \(T_j(0)=y_j\), solving \(\partial_xG(x,T_j(x))=0\) on a smaller ball. For \(y=T_j(x)\), strict convexity makes \(x\) the unique minimizer on \(K\). Shrink the source ball further, and choose smooth strictly positive probabilities \(w_j(x)\) summing to one with \(\sum_jw_j(x)T_j(x)=x\). To do this, assign small positive constants to the points outside the enclosing simplex and solve the remaining affine system on that simplex, preserving positivity by continuity. Choose a nonzero smooth probability density with compact support there as \(\mu\), and let \(\nu=\sum_j (T_j)_*(w_j\mu)\); these are smooth compactly supported marginals since the branches are disjoint local diffeomorphisms. The conditional law \(\sum_jw_j(x)\delta_{T_j(x)}\) is martingale. For \(\psi(y)=-\min_{x\in K}G(x,y)\), the inequality \(\phi(x)+\psi(y)+h(x)\cdot(y-x)\ge c(x,y)\) on the relevant supports is saturated by precisely the unique minimizing \(x\) for each \(y\) in \(\operatorname{supp}\nu\). Integrating over martingale plans shows optimality for **maximizing** \(\mathbb E|X-Y|^p\), and the unique minimizing \(x\) in this inequality determines the joint law from \(\nu\), hence gives uniqueness. In particular the excess geometric branches can really occur in optimizing kernels. No corresponding general upper bound for arbitrary marginals, noncyclic affine intersections or minimum-cost optimizers is claimed.
