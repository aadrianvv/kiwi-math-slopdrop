# A Wachspress map between octahedra can have three interior preimages

**Theorem.** There are explicit combinatorially equivalent rational octahedra \(P,Q\subset\mathbb R^3\) for which the Wachspress map from \(P\) to \(Q\) is not injective; in fact one target point has at least three distinct interior preimages on one straight line. Counterexamples exist in every dimension \(d\ge3\). This refutes Martin Winter's Conjecture 5.11 in [Rigidity, Tensegrity, and Reconstruction of Polytopes Under Metric Constraints, IMRN 2024, §5.7](https://academic.oup.com/imrn/article/2024/9/7721/7480215), also stated as open for all \(d\ge3\) in his [COCOW slides, p. 36 in the PDF](https://warwick.ac.uk/fac/sci/maths/people/staff/winter/cocow2024_slides.pdf#page=36). The planar affirmative result of [Floater and Kosinka](https://www.cs.rug.nl/~jiri/papers/10FlKo1.pdf) is unchanged. The result does not contradict Winter's surjectivity theorem or settle his separate reconstruction/tensegrity conjectures.

## 1. Source and target

Use the labels \(1,2,3,4,E,F\). Set \(\rho=19/20\), \(\tau=3/4\), and specify the six vertices by the rows of the following table:
\[
\begin{array}{c|r r r|r r r}
 &\multicolumn{3}{c|}{p_i}&\multicolumn{3}{c}{q_i}\\\hline
1&1&1&0&0&1&0\\
2&1&-1&0&0&-1&0\\
3&-1&0&1&0&0&1\\
4&-1&0&-1&\tau&0&-1\\
E&1/\rho&0&0&1&0&0\\
F&-1/\rho&0&0&-1&0&0 .
\end{array}
\]
Both convex hulls are full dimensional with the origin interior: in \(P\) the first four vertices already have zero as their tetrahedral centroid, while in \(Q\) the five points \(q_1,q_2,q_3,q_E,q_F\) have full-dimensional positive hull on the upper side of \(z=0\) and the remaining point is below. More explicitly, the eight strict supporting planes below bound both polytopes with all inequalities strict at the origin.

The triangular facets are exactly the eight triples obtained by picking one label from each of \(\{E,F\},\{1,2\},\{3,4\}\). To check this for \(P\), let \(\delta,\sigma,\eta\in\{-1,1\}\) encode the three choices. The support functional
\[
\delta\rho x+\sigma(1-\delta\rho)y+\eta(1+\delta\rho)z
\]
is one on the three selected vertices and strictly less on the other three. For \(Q\) use \(\delta x+\sigma y+bz\) with \(b=1\) when choosing \(3\), or \(b=\delta\tau-1\) when choosing \(4\). Its values at the unchosen vertices are strictly less than one. Each displayed triangle is nondegenerate. A convex three-polytope with six vertices has at most eight facets by Euler's formula and \(3f_2\le2f_1\); thus these are all the facets and the labels give the required face-lattice isomorphism.

## 2. Axis derivative from the polar

Let \(C=P^\circ\), and let \(C_i\) be the solid cone cut off by the dual facet bearing label \(i\): equivalently \(C_i=\{z\in C:\langle p_i,z\rangle=h_P(z)\}\), where \(h_P\) is the support function. This is a truncated cone, not the unbounded normal cone. Winter's §3.3, especially (3.4), defines \(\alpha_i(x)\) as the fraction of the polar volume of \(P-x\) in its corresponding cone. The projective change \(z\mapsto z/(1-\langle x,z\rangle)\) maps \(C\) onto \((P-x)^\circ\) and each labelled \(C_i\) to its corresponding region. Indeed it preserves rays and the inequalities become \(p_i\cdot z\le1\) after multiplying by the positive denominator. For the inverse denominator note \(x\in\operatorname{int}P\), so \(h_P(w)-x\cdot w\ge0\), and the corresponding denominators are positive; equivalently \(1+x\cdot w>0\) for \(w\in(P-x)^\circ\), since \(0\in\operatorname{int}P\) gives \(-x\in\operatorname{int}(P-x)\). The Jacobian in dimension three is \((1-\langle x,z\rangle)^{-4}\) by the rank-one determinant identity. Therefore, for \(x=se_1\),
\[
\alpha_i(se_1)=\frac{\int_{C_i}(1-su)^{-4}\,du\,dv\,dw}{\int_C(1-su)^{-4}\,du\,dv\,dw},\qquad
C=\{(u,v,w): |u|\le\rho,\ |v|\le1-u,\ |w|\le1+u\}. \tag{1}
\]
The formula for \(C\) is just the six vertex inequalities. Reflection of \(v\) and of \(w\) in (1) gives \(\alpha_1=\alpha_2\) and \(\alpha_3=\alpha_4\) on the whole axis. Thus \(\phi(se_1)=F(s)e_1\) with \(F(s)=\alpha_E-\alpha_F+\tau\alpha_4\), using the exact vertex map of Definition 4.2. Moreover \(\int_C u=0\), either by cross sections of area \(4(1-u^2)\) or the symmetry \((u,v,w)\mapsto(-u,w,v)\). Differentiation at \(0\) in (1), where the integration domain is compact and the denominator stays bounded away from zero, yields
\[
F'(0)=\frac4{|C|}\left(\int_{C_E}u-\int_{C_F}u+\tau\int_{C_4}u\right).
\]
For the first integral use the parametrization of \(C_E\) by \(\lambda(\rho,v,w)\) with \(0\le\lambda\le1\), \(|v|\le1-\rho\), \(|w|\le1+\rho\). The absolute volume Jacobian is \(\lambda^2\rho\); integrating the first coordinate \(\lambda\rho\) gives \(\rho^2(1-\rho^2)\). The \(F\) integral is its negative by symmetry. For \(C_4\), parameterize by \(\lambda(u,v,-1-u)\) with \(0\le\lambda\le1\), \(|u|\le\rho\), \(|v|\le1-u\); the absolute Jacobian is \(\lambda^2\). Thus
\[
\int_{C_4} u=\frac14\int_{-\rho}^{\rho}2u(1-u)\,du=-\frac{\rho^3}{3}.
\]
Consequently the expression in parentheses is \(\rho^2(2(1-\rho^2)-\tau\rho/3)=-17\rho^2/400<0\).

The Wachspress map extends continuously to \(P\) and sends each vertex to its label mate (Winter's Remark 3.7(i) and Definition 4.2). In particular \(F(-1/\rho)=-1\) and \(F(1/\rho)=1\), whereas \(F(0)\in(-1,1)\) by strict positivity of all interior coordinates. Since \(F'(0)<0\), for sufficiently small \(\epsilon>0\) one has \(F(-\epsilon)>F(0)>F(\epsilon)\). Applying the intermediate value theorem on \((-1/\rho,-\epsilon)\) and \((\epsilon,1/\rho)\) gives two additional preimages of \(\phi(0)\). Every point on this open axis segment is interior to \(P\), by convexity and the fact that its midpoint \(0\) is interior. In particular neither boundary issues nor a zero Jacobian are needed to infer failure of injectivity.

## 3. Any larger dimension by products

For full-dimensional polytopes \(A,B\), the Wachspress coordinates on \(A\times B\) at \((x,y)\) factor as \(\alpha_{ij}^{A\times B}(x,y)=\alpha_i^A(x)\alpha_j^B(y)\). Translate both base points to zero and write \(a(u)=h_A(u)\), \(b(v)=h_B(v)\). The product polar is \(a(u)+b(v)\le1\); membership in its cone for the vertex \((i,j)\) means the separate support functions are maximized at \(i,j\), respectively. If \(A\) has dimension \(k\), the portion of that \(i\)-cone with \(a(u)\le t\) has volume \(t^k|C_i^A|\) by scaling. Therefore integrating in \(t=a(u)\), then \(v\), gives
\[
|C_{ij}^{A\times B}|=k|C_i^A||C_j^B|\int_0^1 t^{k-1}(1-t)^{\dim B}\,dt .
\]
The common integral cancels upon normalization. Take the product of our pair with any fixed rational polytope of dimension \(d-3\). Its corresponding Wachspress map is \((x,y)\mapsto(\phi(x),y)\) by this factorization and linear precision. All three interior preimages therefore persist.

**Priority checkpoint.** Winter's literal conjecture is on combinatorially equivalent convex polytopes; these examples meet that requirement even with rational vertices and simplicial three-dimensional factors. His 2024 slides explicitly distinguish this conjecture from counterexamples for other generalized barycentric coordinates. The planar mean-value failures in Floater–Kosinka and the March 2026 counterexample to a different Wachspress conjecture about polycons bounded by conics are not instances. Targeted searches for the exact quoted Winter problem, octahedral folds, and the indexed EulerSolve, Left to Solve, Cinna and Kiwi collections found no matching prior counterexample.