# Classification of the sharp three-transitive covering radius

Research proof. This supplies the remaining projective-semilinear sufficiency/obstruction in Cameron–Wanless's 2005 classification question, not the previously resolved numerical radius of \(\operatorname{PGL}(2,q)\) itself.

Let \(q=2^m\), let \(H=\operatorname{PGL}(2,q)\) on \(\mathbb P^1(\mathbb F_q)\), and let \(\sigma:x\mapsto x^2\), with \(\sigma(\infty)=\infty\). For \(d\mid m\) put \(G_d=H\rtimes\langle \sigma^d\rangle\); these are exactly the intermediates between \(H\) and \(\operatorname{P\Gamma L}(2,q)\). Write \(\operatorname{rad}(m)\) for the product of the distinct primes dividing \(m\), with \(\operatorname{rad}(1)=1\).

**Theorem.** A permutation on these \(q+1\) points is farthest from \(H\) exactly when it lies in
\[
  \bigcup_{\substack{s\bmod m\\\gcd(s,m)=1}} H\sigma^s .
\]
Thus there are \(|H|\varphi(m)\) farthest permutations. Moreover
\[
 \operatorname{cr}(G_d)=q-2
 \quad\Longleftrightarrow\quad
 \operatorname{rad}(m)\mid d .
\]
In each sharp case the farthest permutations from \(G_d\) are the same as for \(H\). Combined with the necessary list of [CW, Theorem 21(2)], this classifies all \(t>2\) transitive permutation groups attaining the \(n-t\) radius bound: the symmetric and alternating cases on that list and precisely these projective-semilinear cases for \(t=3\). We do not determine the nonsharp numerical radii or the other \(t=2\) cases.

## 1. The arc of a permutation

Realize the hyperbolic quadric \(Q^+(3,q)\) as the Segre image of \(\mathbb P^1(\mathbb F_q)\times\mathbb P^1(\mathbb F_q)\), in coordinates \(X_0X_3+X_1X_2=0\). A permutation \(f\) defines a set \(A_f\) of \(q+1\) points meeting each generator of both rulings exactly once, by taking \((x,f(x))\) on the grid. A plane cuts the grid by the zero set of a nonzero bilinear form in the two pairs of homogeneous coordinates. A rank-one form cuts two generators, hence at most two points of \(A_f\); a rank-two form cuts the graph of a projectivity, meeting \(A_f\) in its agreements with \(f\). Therefore \(A_f\) has no four points coplanar if and only if every \(h\in H\) has at most three agreements with \(f\). As \(H\) is sharply three-transitive, this is exactly distance \(q-2\).

For \(q\ge8\), the Casse–Glynn classification [CG, also CP (1.1)] gives that any such arc is projectively equivalent to
\[
  A_s=\{ [1:t:t^u:t^{u+1}] : t\in\mathbb F_q \}
       \ \cup\ \{[0:0:0:1]\},
 \qquad u=2^s,\quad 1\le s<m,\quad \gcd(s,m)=1 .
\]
In the fixed grid \(A_s\) is the graph of \(\sigma^s\). The key point is that the projective equivalence can be taken to preserve the **designated** hyperbolic quadric; being equivalent as a projective arc alone would not give the needed conclusion.

## 2. Uniqueness of the quadric carrying the arc as a grid transversal

Suppose \(2\le s\le m-2\). The ten quadratic monomials evaluated at the finite points of \(A_s\) have exponents
\[
 0,\ 1,\ u,\ u+1,\ 2,\ u+1,\ u+2,\ 2u,\ 2u+1,\ 2u+2 .
\]
These are distinct except for the indicated repeated \(u+1\), and the largest is \(<q\). A polynomial of degree \(<q\) that vanishes throughout \(\mathbb F_q\) is zero. Hence the only quadratic form vanishing on \(A_s\) up to scalar is the displayed hyperbolic equation.

For \(s=1\), the same polynomial test (degree at most six) gives exactly the three-dimensional space
\[
 a(X_0X_2+X_1^2)+b(X_0X_3+X_1X_2)+c(X_1X_3+X_2^2).
\]
Its polar form is nonsingular only if \(ac+b^2\ne0\), by the two-by-two off-diagonal block \(\begin{psmallmatrix}a&b\\b&c\end{psmallmatrix}\). On the two arc vectors with distinct finite parameters \(t,z\), the polar pairing is
\[
   (t+z)^2\,[\,a+b(t+z)+ctz\,].
\]
If \((a,c)\ne(0,0)\), the nonsingular Möbius map \(t\mapsto(a+bt)/(b+ct)\) is not the identity. Choose a finite \(t\) that is neither a fixed point nor a pole; this is possible as \(q\ge8\). The corresponding finite \(z\ne t\) gives zero pairing, so the line spanned by the two arc points lies on the quadric. Such a quadric cannot carry the arc as a set meeting each of its ruling lines at most once. Thus only \(a=c=0\) is allowed, and again the designated hyperbolic quadric is unique for this property. The case \(s=m-1\) reduces to \(s=1\) by swapping the two grid coordinates and parametrizing by \(t^{2^{m-1}}\).

Consequently a projectivity sending \(A_s\) onto \(A_f\) takes the designated quadric onto itself: its pullback of that quadric is a nonsingular hyperbolic quadric on which \(A_s\) has no collinear pair. A projectivity of the grid either preserves the two generator rulings or interchanges them. After a coordinate swap if necessary, it acts as independent projectivities of the two \(\mathbb P^1\) factors (restrict to one generator of each ruling to read off the actions). Therefore \(f\in H\sigma^sH\) or \(H\sigma^{-s}H\), which are the corresponding single cosets since \(\sigma\) normalizes \(H\).

Conversely any such permutation has at most three agreements with \(H\): a semilinear map with field part \(\sigma^s\) and three fixed points can be conjugated by an element of \(H\) to fix \(0,1,\infty\), after which its projective part is the identity. Its fixed points then form the projective line over the fixed field, of size \(2^{\gcd(s,m)}+1=3\). The cosets indexed by \(s\) are distinct since any Frobenius automorphism in \(H\) fixes \(0,1,\infty\) and must be the identity. For \(q=4\), \(H=A_5\) by its order; the odd coset is precisely the farthest permutations and \(x\mapsto x^2\) is a transposition there. For \(q=2\), \(H=S_3\) and the distance is zero, with the single coset convention.

## 3. Semilinear extensions

For any \(s,j\bmod m\), the maximum number of agreements between a fixed permutation in \(H\sigma^s\) and the elements of \(H\sigma^j\) is
\[
   2^{\gcd(m,s-j)}+1
\]
(including \(q+1\) for identical cosets). Indeed the relative permutations range over the coset with field part \(\sigma^{s-j}\); if there are at least three fixed points the preceding normalization gives the fixed subline, and the pure Frobenius representative attains it. Thus among the farthest permutations from \(H\), a permutation stays at distance \(q-2\) from \(G_d\) precisely if
\[
 \gcd(m,s-j)=1\quad \text{for every }j\in d\mathbb Z/m\mathbb Z.
\]
If every prime dividing \(m\) divides \(d\), this holds for every \(s\) coprime to \(m\). If a prime \(\ell\mid m\) does not divide \(d\), some multiple \(j\) of \(d\) is \(s\bmod\ell\), so no \(s\) works. A permutation not already farthest from \(H\) cannot gain distance by extending \(H\). This proves the criterion and the claimed equality of farthest sets.

## Sources and priority

* [CW] P. J. Cameron and I. M. Wanless, [Covering radius for sets of permutations](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/cw.pdf#page=18), *Discrete Math.* **293** (2005), 91–109, Theorem 21(2) and the paragraph after its proof. They give necessary cases for sharp \(n-t\), explicitly not sufficiency, and Theorem 22(a) gives the old even-\(q\) numerical radius for \(H\). Cameron's [*Permutation codes* slides](https://cameroncounts.github.io/web/talks/pre/perm4.pdf#page=7), slide 25, pose which \(t\)-transitive groups attain the bound. Binzhou Xia's [2017 resolution](https://arxiv.org/abs/1702.04559) of Cameron's BCC19.12 is the numerical radius for \(H\), including the missing odd case. We do not count that result again.
* [CG] L. R. A. Casse and D. G. Glynn, *The solution to Beniamino Segre's problem* \(I_{r,q}\), \(r=3,q=2^h\), *Geometriae Dedicata* **13** (1982), 157–163. For the precise normal form see [CP] M. Ceria and F. Pavese, [On the geometry of a \((q+1)\)-arc of \(\mathrm{PG}(3,q)\), \(q\) even](https://arxiv.org/pdf/2208.00503#page=1), introduction (1.1), *Discrete Math.* **346** (2023), 113594. The imported theorem is the classical projective arc classification, not the permutation classification with the prescribed quadric. Targeted searches for the semilinear covering-radius threshold and the farthest permutation classification did not locate an exact prior.