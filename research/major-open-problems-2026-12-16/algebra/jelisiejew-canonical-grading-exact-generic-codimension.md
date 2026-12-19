# Exact codimension of the canonically graded locus

**Same package as Jelisiejew's Conjecture 3.21.** Let \(B_j=\binom{n+j-1}{n-1}\), take \(n,d\ge1\), and work in characteristic zero or characteristic \(p>d\). In the affine space \(P_{\le d}\) of divided-power dual generators, the locus \(\mathcal C_{n,d}\) of polynomials \(f\) of exact degree \(d\) with \(A_f\simeq\operatorname{gr}A_f\) has geometric codimension
\[
 \boxed{\quad\sum_{m=0}^{d-1}\bigl(B_m-n B_{d-m+1}\bigr)_+ .\quad} \tag{1}
\]
The same codimension holds in the fiber with its degree-\(d\) part fixed at a general \(F\); there the canonically graded subset is a closed polynomial graph over a linear space of dimension \(\sum_m\min(B_m,n B_{d-m+1})\). This concerns the space of dual polynomials and a fixed-top orbit, not the moduli space of isomorphism classes. The all-characteristic yes/no theorem is in the companion; the orbit dimension formula here is not asserted for small characteristic.

**Prior scope.** [Jelisiejew, *Classifying local Artinian Gorenstein algebras*](https://link.springer.com/article/10.1007/s13348-016-0183-1), Proposition 2.14 and Proposition 2.18 describe the group action and its Lie-algebra annihilator; §2.4 and Proposition 2.20 give the characteristic-zero fixed-top tangent dimension machinery, and Proposition 3.19 describes the canonically graded generator locus as constructible and irreducible. His Theorem 2.21 already proves closedness of the fixed-top unipotent orbits over the complex numbers. His Proposition 3.20 uses just the highest lower-degree block to exclude generic canonical grading in characteristic zero. The new evaluation here is the explicit numerical rank of every block and its resulting codimension, together with the characteristic-safe truncated stabilizer argument. The classical input is the Alexander–Hirschowitz double-point interpolation theorem; the primary positive-characteristic scope used here is explicit in the papers of [Alexander–Hirschowitz, *Generic Hypersurface Singularities*, Theorem A](https://arxiv.org/pdf/alg-geom/9703029#page=1) (degree at least five over an algebraically closed field) and [Chandler, *A brief proof of a maximal rank theorem for generic double points in projective space*, Theorems 1–2 and §7](https://doi.org/10.1090/S0002-9947-00-02732-X) (her introduction specifies an infinite field; Theorem 2 includes the needed quartic cases, with binary Hermite interpolation separately elementary).

## 1. Rank of each degree block

For \(F\in P_d\) homogeneous and \(0\le m<d\), use the same maps as the companion:
\[
 T_{m,F}:S_m\longrightarrow P_{d-m}\oplus P_{d-m+1}^{\,n},\qquad
 \sigma\longmapsto(\sigma\circ F,(\partial_i\sigma\circ F)_i).
\]
Here \(S_j=k[x_0,\ldots,x_{n-1}]_j\), \(\circ\) is ordinary contraction on divided exponents, and \(\partial_i\) is the usual derivative of the operator polynomial. We claim the general rank is
\[
 \operatorname{rank}T_{m,F}=\min(B_m,nB_{d-m+1}). \tag{2}
\]
For \(m=0\) the rank is one since \(F\ne0\). For \(m>0\), \(m\) is invertible, so Euler's identity gives the first entry from the other entries, yielding the upper bound. Let \(a=\lfloor d/2\rfloor\). For general \(F\), contraction \(S_a\to P_{d-a}\) is injective, as in the companion (take a sum of divided powers at \(B_a\) degree-\(a\) evaluation-independent points). For \(m\le a\) this gives injectivity directly; for \(m=a+1\) the derivative entries give it, since \(m\) is invertible.

When \(m\ge a+2\), put \(s=d-m+1\), so \(2\le s\le m-1\). Take \(B_s\) general points \(v\) in \(\mathbf P^{n-1}\), with independent degree-\(s\) evaluations, and put \(F=\sum_v L_v^{[d]}\), where \(L_v^{[j]}=\sum_{|\alpha|=j}v^\alpha X^{[\alpha]}\). Then the derivative contraction entries are \(\sum_v(\partial_i\sigma)(v)L_v^{[s]}\), with independent \(L_v^{[s]}\). Euler's identity with \(m\) invertible identifies the common kernel with the degree-\(m\) forms in the ideal of the corresponding projective double points. The rank is as in (2) by double-point interpolation. Explicitly, \(m\ge4\) in this range, so no quadratic or cubic exception occurs. When \(m=4\), the present range forces \(d=5,\ s=2\), and the possible exceptional projective dimensions \(2,3,4\) would require \(5,9,14\) points, whereas \(B_2=6,10,15\) there. The projective line uses the elementary double-root count (a binary form must be divisible by the product of the squared linear vanishing factors); \(n=1\) gives rank one directly. For \(m\ge5\) there are no exceptions. The independence of degree-\(s\) evaluations and the double-point condition are nonempty opens of the same tuple space, hence can be imposed simultaneously. For each \(m\) this proves (2) on a nonempty coefficient open; intersect the finitely many such opens. All uses of general points can be geometric over finite base fields.

## 2. Exact orbit dimension without inseparability assumptions

Let \(V=k[x_0,\ldots,x_{n-1}]/\mathfrak m^{d+1}\), with its degree filtration; all automorphisms and units below are truncated in \(V\). Let \(U\) consist of linear maps \(g(a)=u\phi(a)\), with unit \(u\equiv1\bmod\mathfrak m\) and algebra automorphism \(\phi(x_i)\equiv x_i\bmod\mathfrak m^2\). This is an algebraic group and affine as a variety by the free coefficients of these units and substitutions. Its associated linear space is
\[
 \mathfrak u=\{D=\delta+\mu_h:\ h\in\mathfrak m,\ \delta\text{ a derivation},\ \delta(x_i)\in\mathfrak m^2\},
\]
where \(\mu_h\) denotes multiplication by \(h\). Both \(D\) and \(g-I\) raise filtration by at least one, so their \((d+1)\)-st powers vanish. The finite exponential and logarithm polynomials are inverse on such nilpotent operators (all denominators through \(d\) are units).

For clarity, these polynomials identify the actual varieties \(\mathfrak u\) and \(U\). If \(D\in\mathfrak u\) set \(E_t=\exp(tD)\). For \(a,b\in V\) the polynomial
\[
 W(t)=E_t(ab)E_t(1)-E_t(a)E_t(b)
\]
has degree at most \(d\), since a coefficient of \(t^q\) belongs to \(\mathfrak m^q\). The derivative equation of \(E_t\) and the Leibniz rule for \(\delta\) give \(W'=(\delta+2\mu_h)W\), \(W(0)=0\), so coefficient induction gives \(W=0\), using invertibility of \(1,\ldots,d\). Consequently \(u=E_1(1)\) is a unit and \(u^{-1}E_1\) is an algebra automorphism with identity linear part.

Conversely, for \(g\in U\) consider the polynomial \(g_t=\sum_{q=0}^{d}\binom{t}{q}(g-I)^q\). The identity \(g_t(ab)g_t(1)=g_t(a)g_t(b)\) holds at each of \(t=0,1,\ldots,d\), where \(g_t=g^t\) is a group power. Both sides have degree at most \(d\) by the same coefficient filtration, so this is a polynomial identity by the invertible Vandermonde determinant at those \(d+1\) values. Differentiate at \(t=0\): \(D=\log g\) satisfies \(D(ab)=D(a)b+aD(b)-D(1)ab\). Hence \(D-\mu_{D(1)}\) is a derivation raising the filtration, and \(D\in\mathfrak u\).

Now \(F\circ \exp(D)=F\) as linear functionals on \(V\) if and only if \(F\circ D=0\): \(\exp(D)-I=DQ(D)\) with \(Q(0)=1\) and \(Q(D)\) invertible. Therefore the stabilizer is polynomially isomorphic to the kernel of \(D\mapsto F\circ D\). This proves the orbit dimension is the rank of that map, without assuming that a general orbit differential is separable. Since \(F\) is homogeneous, the degree-increase-\(j\) parameter subspace acts into the dual degree \(d-j\), and the map on that block is \(T_{d-j,F}^{\,\top}\). Summing (2) gives the claimed orbit dimension.

## 3. The locus and its fixed-top graph

A degree-\(d\) homogeneous generator has canonically graded apolar algebra, and any generator of a canonically graded algebra lies in the substitution-unit orbit of a homogeneous generator, by [Jelisiejew, Proposition 2.14 and Proposition 3.19](https://link.springer.com/article/10.1007/s13348-016-0183-1). The constant of the unit and linear part of the substitution already transform that homogeneous generator into the leading form \(F\) of the resulting generator. Absorbing them into \(F\) therefore gives exactly the \(U\)-orbit of \(F\). In particular \(\mathcal C_{n,d}\) is the image of the irreducible space \(U\times(P_d-\{0\})\), and its projection to the top part has all fibers equal to the respective \(U\)-orbits. Over a nonempty open set the dimension is the sum in (2), and the inverse image of that open is dense in the image. Adding \(B_d\) for the varying top and subtracting from \(\sum_{m=0}^d B_m\) proves (1).

For the graph statement fix \(F\); split each homogeneous part of \(\mathfrak u\) as the kernel of its block map plus a linear complement \(E_j\). Write \(I_j\subset P_{d-j}\) for the image of that block, and choose a linear projection of \(P_{d-j}\) onto \(I_j\). Apply the ordered product of exponentials \(\exp(D_1)\cdots\exp(D_d)\) with \(D_j\in E_j\) to \(F\). In degree \(d-j\) the result is \(F\circ D_j\) plus a polynomial in \(D_1,\ldots,D_{j-1}\), since any other product contributing to this degree has total increase \(j\). Project onto the \(I_j\)'s: the resulting map \(\prod_j E_j\to\bigoplus_j I_j\) is a polynomial triangular isomorphism (invert each block linear map and recursively subtract the earlier terms). Its corresponding graph in \(F+P_{<d}\) is closed and lies in the orbit, with the full orbit dimension proved above. Since the orbit closure is irreducible, this graph equals the closure, hence equals the orbit itself. This graph argument works for each \(F\) in the indicated characteristic, with its actual block ranks even if they are nongeneric.

For example, for binary forms the codimension is \(\sum_{r\ge1}(d-3-3r)_+\), since \(B_m=m+1\). For fixed \(n\ge2\) and \(d\to\infty\), (1) is \(d^n(1-\rho_n^{n-1})/n!+O_n(d^{n-1})\), with \(\rho_n=n^{1/(n-1)}/(1+n^{1/(n-1)})\). Indeed, replace the two binomials by their leading degree-\((n-1)\) terms uniformly, and take a Riemann sum. The positive part is the interval \(m/d>\rho_n\); integrating and using \(\rho_n^{n-1}=n(1-\rho_n)^{n-1}\) gives the coefficient.
