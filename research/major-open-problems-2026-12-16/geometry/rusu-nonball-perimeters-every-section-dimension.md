# Exact ball perimeters for nonballs in every central section dimension

Research draft, 18 December 2026. Same package as the literal Rusu Problem 8 solution for hyperplanes. For each fixed section dimension we construct a body; no body is asserted to match several section dimensions simultaneously.

[Rusu's 2008 Problem 8, p. 5](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=13) asks for a nonball convex body with every central plane perimeter \(2\pi\) in \(\mathbb R^3\). The hyperplane construction in [the companion proof](rusu-nonball-exact-central-section-perimeters.md) allows all small odd radial components. The construction here extends exact ball data to every lower section dimension by using bodies of revolution. This differs from [Ryabogin–Yaskin Theorem 2.4](https://www.math.kent.edu/~ryabogin/RYversion4.pdf#page=4), which compares two noncongruent bodies with the same unordered antipodal radial values, and cannot take the centered ball as the comparator. The symmetric uniqueness problem in [Gardner's update, Problem 7.6](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) is again a different question.

**Theorem.** Let \(d\ge3\) and \(2\le k\le d-1\). For every sufficiently small smooth odd radial perturbation \(o\) that depends only on the axial coordinate \(x_d\), there is a positively curved smooth convex body of revolution with odd radial part \(o\) and
\[
             \mathcal H^{k-1}(\partial K\cap S)=|\mathbb S^{k-1}|
                   \qquad\text{for all }S\in\operatorname{Gr}(d,k).        \tag{1}
\]
For each such \(d,k\), non-centrally-symmetric examples of this kind with centroid zero lie arbitrarily \(C^\infty\)-close to the unit ball.

## 1. Preconditioning without assuming the full Grassmannian range

Put \(m=k-1\), \(s=m/2\). Use the normalized perimeter map \(\mathcal P\) and its derivative \(T_r\), with the same formula (2) as in the [hyperplane proof](rusu-nonball-exact-central-section-perimeters.md), now integrating on \(S\cap\mathbb S^{d-1}\) with \(\dim S=k\). The formula, its extension in the projection matrix of \(S\), and the smooth-tame forward bounds hold for this dimension without any change. Let \(Ff(S)=\int_{S\cap\mathbb S^{d-1}}f\) with probability measure.

In the rotation-Casimir Sobolev scales, \(F\) is a bounded map \(H^b(\mathbb S^{d-1})\to H^{b+s}(\operatorname{Gr}(d,k))\) for every \(b\). Its squared singular value at harmonic degree \(2j\) is
\[
           \lambda_{2j}=\frac{(1/2)_j((d-k)/2)_j}
                              {((d-1)/2)_j(k/2)_j}
                       \asymp(1+j)^{-m}.
\]
This is the zonal Funk–Hecke calculation in [the symmetric local uniqueness proof, §2](gardner-central-section-perimeters-generic-local-uniqueness.md). To fix the pseudoinverse unambiguously, choose an orthonormal basis \(Y_{2j,a}\) of the even source harmonics. Then \(\Psi_{2j,a}=F Y_{2j,a}/\sqrt{\lambda_{2j}}\) is an orthonormal system in the target and has the same Casimir eigenvalue \(2j(2j+d-2)\). Define \(F^\dagger\Psi_{2j,a}=Y_{2j,a}/\sqrt{\lambda_{2j}}\) and zero on the orthogonal complement of these images in each Casimir eigenspace. It is \(O(d)\)-equivariant, bounded \(H^{b+s}\to H^b_{\rm even}\) for every real \(b\), and a left inverse of \(F\) on even functions. When \(k<d-1\) it need not be injective on the full Grassmannian.

Write \(r=1+e+o\) with \(e\) even and \(o\) odd, and use
\[
             \Phi_k(e,o)=(F^\dagger[\mathcal P(r)-1],\,o).
\]
The entire tame inverse argument of the hyperplane proof applies to this preconditioning. In detail, in the matrix-Fourier low-norm estimate each weight term becomes \(F^\dagger b_\nu F(a_\nu\,\cdot)\) and uses only \(F^\dagger:H^s\to L^2\), \(F:L^2\to H^s\), and the polynomial \(H^s\) multiplier bound for \(b_\nu\). No right inverse property on arbitrary target data is used. Thus \(A_r=F^\dagger T_r|_{\rm even}\) is uniformly invertible on \(L^2_{\rm even}\) for \(r\) close to \(1\) in \(C^2\), since \(A_1=mI\). The rotation-commutator and difference-quotient bootstrap apply because \(F^\dagger\) is rotation equivariant. In particular their estimate (6) holds with this \(A_r\), giving continuity and tameness of the family of smooth inverses. The triangular derivative of \(\Phi_k\) has a smooth tame inverse throughout a neighborhood. By the same Hamilton inverse theorem, \(\Phi_k\) is a smooth tame local diffeomorphism on the full pair of even and odd smooth spaces.

## 2. Exact range on the axis-zonal data

Let \(G=O(d-1)\) act by fixing \(e_d\). The sphere's \(G\)-invariant functions depend only on \(x_d\). The \(G\)-orbits in \(\operatorname{Gr}(d,k)\) are classified by \(q=\|P_S e_d\|^2\in[0,1]\). Indeed, when \(0<q<1\), \(S\) is the span of a \((k-1)\)-plane \(W\subset e_d^\perp\) and the unit vector \(\sqrt q\,e_d+\sqrt{1-q}\,v\), where \(v\) is a unit vector in \(e_d^\perp\cap W^\perp\). The group is transitive on the pairs \((W,v)\); the endpoint orbits are the planes in \(e_d^\perp\) and the planes containing \(e_d\). The continuous invariant target functions are therefore continuous functions of \(q\), since the compact orbit space maps bijectively to \([0,1]\). Polynomials in \(q\) are dense in the invariant target \(L^2\) (first approximate by continuous functions and average over \(G\)).

For \(j\ge0\) one has
\[
                       F(x_d^{2j})(S)=c_{j,k}\,q^j,\qquad c_{j,k}>0.
\]
This follows because the projection of \(e_d\) onto \(S\) has length \(\sqrt q\), and its inner product with a uniform point on \(S\cap\mathbb S^{d-1}\) has that scale times the first spherical coordinate in \(\mathbb R^k\). In particular every polynomial in \(q\) is an even zonal image. Equivalently, the single normalized zonal harmonic in each even degree \(2j\) is a polynomial in \(x_d^2\) of degree \(j\); its normalized image is a polynomial in \(q\) of degree \(j\). These mutually orthogonal images form a complete basis of the invariant target, by polynomial density. With the Casimir eigenvalues and singular values of §1 this also gives the exact invariant range \(F:H^b_{\rm even,G}\to H^{b+s}_G\) at every Sobolev order. In particular \(F^\dagger u=0\) for an invariant smooth \(u\) implies \(u=0\).

Now choose \(o\) smooth, odd and \(G\)-invariant, sufficiently small. The local inverse of \(\Phi_k\) at \((0,o)\) gives \(r=1+e(o)+o\). Equivariance and local uniqueness imply that \(r\) is \(G\)-invariant: choose the solution small enough to be in an \(O(d)\)-invariant Sobolev-norm neighborhood contained in the local uniqueness domain; then each of its \(G\) images is in that domain and solves the same equation. Thus \(\mathcal P(r)-1\) is \(G\)-invariant. Its pseudoinverse is zero, so it vanishes by the preceding range argument. This proves (1). Sufficiently small \(C^2\) radial perturbations of the ball are positive and positively curved convex, as in the hyperplane proof.

## 3. Centering without restoring central symmetry

The centroid vector is a positive scalar multiple of \(\int_{\mathbb S^{d-1}} x\,r(x)^{d+1}\,d\sigma(x)\); it has only an axial component for a body of revolution. Let \(t=x_d\) and prescribe the odd part \(o_{\varepsilon,c}(t)=\varepsilon(t^3-3t/(d+2))+c t\). The corresponding radial function is smooth in \((\varepsilon,c)\), and its differential at zero equals the prescribed odd differential: the forward operator at a ball kills odd variations, so the adjusted even part has differential zero. For normalized sphere measure, \(\int t^2=1/d\) and \(\int t^4=3/(d(d+2))\); hence the derivative of the unnormalized axial centroid in \(c\) at zero is \((d+1)/d>0\) and its derivative in \(\varepsilon\) is zero. The ordinary implicit function theorem gives \(c=c(\varepsilon)\) with centroid zero. For \(\varepsilon\ne0\) the odd polynomial cannot vanish identically, regardless of \(c\). A centrally symmetric convex body would be symmetric about its centroid, so the resulting body is genuinely noncentrally symmetric and not a ball.
