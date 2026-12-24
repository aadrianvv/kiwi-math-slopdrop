# Reflection compression for Busemann–Hausdorff area

**Theorem.** Let \(K=-K\subset\mathbb R^n\) be a convex body with nonempty interior.
1. If \(K\) is invariant under every orthogonal transformation on a fixed subspace of codimension at most two, acting trivially on its complement, then **every** Busemann–Hausdorff area density of \(K\) extends to a norm on its exterior power. The dependence on the two remaining coordinates can be entirely anisotropic.
2. In real codimension two, this conclusion holds if \(K\) is invariant under the independent rotations/reflections on two orthogonal blocks, of any dimensions. It also holds for an arbitrary finite number of blocks when **each** block has dimension at least two, even when some or all of these dimensions are odd.

Both statements concern exact globally extendible convexity. They do not prove the conjecture for arbitrary norms, for \(\ell_\infty^5\), or for all mixtures of spherical and unrestricted one-dimensional blocks. The proof uses the same compression lemma for both statements. Primary overlap: [Vasilyev, Theorem 2](https://arxiv.org/abs/2203.17160) establishes real codimension two in complex normed spaces, hence includes the all-even block case of 2. The reduction below does not require the original real norm to have a complex structure. A targeted search did not identify this block compression criterion or the full all-area assertion in 1. Treat priority as provisional.

## 1. A reflection contracts the density in normal coordinates

Give \(\mathbb R^n\) its fixed Euclidean structure and orientation. For \(1\le k<n\), write \(m=n-k\) and, for simple normal \(m\)-vectors, set
\[
  \Phi_K(w)=\frac{\kappa_k\,|w|}{\operatorname{vol}_k(K\cap(\operatorname{span}w)^\perp)},\quad
  \Phi_K(0)=0.
\]
The Hodge star is a linear isometry on Euclidean exterior powers and sends a simple tangent \(k\)-vector to its simple normal \(m\)-vector, so norm extendibility of \(\Phi_K\) is exactly the Busemann–Hausdorff question. The top-dimensional density is already a norm on the one-dimensional space \(\Lambda^n\mathbb R^n\).

Suppose reflection \(R_h\) in \(h^\perp\), for \(\|h\|=1\), preserves \(K\), and \(\pi_h\) is orthogonal projection onto that hyperplane. Then for simple \(w\),
\[
 \Phi_K((\Lambda^m\pi_h)w)\le \Phi_K(w). \tag{1}
\]
Indeed \(\Lambda^m\pi_h=(I+\Lambda^mR_h)/2\) by the decomposition into exterior vectors with and without a factor \(h\). For nonzero \(w\), choose an \((m-1)\)-plane \(A\subset\operatorname{span}w\cap h^\perp\), and write \(w=a\wedge b\) with \(a\in\Lambda^{m-1}A\), \(|a|=1\), and \(b\in A^\perp\). When \(m=1\), take \(A=0,a=1\). Both \(w\) and its reflection share \(a\), and \(R_h\) preserves \(A^\perp\). The restriction \(b\mapsto\Phi_K(a\wedge b)\) is precisely the hyperplane Busemann volume norm in the \((k+1)\)-space \(A^\perp\) for the unit ball \(K\cap A^\perp\), via its Hodge star. Use [Busemann's hyperplane theorem](https://doi.org/10.1073/pnas.35.1.27), convexity at the midpoint, and invariance of \(\Phi_K\) under \(R_h\). This proves (1), including zero output.

If \(U^\perp\) has an orthonormal basis of such reflection directions, repeated (1) shows
\[
 \Phi_K((\Lambda^m\pi_U)w)\le\Phi_K(w)\quad\text{for all simple }w. \tag{2}
\]
Here \(\pi_U\) is projection onto \(U\); the mutually orthogonal one-direction projections commute and simply remove \(U^\perp\). Every intermediate wedge is still simple or zero.

## 2. The restricted normal density is a lower-dimensional unweighted problem

For such a \(U\), put \(W=U^\perp\), \(r=\dim U\ge m\), and \(j=r-m\). Define the fibre marginal
\[
 f_U(x)=\int_W \mathbf1_K(x+y)\,dy \quad (x\in U).
\]
Use the usual zero-dimensional convention if \(W=0\). This is an even log-concave function with bounded support and positive integral and \(f_U(0)>0\). Evenness is by \((x,y)\mapsto(-x,-y)\); log-concavity follows from Brunn–Minkowski on fibres (or Prékopa). For each \(m\)-plane \(P\subset U\), its orthogonal complement in the original space is \((P^\perp\cap U)\oplus W\), so
\[
 \operatorname{vol}_k(K\cap P^\perp)=\int_{P^\perp\cap U} f_U(x)\,dx . \tag{3}
\]
This section does not require a separate pointwise slicing approximation.

For \(j>0\), let \(L_U\subset U\) have radial function
\[
 \rho_{L_U}(\theta)^j=j\int_0^\infty t^{j-1} f_U(t\theta)\,dt .
\]
This is \(f_U(0)^{1/j}\) times Ball's body \(K_j(f_U)\), hence a symmetric full-dimensional convex body by [Ball, *Logarithmically concave functions and sections of convex sets*, Studia Math. 88 (1988), 69–84](https://doi.org/10.4064/sm-88-1-69-84). For every \(j\)-plane \(D\subset U\), polar integration gives \(\operatorname{vol}_j(L_U\cap D)=\int_D f_U\). Consequently \(\Phi_K\) on simple normal vectors in \(\Lambda^m U\) is the Hodge pullback of \((\kappa_k/\kappa_j)\) times the \(j\)-dimensional Busemann–Hausdorff density for \(L_U\). If \(j=0\), \(\Lambda^m U\) is one-dimensional and the restricted density itself is a norm. If \(j=1\) or \(j=2\), the same extension is known, respectively tautologically or by [Burago–Ivanov, Theorem 1](https://arxiv.org/abs/1204.1543). More generally apply any adequate exact smaller-dimensional result to \(L_U\).

For a family of subspaces \(U\) covering all \(m\)-planes, each satisfying (2) and admitting an extension \(N_U\) of the restricted normal density, define
\[
  N(z)=\sup_U N_U\big((\Lambda^m\pi_U)z\big).
\]
This is finite: the \(N_U\) values on the unit simple exterior basis of any orthonormal basis of \(U\) are bounded uniformly by \(\kappa_k/\operatorname{vol}_k(r_{\rm in}B_2^k)=r_{\rm in}^{-k}\), where \(K\supset r_{\rm in}B_2^n\), and there are at most \(\binom nm\) such basis vectors. All projections have exterior operator norm one. The supremum is positive at nonzero \(z\): take a simple \(w\) with \(\langle w,z\rangle\ne0\) (simple wedges span), and choose \(U\) containing \(\operatorname{span}w\). Then \((\Lambda^m\pi_U)z\ne0\). Thus \(N\) is a norm. For simple \(z\), (2) gives \(N(z)\le\Phi_K(z)\), and a subspace \(U\) containing its support gives equality.

## 3. Choosing the compression subspaces

More generally decompose \(\mathbb R^n=V_0\oplus V_1\oplus\cdots\oplus V_s\) orthogonally, and assume each full orthogonal group on \(V_i\) for \(i\ge1\) preserves \(K\) acting identically elsewhere. For each \(m\)-plane \(P\) choose
\[
 U=V_0\oplus U_1\oplus\cdots\oplus U_s,\quad
 U_i\subset V_i,\ \dim U_i=\min(m,\dim V_i),\quad
 \pi_{V_i}P\subseteq U_i .
\]
These choices cover all \(P\). The directions discarded in \(V_i\) are individual symmetries of \(K\), giving (2). The reduced slice dimension is exactly
\[
  j=\dim V_0+\sum_{i=1}^{s}\min(m,\dim V_i)-m .
\]
If \(j\le2\), all the compressed problems are covered by §2. Taking \(s=1,\dim V_0\le2\) gives statement 1 for every \(m\). Taking \(m=2,s=2,V_0=0\) gives the first assertion of statement 2. For example, statement 1 applies to the norm \(\max(\|x\|_2+|u|, |u+v|,2|v|)\) in coordinates \(V_1\oplus\mathbb R^2\), without assuming independent symmetries on the final two coordinates.

If \(m=2\), \(V_0=0\), and all \(V_i\) have dimension at least two, then every \(U_i\) is exactly two-dimensional. The marginal \(f_U\) is invariant under rotations in each \(U_i\): extend any such rotation by the identity on the discarded space and use invariance of \(K\). The same holds for \(L_U\). Equip each \(U_i\) with an orthogonal complex structure. Then \(L_U\) is invariant under the common complex scalar unit circle, making it the unit ball of a complex norm (viewed in real coordinates). Apply Vasilyev's real-codimension-two theorem in this reduced space. This proves the rest of statement 2. An example in arbitrarily high odd ambient dimensions is a product of an odd number of three-dimensional Euclidean balls. We don't assert that this original norm is a complex norm; only the compressed norm must be.

## 4. Checking the real-plane scope of the complex input

There is a useful exact clarification of the cited proof. In [Koldobsky–Paouris–Zymonopoulou, *Complex intersection bodies*, Proposition 3.5, Theorem 3.9 and Theorem 7.1](https://arxiv.org/abs/1201.0437), the definition of \(I_c(L)\) uses complex hyperplanes and its convexity is Theorem 7.1. Its equality of complementary section volumes nevertheless holds on **all real** codimension-two planes of a complex normed space. For smooth \(L\) in real dimension \(r\), set \(j=r-2\). With the Fourier convention of that paper, Theorem 3.9 and the defining radius relation give
\[
 \rho_{I_c(L)}(\xi)^2=\frac{1}{2\pi^2j}\,\widehat{\|\,\cdot\,\|_L^{-j}}(\xi),\qquad \xi\in S^{r-1}.
\]
The real spherical Fourier identity in their Proposition 3.5 applies to **any** two-plane \(P\), giving
\[
 \operatorname{vol}_j(L\cap P^\perp)
 =\frac{1}{(2\pi)^2j}
 \int_{S^{r-1}\cap P}\widehat{\|\,\cdot\,\|_L^{-j}}(\xi)\,d\xi
 =\operatorname{vol}_2(I_c(L)\cap P).
\]
The last equality is polar integration in \(P\). Approximation extends this equality to nonsmooth bodies: choose smooth complex-invariant bodies with \((1-\varepsilon)L\subset L_\varepsilon\subset(1+\varepsilon)L\). Such approximations can be obtained by convolving the support function with a smooth approximate identity on \(O(r)\) and averaging over the global rotations, with an arbitrarily small added Euclidean ball. All section volumes converge uniformly by the containments. The defining complex-hyperplane relation then gives uniform convergence of the radii of \(I_c(L_\varepsilon)\). Apply Burago–Ivanov to the convex companion \(I_c(L)\) and pull back by the Hodge star. This verifies the scope of Vasilyev's input used in §3 without substituting a complex-hyperplane statement for a real one.

The method's limitation is concrete. Reflection inequalities only remove directions which are redundant as supports of the specified normal \(m\)-plane and are individually supplied by symmetries. A generic normal two-plane in the 5-cube is contained in none of the reflecting hyperplanes \(x_i=0,\ x_i=\pm x_j\); hence these projections do not lower its supporting dimension. The Fourier complementary-body argument also cannot simply replace complex by arbitrary real convex bodies: [Yaskin, *Counterexamples to convexity of \(k\)-intersection bodies*](https://www.math.ualberta.ca/~vladyaskin/papers/k_int_bodies.pdf) rules out that blanket convexity premise. Neither barrier is a counterexample to Busemann's conjecture.
