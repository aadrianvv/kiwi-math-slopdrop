# Bounded Fourier-spectral domains have the Schiffer property

Research draft. Independent proof audit passed for the Lipschitz theorem and the arbitrary-open variational extension; final priority checking remains separate. This is a class theorem, not the general Schiffer/Pompeiu classification.

**Theorem.** Let \(d\ge2\) and let \(\Omega\subset\mathbb R^d\) be a nonempty bounded Lipschitz open set whose \(L^2(\Omega)\) admits an orthonormal basis of exponentials. No nonzero weak Neumann eigenfunction of positive eigenvalue is constant on the entire boundary. Concretely, there is no nonzero \(u\in H^1(\Omega)\) with constant Sobolev trace \(c\) and
\[
  \int_\Omega \nabla u\cdot\overline{\nabla \phi}
       =\lambda\int_\Omega u\,\overline\phi
        \qquad(\phi\in H^1(\Omega)),\qquad \lambda>0.                    \tag{1}
\]
Connectedness of the exterior is not required for this Schiffer conclusion. When the exterior is connected, the usual Lipschitz-domain Schiffer/Pompeiu equivalence gives the Pompeiu property as well (see §4).

## 1. Fourier spectrality turns any candidate into a periodic finite-wave function

Assume a solution to (1). We can choose a nonzero real solution by taking a real or imaginary part. Since the trace is \(c\), \(v=u-c\in H_0^1(\Omega)\). Extend \(v\) by zero to \(\mathbb R^d\), still denoting it by \(v\). Inserting restrictions of global compactly supported smooth tests in (1), and using that the gradient of the zero extension is the zero extension of the gradient, gives
\[
       (-\Delta-\lambda)v=\lambda c\,\mathbf 1_\Omega
                 \quad\text{in distributions on }\mathbb R^d .
\]
Thus, with \(\widehat v(\xi)=\int e^{-2\pi i x\cdot \xi}v(x)\,dx\),
\[
      (4\pi^2|\xi|^2-\lambda)\widehat v(\xi)
                 =\lambda c\,\widehat{\mathbf 1_\Omega}(\xi).          \tag{2}
\]
If \(c=0\) the continuous Fourier transform of the compactly supported \(L^1\) function \(v\) vanishes off one sphere and hence everywhere, a contradiction. So \(c\ne0\).

Let \(\Lambda\) be a spectrum of \(\Omega\); distinct spectrum points have a uniformly positive separation, because orthogonality makes their differences zeros of \(\widehat{\mathbf 1_\Omega}\), which is continuous and nonzero near zero. For any \(\gamma\in\Lambda\), \(\Lambda-\gamma\) is a spectrum containing zero. Its nonzero frequencies satisfy \(\widehat{\mathbf 1_\Omega}(\xi)=0\), by orthogonality to the constant. At a nonzero frequency the coefficient of \(u\) is therefore proportional to \(\widehat v(\xi)\), and (2) forces it to vanish unless
\[
                |\xi|=\sqrt\lambda/(2\pi).
\]
The coefficient of \(u\) at zero vanishes by testing (1) with 1. There are finitely many spectrum points on the fixed sphere. Consequently the orthogonal expansion in **each** \(\Lambda-\gamma\) expresses \(u\) as a finite sum of exponentials on that sphere.

Two finite exponential sums agreeing a.e. on a nonempty open set agree everywhere by real analyticity and have identical frequencies and coefficients. For the latter assertion, restrict to a line whose direction has distinct scalar products with the finitely many frequencies and use the Vandermonde independence of distinct one-variable exponentials. Let \(D\) be the resulting fixed nonempty support, and \(U\) the real analytic extension of \(u\) to \(\mathbb R^d\). Reality implies \(-D=D\). Since \(D\subseteq\Lambda-\gamma\) for every \(\gamma\in\Lambda\), each \(d_0\in D\) is a **period** of the whole spectrum: \(\Lambda+d_0\subseteq\Lambda\), and the reverse inclusion uses \(-d_0\). The additive group \(H=\mathbb ZD\) is therefore a discrete subgroup of \(\mathbb R^d\), because a fixed translate of \(H\) sits in the uniformly separated \(\Lambda\). In particular it is a lattice in its real span. This argument obtains the lattice from the candidate eigenfunction; no periodicity of \(\Lambda\) is an input.

This span must be all of \(\mathbb R^d\). Since \(U=u\) a.e. in \(\Omega\), its boundary trace is \(c\), and therefore \(U=c\) at every boundary point: the trace of the smooth \(U\) agrees with restriction and surface measure on a Lipschitz graph has full support. If \(H\) lay in a proper linear subspace, \(U\) would be constant along any line in an orthogonal direction. From every \(x\in\Omega\) such a line reaches \(\partial\Omega\) by boundedness (take an endpoint of the component of its intersection with \(\Omega\)); hence \(U(x)=c\), impossible for the nonzero positive-eigenvalue function. Choose a full lattice basis \(h_1,\ldots,h_d\) of \(H\).

## 2. A Fourier shell yields a squarefree Laurent polynomial

Use the full-rank exponential coordinates
\[
        z_j=e^{2\pi i h_j\cdot x},\quad j=1,\ldots,d .
\]
Then \(U-c=F(z)\), where \(F\) is a Laurent polynomial over \(\mathbb C\). Every nonconstant exponent \(n\in\mathbb Z^d\) in its support is mapped by \(B:n\mapsto\sum_j n_j h_j\) to the same Euclidean sphere, \(B\) invertible. The nonconstant support is centrally symmetric and spans \(\mathbb R^d\) because it generates \(H\). Thus the constant exponent 0 lies in the interior of the full-dimensional Newton polytope of \(F\).

**Squarefree shell lemma.** Any Laurent polynomial with these support properties is squarefree in the Laurent ring when \(d\ge2\). Indeed, each proper exposed Newton edge has only its endpoint support exponents: the open segment between distinct points on an ellipsoid is strictly inside the ellipsoid, and the zero exponent is not on a proper face. The face polynomial on such an edge is therefore a binomial, squarefree in the Laurent ring. To see the last statement, divide by a monomial and apply an integer unimodular coordinate change taking the primitive direction of the exponent difference to one coordinate axis. What remains is \(\alpha+\beta z_1^m\) with \(\alpha\beta\ne0\), \(m\ge1\), which has only simple roots on \(\mathbb C^\times\).

Suppose now \(F=R^2 S\) with \(R\) a nonunit Laurent polynomial. Its Newton polytope has an edge \(E\) (use the whole segment as the edge if its dimension is one). The directions exposing exactly \(E\) form the relative interior of its \((d-1)\)-dimensional normal cone. In this cone choose a nonzero direction avoiding directions exposing a face of dimension at least two of \(\operatorname{Newt}(S)\), and avoiding directions exposing an edge of \(\operatorname{Newt}(S)\) not parallel to \(E\). This is possible: the first excluded set is in a finite union of cones of dimension at most \(d-2\), and each second exclusion lies in the intersection of two distinct edge-orthogonal hyperplanes. By the Newton Minkowski-sum rule and multiplicativity of face polynomials, the corresponding proper face of \(F\) is an edge with face polynomial \(R_E^2 S_{\rm face}\). Here \(R_E\) is nonmonomial. This contradicts squarefreeness of the edge binomial. The lemma follows.

## 3. The Neumann data give a forbidden singular hypersurface

Because \(U=c\) everywhere on the Lipschitz boundary, tangent derivatives vanish at almost every differentiability point of its local boundary graphs. The Green identity on a bounded Lipschitz set, applied to this smooth \(U\) and (1), also gives \(\partial_\nu U=0\) almost everywhere: restrictions of smooth global tests are dense among continuous boundary functions, for example by polynomial approximation on the compact boundary, so the boundary flux pairing identifies the integrable normal derivative as zero. Tangential and normal derivatives together give \(\nabla U=0\) almost everywhere on the boundary, and hence everywhere by continuity and full support of boundary surface measure.

At a boundary point \(p\),
\[
                  \Delta U(p)=-\lambda U(p)=-\lambda c\ne0 .
\]
Here the entire finite-wave sum solves the Helmholtz equation everywhere. Some diagonal second derivative \(\partial_{jj}U(p)\) is nonzero. The real analytic zero set \(\partial_j U=0\) is therefore a regular hypersurface near \(p\), by the implicit function theorem. It contains the local Lipschitz boundary patch. The inclusion of that patch in the analytic hypersurface identifies the boundary with an open subset there by invariance of domain (each is a topological \((d-1)\)-manifold locally). In particular \(U-c\) and all first derivatives vanish on a relatively open real analytic patch.

Complexify using the holomorphic implicit function theorem for \(\partial_j U\) at \(p\). Its local complex zero set is a graph in \(d-1\) complex variables. The holomorphic \(U-c\) and every first derivative vanish on that whole complex graph, since their graph restrictions vanish on an open set of real parameters; the identity theorem can be applied successively in the \(d-1\) coordinates. The map \(x\mapsto (e^{2\pi i h_j\cdot x})_j\) is locally biholomorphic in complex coordinates because the \(h_j\) form a full real basis and all exponentials are nonzero. It therefore takes the complex graph to a complex hypersurface patch where \(F\) and all its Laurent-coordinate derivatives vanish (the change-of-coordinates Jacobian is invertible). This is impossible for a squarefree Laurent polynomial: its singular set in the complex torus has complex codimension at least two. To see this, factor into distinct irreducibles. A singular point on just one irreducible component is singular on that component, whose characteristic-zero singular set is proper since a nonconstant irreducible has a partial derivative not divisible by it (clear unit monomials if needed). Intersections of distinct irreducible hypersurfaces likewise have codimension at least two. A complex hypersurface patch cannot lie in that finite union. The contradiction proves the theorem.

## 4. Pompeiu corollary, prior and limits

For bounded Lipschitz domains with connected exterior, the classical equivalent formulation of the Pompeiu property is absence of nonzero positive-eigenvalue Neumann solutions with constant boundary trace. See [R. Dalmasso, *A note on the Schiffer conjecture*, Hokkaido Math. J. 28 (1999), p.374](https://www.math.sci.hokudai.ac.jp/hmj/page/28-2/pdf/HMJ_28_2_1999_373-383.pdf), stating the Lipschitz/connected-exterior equivalence and attributing it to Williams. The foundational references are [Brown–Schreiber–Taylor, *Spectral synthesis and the Pompeiu problem*](https://www.numdam.org/item/AIF_1973__23_3_125_0/), and [Williams, *A partial solution of the Pompeiu problem*](https://doi.org/10.1007/BF01360881). For this corollary, the direction needed is that failure of the Pompeiu property supplies such a solution. We make **no** general equivalence claim for domains with holes or arbitrary nonsmooth open sets.

The theorem relates two classical structures, Schiffer's overdetermined Laplacian boundary condition and [Fuglede spectrality](https://doi.org/10.1016/0022-1236(74)90072-X). Known Pompeiu results for polytopes/nonanalytic boundaries, and discrete versions of Fuglede/Pompeiu, are not claimed here. The proposed new mechanism is spectrality forcing a periodic shell polynomial, followed by its squarefree obstruction. Targeted searches on “spectral sets/domains have the Pompeiu property”, Schiffer eigenfunctions with finite plane-wave expansions, and spectral/Pompeiu joint literature did not reveal the exact continuous-domain theorem. Final priority remains provisional. Recent proposed counterexamples to the unrestricted classification do not affect this statement: it imposes Fourier spectrality. No converse relating the properties is asserted.

## 5. Variational addendum: no boundary regularity is needed for weak Schiffer

**Stronger statement (Schiffer only).** Let \(d\ge2\) and let \(\Omega\subset\mathbb R^d\) be any nonempty bounded **open** Fourier-spectral set. For \(\lambda>0\), no nonzero \(u\in H^1(\Omega)\) satisfies (1) with a real or complex constant \(c\) such that \(u-c\in H_0^1(\Omega)\). This latter condition is the definition of the constant boundary datum here; it does not assert existence of a Sobolev trace on the topological boundary. No Pompeiu equivalence for arbitrary open sets is claimed.

The entire zero-extension and Fourier-shell argument of §1 is valid without trace regularity, including the reduction to real \(u,c\ne0\), the common support \(D\) and the discreteness of its generated period group \(H\). To show full rank without boundary exits, use the identity \(\nabla v=\mathbf 1_\Omega\nabla U\) a.e. for the \(H^1\) zero extension \(v\). In any direction perpendicular to \(\operatorname{span}_\mathbb R H\), this gradient is zero. A compactly supported \(H^1(\mathbb R^d)\) function with zero derivative in a nonzero direction is zero: its continuous Fourier transform vanishes off the perpendicular frequency hyperplane, hence everywhere. As \(v\ne0\), the period group has full rank. The squarefree shell lemma of §2 applies exactly as before.

Write \(g=U-c\), \(\chi=\mathbf 1_\Omega\), with \(v=g\chi\) a.e. Differentiating this identity and using \(\nabla v=\chi\nabla g\), and then taking the divergence of that gradient identity, give
\[
                        g\,D\chi=0,\qquad
                        \nabla g\cdot D\chi=0
                  \quad\text{in distributions}.                        \tag{6}
\]
For the second identity, \(\Delta g=-\lambda(g+c)\) and the zero-extension equation give \(\Delta v=\chi\Delta g\). Products with \(g\) and its derivatives in these formulas are ordinary multiplication of a distribution by a smooth function; no finite perimeter assumption is needed.

Away from \(g=0\) the first part of (6) makes \(\chi\) locally constant a.e. At a regular nodal point \(g=0,\ \nabla g\ne0\), flatten the smooth zero set in a small coordinate box. The two sides of the box are connected, and \(\chi\) has an a.e. constant on each of them by the preceding observation. If these side constants differed, the distributional derivative in the box would be their jump times the unit normal \(\nabla g/|\nabla g|\) times surface measure on the interface. Pairing with \(\nabla g\) gives the jump times \(|\nabla g|\) times surface measure, contrary to (6). Thus \(D\chi=0\) in a neighborhood of each regular nodal point also.

It remains to show that \(S=\{g=0,\nabla g=0\}\) does not disconnect \(\mathbb R^d\). On the unit real torus of the period-lattice coordinates from §2, \(S\) is represented by a compact semialgebraic subset: write \(z_j=u_j+iv_j\) with \(u_j^2+v_j^2=1\), so negative Laurent powers are implemented by \(z_j^{-1}=u_j-iv_j\); take real and imaginary parts of the polynomial equations for \(F\) and its derivatives. Use a standard real-analytic semialgebraic stratification. Every stratum has real dimension at most \(d-2\). Otherwise a real-analytic stratum of dimension at least \(d-1\), written in the local real logarithmic torus coordinates, has an analytic parametrization of real rank at least \(d-1\). Its extension to complex parameters has the same complex rank locally, since the rank minor in real coordinates is nonzero and the torus exponential chart is locally biholomorphic. The equations \(F=\partial F=0\) then hold on a complex submanifold of dimension at least \(d-1\) by the identity theorem, impossible for the squarefree \(F\) by the codimension argument in §3.

Lifting the finite stratification locally to \(\mathbb R^d\) shows that \(S\) is a countable union of smooth strata of dimensions at most \(d-2\) (or of their countably many charts). The complement is path connected: for any two points \(x,y\notin S\), choose an intermediate point \(z\) outside the cones \(\{x+t(s-x):s\in S,\ t\ge1\}\) and \(\{y+t(s-y):s\in S,\ t\ge1\}\). Each cone has zero \(d\)-dimensional measure, being covered by countably many locally Lipschitz images of strata charts times bounded intervals, of dimension at most \(d-1\). Neither segment of the polygonal path \(x,z,y\) meets \(S\). Since \(D\chi=0\) locally throughout this connected open complement, \(\chi\) is constant a.e. there. The set \(S\) has measure zero, and this is impossible for the indicator of a nonempty bounded open set. This proves the addendum without referring to a topological boundary or a nonsmooth Pompeiu identification.


**Unrestricted rigidity is a different question.** [Colbrook–Stepaniants, arXiv:2608.01579](https://arxiv.org/abs/2608.01579) report analytic planar counterexamples to unrestricted Schiffer and Pompeiu rigidity; [Guo, arXiv:2609.35419v3](https://arxiv.org/abs/2609.35419v3) reports convex counterexamples in dimensions 2–18, 20 and 21. Their statements are not restricted to Fourier-spectral domains. The theorem here establishes the positive result under Fourier spectrality; it is not presented as progress toward unrestricted rigidity.
