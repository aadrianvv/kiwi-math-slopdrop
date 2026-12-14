# Homothetic convex floating bodies in every dimension \(n\ge3\): smooth nonsymmetric counterexamples

Research draft. Proposed proof, pending independent review.

## 1. Problem and result

For a convex body \(K\subset\mathbb R^n\) and \(0<\delta<|K|/2\), let \(K_\delta\) be the intersection of all closed halfspaces whose omitted part of \(K\) has volume at most \(\delta\). We use the **absolute cap volume** \(\delta\); the corresponding relative density is \(\delta/|K|\). The question is whether homothety with one such convex floating body forces \(K\) to be an ellipsoid.

The problem goes back to [Schütt and Werner, *Homothetic floating bodies* (1994)](https://doi.org/10.1007/BF01264033); for the single-cut formulation and centering convention see [Werner and Ye, pp. 1–4](https://arxiv.org/pdf/0911.0642). Their small-cut result has a threshold depending on the body. [Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin, *Two results on the homothety conjecture for convex bodies of flotation on the plane*, Theorem 1.2](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2) already give nonsymmetric **planar** counterexamples with relative densities tending to \(1/2\) and scales tending to zero. The [analytic bodies of revolution in Hexagon 2610.00629](https://hexagonmath.org/2610.00629v1) concern Ulam's floating-in-equilibrium problem, a different condition from homothety of a convex floating body. We follow the planar paper's idea of bifurcating from a ball; here the new issue is the higher-dimensional harmonic spectrum, including the affine kernel and multiplicities. We also use a support-function formulation with ordinary Banach-space differentiability.

**Theorem.** For each fixed \(n\ge3\) there are infinitely many pairwise affinely inequivalent \(C^\infty\) convex bodies \(K_j\) of positive principal curvatures, with centroid zero and without central symmetry, for which
\[
 (K_j)_{\delta_j}=c_jK_j,\qquad
 0<\delta_j<|K_j|/2,\qquad c_j>0.
\]
The support functions tend to \(1\) in \(C^\infty\), while \(c_j\to0\) and \(\delta_j/|K_j|\to1/2\).

This does not refute a version restricted to centrally symmetric bodies, and does not assert different densities for the same body. We first give a finite single-resonance construction (§§2–6); §7 proves the accumulation assertion.

## 2. A differentiable cap equation

Write \(S=S^{n-1}\), with ordinary surface measure \(d\sigma\), and let \(\Pi\) subtract the spherical average. For \(h\) in a small \(C^2(S)\) neighborhood of 1, the homogeneous extension is a support function, since \(h>0\) and \(\nabla^2_S h+h I>0\). Let \(K_h\) and \(\rho_h\) be its body and radial function. For \(u\in S\) put
\[
  V_h(u,s)=|K_h\cap\{x:x\cdot u\ge s\}|,\qquad
  \mathcal F(h,c)=\Pi\big[V_h(u,c h(u))\big].
\]
We work on compact parameter intervals inside \(0<c<1\). Neighborhoods may depend on that interval; uniform differentiability as \(c\to0\) is not needed.

If \(\mathcal F=0\), all these tangent cuts have the same volume \(\delta\). This volume is positive, and less than \(|K_h|/2\) for \(h\) close enough to 1 on the fixed interval, by comparison with the ball. The cut volume decreases strictly with height through the interior of the body. Thus in each direction the sharp retained halfspace has height \(c h(u)\); their intersection is exactly \(c K_h\).

**Regularity lemma.** Near the trivial solutions \((1,c)\), the map \(\mathcal F:C^r(S)\times\mathbb R\to C^r(S)\) is \(C^1\), for every integer \(r\ge2\). Also every \(C^2\) solution sufficiently close to the ball on the given interval is \(C^\infty\).

Here are details to avoid a differentiability loss from interchanging support and radial functions. The inverse Gauss parametrization and its spherical projection are
\[
        X_h(v)=h(v)v+\nabla_S h(v),\qquad T_h(v)=X_h(v)/|X_h(v)|.
\]
The latter is a \(C^{r-1}\) diffeomorphism for \(h\) near 1; write \(N_h=T_h^{-1}\). Inversion is continuous in \(C^{r-1}\) here by the inverse function theorem and the differentiated inverse identities. The formulas
\[
 \rho_h(w)=\frac{h(N_h(w))}{w\cdot N_h(w)},\qquad
 \nabla_S \rho_h(w)=\rho_h(w)\left(w-\frac{N_h(w)}{w\cdot N_h(w)}\right)
\]
show continuity of \(h\mapsto\rho_h\) in \(C^r\), the gradient formula following from the normal to the radial graph. The directional derivative at fixed \(w\) is
\[
 B_{h,\phi}(w)=\frac{\phi(N_h(w))}{w\cdot N_h(w)}.
\]
Indeed \(\rho_h(w)\) is the minimum of \(h(v)/(w\cdot v)\) over positive denominators, with unique minimizer \(N_h(w)\), so the formula follows by squeezing with the two minimizing normals. It depends continuously on \(h\) in operator norm from \(C^r\) to \(C^{r-1}\): differentiating the composition uses derivatives of \(\phi\) only through order \(r-1\), which are uniformly Lipschitz in local charts for \(\|\phi\|_{C^r}\le1\). We have not assumed a \(C^r\)-valued derivative of \(\rho_h\).

Let \(s\) vary in a slightly larger compact interval inside \((0,1)\) and set \(D_h(u,s)=\{w:\rho_h(w)(u\cdot w)\ge s\}\). Polar integration yields
\[
 V_h(u,s)=\frac1n\int_{D_h(u,s)}
   \left[\rho_h(w)^n-\frac{s^n}{(u\cdot w)^n}\right]d\sigma(w).
\]
The integrand vanishes at the moving edge. The first derivatives with respect to \(h\) at fixed \(s\), and to \(s\), respectively, are
\[
 \int_{D_h(u,s)}\rho_h(w)^{n-1} B_{h,\phi}(w)\,d\sigma(w),
 \qquad -\int_{D_h(u,s)}\frac{s^{n-1}}{(u\cdot w)^n}\,d\sigma(w).        \tag{1}
\]
These pointwise derivatives also follow by dominated convergence, using that the edge has zero measure and the denominators in the caps stay bounded away from zero.

To check the Banach norms, the edge is uniformly transverse in \(w\), by \(C^1\) proximity to the sphere. Locally in fixed charts, using a fixed partition of unity, one integrates over \(w\)-boxes with one variable bounded on one side by a graph of class \(C^r\) in the other variables and the parameters \((u,s)\), continuously depending on \(h\) in this norm by implicit differentiation. Charts away from the edge have fixed membership. These descriptions can also be used with \(s=c h(u)\) substituted first. For the first integral of (1) the weight is independent of \(u,s\). Parameter derivatives of positive order hit a moving endpoint first; through order \(r\) this uses at most \(r-1\) spatial derivatives of the weight, including the fixed chart density. The resulting derivatives are continuous in operator norm in \(\phi\): when an endpoint moves, derivatives of \(\phi\) through order \(r-1\) have the uniform Lipschitz bound above, and the remaining coefficients, including derivatives of \(N_h\), converge uniformly to continuous functions. The second integral has a smooth weight in all variables on these charts. This proves continuity of both formulas in \(C^r\), with operator norm for the first. After substitution, the latter integral is multiplied by \(c\phi(u)+\dot c\,h(u)\) in the total derivative. Integrating these continuous derivatives along parameter line segments proves Fréchet \(C^1\) regularity by the pointwise fundamental theorem of calculus.

Finally, for fixed \(h\in C^r\), \(V_h\) itself is \(C^{r+1}\) in \((u,s)\): all first derivatives in these variables integrate smooth weights over the moving domain as in the second formula of (1). At a constant-volume solution \(\partial_s V_h<0\), so the implicit equation for \(s=c h(u)\) yields \(h\in C^{r+1}\). The geometry needed here is only transversality, already secured by \(C^2\) proximity; higher norms need not be small. Iteration proves smoothness.

## 3. Linearization and invariant harmonics

At \(h=1\), on mean-zero perturbations, (1) gives
\[
 L_c\phi=D_h\mathcal F(1,c)[\phi]
 =\int_{u\cdot w\ge c}\phi(w)\,d\sigma(w)-c A(c)\phi(u),
 \qquad A(c)=\kappa_{n-1}(1-c^2)^{(n-1)/2},                           \tag{2}
\]
where \(\kappa_{n-1}\) is unit ball volume in dimension \(n-1\). This integral operator before the identity term is compact in \(C^r\): a fixed smooth moving edge gains one derivative on \(C^r\) inputs by the chart argument above. It is self-adjoint on \(L^2\) by kernel symmetry.

Write \(P_j^{(d)}\) for the zonal spherical harmonic polynomial of degree \(j\) in ambient dimension \(d\), normalized at 1. The eigenvalue of \(L_c\) on degree \(m\ge1\) is
\[
                  A(c)\big(P_{m-1}^{(n+2)}(c)-c\big).                \tag{3}
\]
Indeed averaging a degree \(m\) harmonic over rotations fixing \(u\) gives its value at \(u\) times \(P_m^{(n)}(u\cdot w)\). The spherical harmonic equation becomes
\[
 (1-t^2)P''-(n-1)tP'+m(m+n-2)P=0 .
\]
Its derivative shows \(P'=(m(m+n-2)/(n-1))P_{m-1}^{(n+2)}\), including the normalization from the equation at 1. Integrating the divergence form of the equation on \([c,1]\) with weight \((1-t^2)^{(n-3)/2}\), and using \(|S^{n-2}|=(n-1)\kappa_{n-1}\), gives (3). In particular degree two lies in the kernel for every \(c\).

Identify \(\mathbb R^n\) isometrically with \(V=\{\sum_{i=1}^{n+1}x_i=0\}\subset\mathbb R^{n+1}\) and impose invariance under the coordinate permutations \(G=S_{n+1}\). Write \(X_r\) for the real mean-zero invariant \(C^r(S)\) space. The equation with \(h=1+f\) maps \(X_r\) to \(X_r\) by equivariance and subtraction of the mean. If \(d_m\) is the dimension of invariant degree \(m\) spherical harmonics, then
\[
               \sum_{m\ge0}d_m z^m=\prod_{i=3}^{n+1}(1-z^i)^{-1}.   \tag{4}
\]
Indeed invariant polynomials on \(V\) are the symmetric polynomial ring modulo the first elementary symmetric polynomial: lift by orthogonal projection onto \(V\), and use that the ideal of the hyperplane is generated by that linear form. The remaining elementary symmetric generators have degrees \(2,\ldots,n+1\). Orthogonal harmonic decomposition of homogeneous polynomials into harmonics plus \(|x|^2\) times lower degree polynomials is equivariant and cancels the degree-two factor. Thus \(d_1=d_2=0\), \(d_5=1\) for \(n\ge4\), and \(d_9=1\) for \(n=3\). This last multiplicity counts only \(9=3+3+3\) using parts 3 and 4.

## 4. A crossing criterion and actual solutions

Put \(P_j=P_j^{(n+2)}\). Suppose \(k\) is a multiple of four, \(d_{k+1}\) is odd, and an interval \(I=[c_-,c_+]\subset(0,1)\) satisfies:
* \(P_k(c)-c\) is positive at \(c_-\) and negative at \(c_+\);
* \(P_j(c)-c\ne0\) throughout \(I\) for every \(j\ne k\) with \(d_{j+1}\ne0\).

We show there are nontrivial solutions arbitrarily \(C^r\)-close to 1 with \(c\in I\), for each fixed integer \(r\ge2\). Let \(E\) be the invariant harmonic space of degree \(k+1\), \(P_E\) its \(L^2\)-orthogonal projection, and \(Y=\ker P_E\) in \(X_r\). These are bounded projection and closed complementary subspace since \(E\) is finite-dimensional and smooth. For \(c\in I\), \(L_c:Y\to Y\) is invertible: its kernel is zero by (3), completeness of spherical harmonics and the second condition. It is a compact perturbation of a nonzero scalar identity by (2), so the Fredholm alternative gives the assertion. The inverses are uniformly bounded by continuity in operator norm and compactness of \(I\).

Solve
\[
       (I_{\rm op}-P_E)\mathcal F(1+x+y,c)=0,\qquad x\in E,\quad y\in Y,
\]
by the implicit function theorem at \((0,0,c)\). The solution \(y=y(x,c)\) is defined for all small \(x\) uniformly on the interval, is continuous jointly and \(C^1\) in \(x\), and \(y(0,c)=0,\ D_x y(0,c)=0\). Here \(I_{\rm op}\) is the identity operator; the vanishing derivative follows since \(L_c E\subset E\). For the uniform version, subtract the equation multiplied by the complementary inverse from \(y\); on a fixed sufficiently small ball in \(Y\) this is a contraction of ratio at most \(1/2\), uniformly for \(c\in I\) and small \(x\), by §2 and compactness. The value at zero is small enough for it to preserve that ball.

The remaining map into \(E\) is continuous and at the endpoints satisfies
\[
  P_E\mathcal F(1+x+y(x,c),c)
           = A(c)(P_k(c)-c)x+o(\|x\|).
\]
On the boundary of any sufficiently small ball in \(E\) about zero, the two endpoint maps therefore have Brouwer degrees \(1\) and \((-1)^{d_{k+1}}=-1\) at zero. If there were no zero on this boundary as \(c\) varied, homotopy invariance would give equal degrees. This produces a zero with \(x\ne0\) at **every** sufficiently small prescribed radius. For dimension one this is just the intermediate value argument. The reduced solution solves the full equation and is smooth by §2.

Every such \(K_h\) has centroid zero since \(G\) has no nonzero fixed vectors on \(V\). It cannot be centrally symmetric: any center would be the centroid, whereas \(h\) has nonzero projection \(x\) in the odd degree \(k+1\). In particular it is not an ellipsoid.

## 5. Spectral estimates

Let \(Z\) be the first coordinate of a uniform point on the unit sphere in \(\mathbb R^{n+1}\), and write \(a_j=\mathbb E Z^j\) for **even** \(j\). Then
\[
 \begin{split}
 P_j(c)&=\mathbb E\big(c+i\sqrt{1-c^2}\,Z\big)^j,\\
 a_0&=1,\qquad a_{j+2}=\frac{j+1}{j+n+1}a_j .
 \end{split}                                                       \tag{5}
\]
For the first identity, average the harmonic homogeneous polynomial \((x_1+i x_2)^j\) in \(\mathbb R^{n+2}\) over rotations fixing the first axis and evaluate on the unit sphere. The moment recurrence follows by beta integration with density proportional to \((1-z^2)^{(n-2)/2}\).

For even \(j\ge2\), expand (5) in even powers of \(c\) starting with \((-1)^{j/2}(1-c^2)^{j/2}a_j\). Terms alternate; the absolute ratio of term \(\ell+1\) to term \(\ell\), starting at \(\ell=0\), is
\[
 \frac{(j-2\ell)(j+n-1-2\ell)}{(2\ell+1)(2\ell+2)}
                         \frac{c^2}{1-c^2}.
\]
If the first ratio is less than 1, the sign is \((-1)^{j/2}\) and
\[
 a_j(1-c^2)^{j/2}
 \left(1-\frac{j(j+n-1)c^2}{2(1-c^2)}\right)
                \le |P_j(c)|\le a_j(1-c^2)^{j/2}.                  \tag{6}
\]
For odd \(j\ge3\) start with \((-1)^{(j-1)/2}j c(1-c^2)^{(j-1)/2}a_{j-1}\). The corresponding ratios are
\[
 \frac{(j-1-2\ell)(j+n-2-2\ell)}{(2\ell+2)(2\ell+3)}
                         \frac{c^2}{1-c^2}.
\]
If the first ratio is less than 1, then
\[
             |P_j(c)|\le j a_{j-1} c\le\frac{3}{n+1}c<c,           \tag{7}
\]
since successive factors \(j a_{j-1}\) have ratio \((j+2)/(j+n)\).

For the entire remaining tail, if \(j\ge l\) with \(l\) even, use
\[
 \begin{aligned}
 |P_j(c)|
 &\le\mathbb E(c^2+(1-c^2)Z^2)^{l/2}\\
 &\le \mathbb E(c^2+Z^2)^{l/2}
 \le a_l(1+(n+1)c^2)^{l/2}.                                       \tag{8}
 \end{aligned}
\]
The first line uses a base of modulus at most one; the last inequality follows by expansion since \(a_{l-2i}/a_l\le(n+1)^i\).

## 6. One isolated resonance in each dimension

For \(n\ge4\), take \(k=4\), \(a=a_4=3/((n+1)(n+3))\), and \(I=[4a/5,a]\). We have
\[
 P_4(c)=a\left(1-2(n+4)c^2+\tfrac13(n+4)(n+6)c^4\right).
\]
Here \(2(n+4)a^2\le144/1225<1/5\), and the parenthesis is strictly below 1 for \(0<c\le a\). Thus the crossing has the required signs. Also \(P_2<0\) on this interval. For \(j=3,5\), (7) applies because the first ratio is bounded by \(4(n+3)a^2/[6(1-a^2)]<1\). All \(j\ge6\) satisfy
\[
 |P_j(c)|\le a\,\frac5{n+5}(1+(n+1)a^2)^3
       \le a\,\frac59(1+45/1225)^3<4a/5
\]
by (8).

For \(n=3\), take \(k=8\), \(I=[6/125,1/20]\). Formula (5) gives
\[
 P_8(c)=\frac{7-308c^2+2002c^4-4004c^6+2431c^8}{128},
\]
which is greater than \(6/125\) at \(6/125\) and smaller than \(1/20\) at \(1/20\), by substitution. Formula (6) gives \(P_2,P_6<0\), while \(P_4(c)\ge(1-14/400)/8>1/20\) by the displayed degree-four formula. For \(3\le j\le9\) odd, the first ratio for (7) is at most \(8\cdot10/(6\cdot399)<1\). For \(j\ge10\), (8) gives
\[
                |P_j(c)|\le (21/512)(1+4/400)^5<6/125 .
\]
The missing indices \(j=0,1\) would correspond to degrees 1 and 2, both excluded by (4). The kernel multiplicities for the indicated target degrees equal one, as shown in §3. Thus §4 already gives smooth nonsymmetric counterexamples in every \(n\ge3\).

## 7. Crossings approaching zero and density normalization

There are arbitrarily large multiples \(k\) of four with \(d_{k+1}\) odd. Indeed (4) modulo two is the reciprocal of a polynomial with constant and leading coefficients both 1. Its coefficient sequence is periodic from the start: the shift on a block of length equal to the degree of the polynomial is an invertible linear recurrence over \(\mathbb F_2\). Repeat the odd term \(d_5\) or \(d_9\) at multiples of four times a period.

For any sufficiently large such \(k\), set
\[
                 I_k=[a_k(1-2/k),a_k].
\]
We prove the crossing criterion on the whole interval, with \(n\ge3\) fixed. The moments from (5) satisfy
\[
 a_k=\frac{\Gamma((n+1)/2)\Gamma((k+1)/2)}
                 {\sqrt\pi\,\Gamma((k+n+1)/2)}
       \sim\frac{\Gamma((n+1)/2)}{\sqrt\pi}(2/k)^{n/2}.
\]
For \(0<c\le a_k\) and all even \(2\le j\le k\), (6) applies and yields
\[
               |P_j(c)|\ge a_j(1-3/(2k))                            \tag{9}
\]
for all sufficiently large \(k\). Indeed the relative loss is bounded by
\[
       \tfrac{k}{2}a_k^2+
                      \frac{k(k+n-1)a_k^2}{2(1-a_k^2)}.
\]
Multiplying this by \(k\) gives a quantity tending to zero for \(n>3\), and to \(4/\pi<3/2\) for \(n=3\). Since \(4\mid k\), \(P_k>0\). Estimate (9) gives the strictly positive sign of \(P_k(c)-c\) at the lower endpoint, and the upper estimate in (6) is strictly less than \(a_k\) at the upper endpoint. All even \(j\le k-2\) satisfy \(|P_j(c)|>a_k\) there and throughout the interval, because \(a_{k-2}/a_k=1+n/(k-1)\) and \(n\ge3\). The odd indices from 3 through \(k+1\) satisfy (7) uniformly since their first ratio is \(O_n(k^2 a_k^2)=o(1)\).

Finally all \(j\ge k+2\), without an upper cutoff, satisfy by (8)
\[
 \frac{|P_j(c)|}{a_k}
 \le\frac{k+1}{k+n+1}\,(1+(n+1)a_k^2)^{(k+2)/2}
             =1-\frac{n}{k}+o(1/k)<1-\frac2k .
\]
Thus no other degree is resonant on \(I_k\) in the invariant mean-zero space. Odd multiplicity suffices in §4 even though it need not be one.

Choose an increasing sequence \(k_j\) of such indices. For each apply §4 in \(C^{j+2}\), choosing a nontrivial solution \(h_j\) with \(\|h_j-1\|_{C^{j+2}}<1/j\), using increasing norms, and sufficiently close for the regularity and cap arguments on \(I_{k_j}\). Then \(h_j\to1\) smoothly, \(c_j\to0\), and the common cut volumes satisfy
\[
          \frac{\delta_j}{|K_j|}
          =\frac{|K_j\cap\{x\cdot u\ge c_j h_j(u)\}|}{|K_j|}
          \longrightarrow \frac12
\]
by convergence to the unit ball, with any fixed \(u\). For each fixed interval the strict inequality \(\delta_j/|K_j|<1/2\) holds by our choice of proximity in §2, not by this limiting equality alone.

No single affine-equivalence class can occur infinitely often in this sequence. Otherwise one fixed centered nonellipsoid would have linear images converging to the ball, since the centroids remove translations. The common inner and outer ball bounds force both the maps and their inverses to be bounded in norm. Taking a subsequential limit gives an invertible linear map sending the nonellipsoid to the ball, a contradiction. Passing to an inequivalent subsequence proves the theorem. \(\square\)
