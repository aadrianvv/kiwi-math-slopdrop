# Wavre's cube: exact harmonic-germ compatibility for analytic closed-face data
Research manuscript, 19 December 2026. A companion to the skeletal harmonic-polynomial classification, not a second result count.

## 1. Problem and statement

[Wavre's Scottish Book Problem 151 (1936), p. 250](https://studylib.net/doc/27512896/mauldin--r.-daniel--eds----the-scottish-book---mathematic...) asks for a nonzero harmonic function on a region containing a cube in its interior, zero along its edges. [Vasilyev (2025), Theorem 1](https://arxiv.org/html/2506.24116v1) already gives existence in every dimension and asks for a description of the functions in §1 (with a whole-space default). The theorem below describes **all harmonic germs on neighborhoods of the closed box**, in the domain of Wavre's existence question. It does not claim existence as new, or address the separate contour-integral question. A separate criterion in §3 tests which ridge-zero data also give a globally harmonic function.

Let \(B\) be a nondegenerate orthogonal box in \(\mathbb R^d\), \(d\ge2\). For each closed facet \(F\), prescribe a real-analytic function \(g_F\) on a neighborhood of \(F\) within its supporting hyperplane. Use usual orthonormal coordinates parallel to the box axes. If \(F_i,F_j\) are adjacent facets perpendicular to the axes \(i,j\), respectively, write \(\Delta_{\widehat i}=\sum_{a\ne i}\partial_a^2\). The necessary and sufficient condition for these data to be the facet traces of one harmonic germ on a neighborhood of \(B\) is, for every **ordered** adjacent pair,
\[
 \left.\partial_i^{2l}g_{F_j}\right|_{F_i\cap F_j}
 =\left.(-\Delta_{\widehat i})^l g_{F_i}\right|_{F_i\cap F_j}\qquad(l=0,1,\ldots).
 \tag{1}
\]
The extension germ is unique: representatives agree on a common connected neighborhood of \(B\). There is no additional vertex test. For a prescribed skeleton, take exactly the admissible data vanishing on its intersection with each facet; the zero function is equivalent to identically zero data.

Finite-order compatibility for 3D rectangular boxes is classical, e.g. [Volkov (1969), Theorem 2.1, pp. 2–3 of the PDF](https://m.mathnet.ru/php/getFT.phtml?jrnid=tm&option_lang=eng&paperid=2964&what=fullt#page=2) for Hölder orders \(2\le k\le4\), and [Volkov (1979)](https://www.mathnet.ru/rus/tm2480) estimates corner/edge derivative growth on polyhedra through order four. [Volkov (1992), §3, (3.1)–(3.2)](https://www.mathnet.ru/links/2e3cc29e19eb79ac2f28ca6c78a729ec/tm1383.pdf#page=5) already exhibits the planar corner logarithmic resonances: at a right-angle Dirichlet corner the even-order resonant coefficients vanish precisely when the two ray Taylor coefficients satisfy \(b_{2l}=(-1)^l a_{2l}\), the planar version of (1). The contribution here is the direct arbitrary-dimensional analytic endpoint, including all higher intersections and a common neighborhood of the box.

## 2. Local extension and gluing

Necessity follows from \(\partial_i^{2l}H=(-\Delta_{\widehat i})^l H\) for harmonic \(H\), and real analyticity. For sufficiency, \(l=0\) gives a continuous boundary function on \(B\). Let \(U\) solve its continuous Dirichlet problem in the interior. Each boundary point \(p\) admits an exterior tangent ball touching \(B\) only at \(p\): if \(v\) is an outward supporting unit vector, then \(|x-p-Rv|^2\ge R^2+|x-p|^2\) for \(x\in B\). The standard positive logarithmic (\(d=2\)) or radial-power (\(d\ge3\)) harmonic barrier of that ball verifies boundary regularity.

Fix \(p\) on \(s\) incident facets and choose local signed orthonormal coordinates \(u_i\) inward from their hyperplanes \(u_i=0\). Restrict to a small ball about \(p\); the interior there is its positive orthant sector in these \(s\) coordinates. Equation (1) holds as an identity of analytic ridge germs at \(p\): in each ridge its relative interior contains open sets arbitrarily close to \(p\), so analytic uniqueness extends the equality across all the local orthant boundaries within the ridge. A zero-dimensional ridge needs no extension of the equality.

For each choice of parities \(\epsilon_i\in\{0,1\}\) in these \(s\) coordinates, split the data on face \(i\) using parity projections in the **other** \(s-1\) coordinates, and assign zero there in a sector with \(\epsilon_i=1\). If at least one active index \(i\) has \(\epsilon_i=0\), extend its corresponding projected datum \(g\) by the even harmonic Cauchy series
\[
 V_\epsilon(u)=\sum_{l\ge0}\frac{u_i^{2l}}{(2l)!}(-\Delta_{\widehat i})^l g(u_{\widehat i}).
\]
On a shrunken complex tangential polydisk, a uniform Cauchy bound is \(|\partial^{2\beta}g|\le M(2\beta)!R^{-2l}\le M(2l)!R^{-2l}\) for \(|\beta|=l\). The multinomial sum has weights totaling \((d-1)^l\), so the series converges normally for \(|u_i|<R/\sqrt{d-1}\), is harmonic by termwise differentiation inside the region of convergence, and preserves all assigned parities.

On any active \(j\) with \(\epsilon_j=1\), the restriction is zero. On an active \(j\ne i\) with \(\epsilon_j=0\), its Taylor coefficients in \(u_i\) at the ridge are exactly those of the projected datum on \(j\): the even coefficients agree by (1), and the odd coefficients vanish. In applying the parity projections to (1), projection in \(j\) on \(g_{F_i}\) leaves the even normal derivatives at \(u_j=0\) unchanged, and projection in \(i\) on \(g_{F_j}\) does the same at \(u_i=0\); all other reflections commute with the derivatives and ridge restrictions. Thus it agrees as an analytic germ on the full local hyperplane, not only its orthant portion. The all-odd sector prescribes zero data on every active face and uses the zero auxiliary function. Sum the \(V_\epsilon\) to obtain a harmonic \(V_p\) with all the prescribed local traces.

The bounded continuous function \(U-V_p\) on the local closed orthant sector is harmonic inside and has zero trace on each active face. Reflect it oddly across the active planes successively. At each step the not-yet-reflected coordinates remain positive, so ordinary harmonic reflection applies on the open half-ball portion, and the zero continuous trace on the other remaining faces is preserved. For completeness, on any small ball centered in the reflecting plane and away from the remaining planes, oddly reflect the given spherical data and take the ball Poisson extension. It is odd by uniqueness and agrees in the original half-ball by the maximum principle. This proves harmonicity at each reflection, including points lying on any previously reflected planes. After all steps the value is the original value at \((|u_1|,\ldots,|u_s|,u_{\rm tangential})\) times the product of active signs, and is zero on the active planes. Adding \(V_p\) gives a harmonic extension on a full ball about \(p\).

If two such balls with centers in \(B\) overlap, the open overlap contains a point of their center segment and hence, by a small perturbation, an interior point of \(B\). Their intersection is connected, so the two extensions coincide there by unique continuation from its open interior part. They therefore glue with \(U\) on a connected open neighborhood of \(B\). The same maximum principle and unique continuation give germ uniqueness.

## 3. Separate whole-space criterion for ridge-zero data

Write \(B=\prod_i[-a_i,a_i]\). For trace data \(g_{i,\pm}\) vanishing on every facet boundary (ridges), put \(\phi_{j,m}(x)=\sin(\pi m(x+a_j)/(2a_j))\) and, for \(m_j\ge1\) with \(j\ne i\), put \(\omega=(\sum_{j\ne i}(\pi m_j/(2a_j))^2)^{1/2}\). The Dirichlet solution is the sum over \(i,\pm,\mathbf m\) of
\[
 c_{i,\pm,\mathbf m}\prod_{j\ne i}\phi_{j,m_j}(x_j)
 \frac{\sinh(\omega(a_i\pm x_i))}{\sinh(2a_i\omega)},\qquad
 c_{i,\pm,\mathbf m}=\left(\prod_{j\ne i}a_j^{-1}\right)
 \int_{F_{i,\pm}} g_{i,\pm}\prod_{j\ne i}\phi_{j,m_j}\,dx_{\widehat i}.
 \tag{2}
\]
Indeed, two integrations by parts in each tangential coordinate give \(|c|\le C\prod_{j\ne i}m_j^{-2}\): the boundary terms vanish by the zero face-boundary values and the sine endpoint zeros. Derivatives previously taken in other tangential coordinates are tangential to the currently used facet boundary and inherit its zero trace. The normal quotient is bounded by 1 on \(B\), and the uniform facet sine series has the claimed trace by the complete sine basis in \(L^2\). The modes are harmonic and the series is uniformly convergent on \(B\), hence gives the same solution by uniqueness. On a complex polydisk \(|z_j|<\rho\) about the center, the product of sines is at most \(e^{\omega\sqrt{d-1}\rho}\) and the normal quotient at most \(C e^{-\omega(a_i-\rho)}\); choose \(\rho(1+\sqrt{d-1})<\min_i a_i\). Thus every Taylor coefficient \(A_\alpha\) of this solution at the center is given by differentiating (2) termwise and dividing by \(\alpha!\).

These data are the traces of a globally harmonic function on \(\mathbb R^d\) if and only if
\[
 \limsup_{m\to\infty}\left(\sum_{|\alpha|=m}|A_\alpha|\right)^{1/m}=0. \tag{3}
\]
For sufficiency, the Taylor series then converges normally on every complex polydisk; its Laplacian vanishes by the local coefficient equations. Its restriction to the real space agrees with \(U\) by uniqueness/continuation. For necessity, a globally harmonic \(H\) complexifies near the origin by the real-ball Poisson integral of \(H\) on each sphere of radius \(R\): in the kernel replace the squared norm polynomial by \(z\cdot z\) and the denominator by \((R^2-2R\,v\cdot z+z\cdot z)^{d/2}\) with \(v\) on the real unit sphere. When \(\|z\|<R/4\) the denominator argument divided by \(R^2\) lies in the disk of radius \(9/16\) about 1, so a single analytic branch applies uniformly. These holomorphic continuations for all \(R\) agree on overlaps by uniqueness from an open real ball, giving one entire complexification. Arbitrarily large Cauchy polydisks give (3), since the number of degree-\(m\) monomials is polynomial in \(m\).

This is a test from the face integrals, not a claim that the local compatibility conditions alone force whole-space continuation.
