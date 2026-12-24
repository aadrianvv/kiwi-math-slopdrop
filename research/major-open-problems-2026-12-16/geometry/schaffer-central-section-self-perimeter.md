# Every central section can have self-perimeter larger than \(2\pi\)

Research manuscript, 17 December 2026. Independent proof audit passed; final priority checking remains separate.

**Theorem.** There are origin-symmetric, real-analytic, strictly convex bodies in \(\mathbb R^3\), arbitrarily \(C^\infty\)-close to the Euclidean unit ball in radial parametrization, for which **every** central two-dimensional section has boundary length \(>2\pi\) in the norm determined by that section. An explicit family is
\[
B_\epsilon=\big\{ru: u\in S^2,\ 0\le r\le e^{\epsilon f(u)}\big\},\qquad
f(x,y,z)=z^4+\delta\operatorname{Re}(x+iy)^8,\quad \delta=2^{-10},
\]
for every real nonzero sufficiently small \(\epsilon\).

This answers negatively Schäffer's central-section question, published as the boxed problem on p. 31 of [J. C. Álvarez Paiva and A. C. Thompson, *Volumes on normed and Finsler spaces*, in *A Sampler of Riemann–Finsler Geometry*, MSRI Publications 50 (2004)](https://library.slmath.org/books/Book50/files/02AT.pdf#page=31). The exact question asks whether every origin-symmetric convex \(B\subset\mathbb R^3\) has a central plane \(\Pi\) for which \(\ell_{B\cap\Pi}(\partial(B\cap\Pi))\le2\pi\). Here \(\ell_D\) is the curve length measured by the Minkowski functional of \(D\) in its own plane, not Euclidean length. This is **not** the distinct conjecture bounding the length of the shortest unrestricted centrally symmetric curve on the unit sphere: a shortest such curve is not required to be planar.

## 1. Convexity, symmetry, and the section length expansion

Write \(\phi_\epsilon(x)=|x|e^{-\epsilon f(x/|x|)}\) for \(x\ne0\), and set \(\phi_\epsilon(0)=0\). The function is even and positive away from zero, and it is positively homogeneous of degree one. Uniform \(C^2\) convergence to the Euclidean norm on the unit annulus shows that its Hessian on the orthogonal complement of the radial vector at every unit vector is positive definite for small \(|\epsilon|\). Homogeneity gives \(D^2\phi_\epsilon(x)x=0\) (differentiate \(D\phi_\epsilon(x)\cdot x=\phi_\epsilon(x)\)), and positive scaling preserves this Hessian sign. Thus on each line not passing through zero the second derivative is strictly positive, while on a line through zero the restriction is a constant multiple of absolute value. Convexity and strict convexity of the unit ball follow; on a radial ray, distinct nonzero unit vectors cannot lie on the same ray. Its radial function is analytic and smooth with the stated convergence. For any central plane \(\Pi\), the norm of \(B_\epsilon\cap\Pi\) is exactly \(\phi_\epsilon|_\Pi\) by the definition of the Minkowski functional.

Choose an oriented orthonormal frame in \(\Pi\), write \(e(\theta)\) for its Euclidean unit circle and \(F(\theta)=f(e(\theta))\). Define the quarter turn operator \(R F(\theta)=F(\theta+\pi/2)\). The boundary is \(e^{\epsilon F(\theta)}e(\theta)\), with tangent
\[
e^{\epsilon F(\theta)}(e'(\theta)+\epsilon F'(\theta)e(\theta)).
\]
The tangent vector has Euclidean norm \(e^{\epsilon F(\theta)}\sqrt{1+\epsilon^2 F'(\theta)^2}\), and its angular direction is
\(\theta+\pi/2-\arctan(\epsilon F'(\theta))\). Its section-norm speed is therefore
\[
v_\epsilon(\theta)=
 e^{\epsilon F(\theta)-\epsilon F(\theta+\pi/2-\arctan(\epsilon F'(\theta)))}
 \sqrt{1+\epsilon^2 F'(\theta)^2}.
\]
Taylor expansion first of the logarithm and then of the exponential gives
\[
 v_\epsilon(\theta)=1+\epsilon(F-RF)
 +\epsilon^2\left(\tfrac12(F-RF)^2+\tfrac12(F')^2+F'(RF)'\right)
 +O(|\epsilon|^3). \tag{1}
\]
The error bound holds uniformly in all angles and frames: \(F,F',F'',F'''\) are uniformly bounded by smoothness of the fixed \(f\) and compactness of the space of orthonormal two-frames. The first-order term integrates to zero. Consequently
\[
 \ell_{B_\epsilon\cap\Pi}(\partial(B_\epsilon\cap\Pi))
 =2\pi+\epsilon^2 Q(F)+O(|\epsilon|^3),\quad
 Q(F)=\int_0^{2\pi}\left(\tfrac12(F-RF)^2+\tfrac12(F')^2+F'(RF)'\right)\,d\theta. \tag{2}
\]
This is a uniform Taylor estimate for the actual norm-length of the section, not one using any global rotation symmetry of the body.

The polynomial \(f\) is even and has degree at most eight, so in each plane \(F\) has only modes \(0,2,4,6,8\). Write \(F_j\) for its real component at the positive mode \(j\), with \(\|\cdot\|_2\) measured by unnormalized \(d\theta\) here. On mode \(j\) the quarter-turn eigenvalue is \((-1)^{j/2}\). For \(j\) divisible by 4 the contribution to \(Q\) is \(3j^2\|F_j\|_2^2/2\); for \(j=2\bmod 4\) it is \((2-j^2/2)\|F_j\|_2^2\). Thus
\[
 Q(F)=24\|F_4\|_2^2-16\|F_6\|_2^2+96\|F_8\|_2^2. \tag{3}
\]

## 2. Positive second variation in every plane

Let \(\beta\in[0,\pi/2]\) be the smaller angle between \(\Pi\) and the horizontal plane; set \(s=\sin\beta\), \(c=\cos\beta\). By choosing the frame along their horizontal intersection, a horizontal azimuth \(\alpha\) can be used so that along the plane unit circle,
\[
 z=s\sin\theta,\qquad x+iy=e^{i\alpha}(\cos\theta+i c\sin\theta).
\]
The sign of \(s\) can be reversed without affecting \(z^4\); the horizontal and vertical limiting cases are included by choosing any compatible frame. Write \(G(\theta)=\operatorname{Re}(x+iy)^8\) in this plane. The fourth mode of \(z^4\) has amplitude \(s^4/8\), and \(z^4\) has no sixth or eighth modes.

First suppose \(c\ge7/8\), and let \(A=(1+c)/2\), \(D=(1-c)/2\), so \(A\ge15/16,\ D\le1/16\). Since \(\cos\theta+i c\sin\theta=Ae^{i\theta}+De^{-i\theta}\), the eighth mode of \(G\) has amplitude at least \(A^8-D^8>1/2\): the two terms in its effective complex amplitude are \(e^{8i\alpha}A^8+e^{-8i\alpha}D^8\). The sixth mode has amplitude at most
\[
8(A^7D+AD^7)\le8D(1+D^6)<1.
\]
A real harmonic of amplitude \(w\) has squared \(\ell^2\) norm \(\pi w^2\). Whatever the fourth harmonic of \(F=z^4+\delta G\) does, (3) therefore implies
\[
 Q(F)>96\,\pi\delta^2/4-16\,\pi\delta^2=8\pi\delta^2. \tag{4}
\]

If \(c<7/8\), then \(s^2>15/64\); the fourth amplitude of \(z^4\) exceeds \(225/32768>6\delta\). The pointwise bound \(|G|\le1\) gives \(\|G_j\|_2\le\sqrt{2\pi}\) for each projected mode. Thus
\(\|F_4\|_2>(6-\sqrt2)\delta\sqrt{\pi}>4\delta\sqrt\pi\) and \(\|F_6\|_2\le\delta\sqrt{2\pi}\). Again by (3),
\[
 Q(F)>24\cdot16\pi\delta^2-16\cdot2\pi\delta^2=352\pi\delta^2. \tag{5}
\]
Equations (4)–(5) give a plane-uniform positive lower bound. Now choose \(|\epsilon|\) nonzero and so small that the uniform remainder in (2) is less than \(4\pi\delta^2\epsilon^2\). This proves the claimed strict inequality for every central section of the same body.

## Priority and exact boundaries

The planar self-circumference literature, including [Steinhardt's inequality](https://doi.org/10.1017/S0004972700030124) and [Ghandehari–Martini, *On self-circumferences in Minkowski planes*](https://revista-em.unex.es/index.php/EM/article/view/2605-5686.34.1.19), shows that a planar norm with fourfold symmetry can have self-perimeter above \(2\pi\); that says nothing about realizing such a bound in every central plane of one three-dimensional body. The angular calculation in (3) makes the distinction visible: quartic modes raise the length, sixth modes lower it, and the eighth mode maintains the strict lower bound near the exceptional horizontal section where the quartic part is zero.

[Álvarez Paiva, *Dual spheres have the same girth*](https://doi.org/10.1353/ajm.2006.0015) concerns duality for the *shortest unrestricted symmetric curve*. The distinct unrestricted \(2\pi\) bound is listed as Problem 6 of Álvarez Paiva's *Symplectic geometry and Hilbert's fourth problem* (Handbook of Differential Geometry II, 2006, p. 14 in the chapter). The counterexample here applies only to the 2004 central-section formulation; it does not prove that unrestricted girth exceeds \(2\pi\), or say anything new about dual girth equality. Searches for prior 3D central-section counterexamples and matching local perturbations found no exact overlap, pending independent priority check.
