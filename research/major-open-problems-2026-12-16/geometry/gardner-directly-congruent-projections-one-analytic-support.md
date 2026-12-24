# Directly congruent planar projections determine a body with analytic support

**Theorem.** Let \(n\ge3\), and let \(K,L\subset\mathbb R^n\) be convex bodies. Suppose that for every linear two-plane \(S\), the orthogonal projections \(K|S\) and \(L|S\) are directly congruent in \(S\): a planar rotation followed by a translation sends one onto the other. If either support function is real analytic on \(S^{n-1}\), then \(L=K+a\) or \(L=-K+a\) for some \(a\in\mathbb R^n\). No restriction is imposed on the symmetries of the projected shapes.

The same proof gives the following functional form. If \(f,g:S^{n-1}\to\mathbb R\) are continuous, one is real analytic, and for every \(S\) there are a rotation \(R_S\in SO(S)\) and a vector \(a_S\in S\) with
\[
 g(v)=f(R_S v)+a_S\cdot v\qquad(v\in S\cap S^{n-1}),
 \tag{1}
\]
then \(g(v)=f(v)+a\cdot v\) identically or \(g(v)=f(-v)+a\cdot v\) identically. The support of an orthogonal projection is the restriction of the support, so this implies the stated body theorem.

**Source and scope.** This is the one-analytic-support case of the two-dimensional instance of [Myroshnychenko, Problem 1, p. 1, 2016](https://arxiv.org/pdf/1611.09759#page=1), the direct-motion variant of Gardner's Problem 3.2. [Gardner's September 2026 update, p. 8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=8) explicitly still lists the direct planar-projection question in \(\mathbb R^3\). Myroshnychenko's Theorem 1.2, following Golubyatnikov's convex-body result (Theorem 1.1 in the same source), proves the functional conclusion for \(C^2\) functions with **no nontrivial direct-motion symmetry on any projection circle**; his Theorem 1.3 handles any functions when all matching rotations are already known to be 0 or \(\pi\). The argument here allows such symmetries in any or every direction, including disk projections, under the analytic hypothesis. The [polytopal theorem of Myroshnychenko–Ryabogin](https://arxiv.org/abs/1611.09273) and [Ryabogin's rotation-without-translation theorem](https://www.math.kent.edu/~ryabogin/YAIMA4222.pdf#page=3) have other hypotheses. [Zhang's counterexamples](https://arxiv.org/abs/1711.10445) concern ordinary congruence, which allows plane reflections; that is not the data considered here. [Myroshnychenko–Ryabogin–Saroglou, §§4–5 and Theorem 5.4](https://arxiv.org/abs/2609.27192) use related harmonic separation for one-body projection symmetries and give genuine threefold cubic examples; this is distinct from two-body rigidity. The unrestricted direct-motion problem is not claimed.

## 1. Analyticity transfers from one member of the pair

Write \(\mathcal H_\ell\) for the degree-\(\ell\) spherical harmonics, with normalized sphere measure. For a rotation frame \(R\in SO(n)\) and integer \(m\ge0\), put
\[
 T_m f(R)=\frac1{2\pi}\int_0^{2\pi}f\bigl(R(e_1\cos t+e_2\sin t)\bigr)e^{-imt}\,dt .
\]
Changing the oriented frame of the same two-plane multiplies the coefficient by a phase; reversing the plane orientation conjugates it for real \(f\). The assumption (1) gives \(T_0 f=T_0 g\) and \(|T_m f|=|T_m g|\) pointwise on frames for every \(m\ge2\), since the linear term has only modes \(\pm1\). If \(f\) is real analytic, its compositions with these great circles extend holomorphically in \(t\) to a common complex strip with a uniform bound on a smaller strip. Indeed \((R,t)\mapsto f(R(e_1\cos t+e_2\sin t))\) is jointly real analytic on the compact real parameter space \(SO(n)\times S^1\); finitely many complexified neighborhoods and agreement on real overlaps give a uniform strip in \(t\) for real \(R\). Shifting the Fourier contour gives \(\|T_m f\|_\infty\le C e^{-c m}\). Thus the same decay holds for \(g\) for \(m\ge2\).

For clarity, this uniform great-circle estimate implies global analytic regularity even if \(g\) was only continuous. The operator \(T_m:L^2(S^{n-1})\to L^2(SO(n))\) is bounded by Cauchy–Schwarz and Haar invariance and intertwines the rotation actions. Its images of distinct harmonic degrees are orthogonal by irreducibility and inequivalence of the spherical harmonics. On \(\mathcal H_\ell\), averaging the squared modulus of the matrix coefficient of the reference-frame functional \(T_\ell(\cdot)(I)\) gives norm \(\|T_\ell h\|_2=\|T_\ell(\cdot)(I)|_{\mathcal H_\ell}\|\|h\|_2/\sqrt{\dim \mathcal H_\ell}\): equivalently the averaged positive rank-one operator is scalar by rotation invariance, and its trace gives that scalar. The reference-frame functional has norm at least one, tested on \((x_1+ix_2)^\ell\), whose sphere \(L^2\)-norm is at most one and whose reference coefficient is one. Writing \(g_\ell\) for the degree-\(\ell\) projection therefore gives
\[
 \|g_\ell\|_2\le\sqrt{\dim\mathcal H_\ell}\,\|T_\ell g\|_2
 \le C\sqrt{\dim\mathcal H_\ell}\, e^{-c\ell}\quad(\ell\ge2).
\]
By the harmonic addition formula, \(\|g_\ell\|_\infty\le \sqrt{\dim\mathcal H_\ell}\|g_\ell\|_2\). The dimensions grow at most polynomially. Thus the solid harmonic series \(\sum_{\ell\ge0}|x|^\ell g_\ell(x/|x|)\) converges locally uniformly in a ball of radius \(R>1\). It is harmonic there by the mean-value property, and its restriction to the unit sphere is \(g\) by the \(L^2\) expansion and continuity. Hence \(g\) is analytic. From here on both functions are analytic.

## 2. Circle modes and the nonconstant-even-part case in dimension three

Let \(u\in S^2\) be an **oriented plane normal** and take a local real-analytic positively oriented orthonormal frame \(e_1(u),e_2(u)\) of \(u^\perp\), with \(e_1\times e_2=u\). Use
\[
 v_u(t)=e_1(u)\cos t+e_2(u)\sin t,\qquad
 F_m(u)=\frac1{2\pi}\int f(v_u(t))e^{-imt}\,dt,
\]
and \(G_m\) for \(g\). These are analytic in the local chart. For a matching angle \(\alpha\), with the convention \(R_S v_u(t)=v_u(t+\alpha)\), (1) gives
\[
 G_0=F_0,\qquad G_m=e^{im\alpha}F_m \quad(m\ge2).
 \tag{2}
\]
Conversely these equalities imply (1) for that angle, since the residual is real with only first modes. Angles are measured with the orientation given by \(u\), independently of the chosen initial frame vector in the plane.

We use two elementary spherical-harmonic diagnostics. On degree \(\ell\) in dimension three, \(T_m\) is nonzero for \(0\le m\le\ell\) and \(\ell-m\) even: the order-\(m\) harmonic \(P_\ell^m(\cos\theta)e^{im\varphi}\) has nonzero equatorial value times \(e^{im\varphi}\), since \(P_\ell^m(0)\ne0\) by Rodrigues' formula (the \(x^m\)-coefficient of \(P_\ell\) is nonzero in this range). Therefore the intertwiner is injective on each such harmonic degree. Orthogonality across degrees, as in §1, makes the same diagnostic usable on an infinite expansion. First, \(T_0(f-g)=0\) implies the even parts of \(f\) and \(g\) agree. Second, \(F_2\) is not identically zero if their even part is nonconstant; if the even part is constant but the odd part of \(f\) is nonlinear, \(F_3\) is not identically zero.

When the common even part is nonconstant, take an open chart with \(F_2\ne0\). Then \(G_2=F_2\), so every matching angle there is 0 or \(\pi\). The two closed sets of normals where these respective angles satisfy all of (2) cover the chart. One contains a nonempty open set. This already implies the sought conclusion, by the following propagation observation, also used below. If on an open set of oriented normals the same angle 0 or \(\pi\) works, the analytic residual \(q(v)=g(v)-f(v)\), or \(q(v)=g(v)-f(-v)\) respectively, restricts to a linear form on each circle in this open family. Consequently
\[
 A_q(v)[w,w]=0,\qquad A_q=\nabla_{S^{n-1}}^2q+q\,I,
 \tag{3}
\]
on a nonempty open set of orthonormal pairs \((v,w)\) in dimension three: here \(w\) is the unit circle tangent, and \(v\times w\) ranges in the open set of normals. The expression on the left is analytic on the connected manifold of orthonormal pairs, so it vanishes on every pair. Each great-circle restriction of \(q\) solves \(q''+q=0\). Its value and tangent gradient at any fixed \(v_0\) give the same ambient linear form on all circles through \(v_0\), hence on the whole sphere. This proves the conclusion once such an open family is found.

## 3. Constant even part: finite exceptions and an angle of 0 or \(\pi\)

Suppose now the even part is the constant \(r\). If \(f-r\) is linear, all high modes vanish for both functions, so they are constant plus linear (use \(T_2,T_3\) or (3)) and the conclusion holds. Otherwise, call a plane exceptional if \(f|_{S}\) is a constant plus a linear form on its circle, equivalently \(F_m=0\) there for every \(m\ge2\). For a body this means the projection is a disk. The constant is the same \(r\) (the even part). We claim there are only finitely many exceptional unoriented planes.

If their normals span \(\mathbb R^3\), choose three with independent normals. The linear restrictions of \(f-r\) on the first two planes agree on their common line and identify one ambient linear form. The third agrees with it on two different lines, so on its whole plane. Any further exceptional plane has normal independent of some pair among the original three, so the same reasoning gives that ambient linear form on it. If instead their normals lie in a two-plane, all the exceptional planes contain the same unit direction \(v_0\) (pass to any two-plane of normals if needed). The ambient linear form with vector \((f(v_0)-r)v_0+\nabla_S f(v_0)\) agrees with the value and tangent derivative of all their linear restrictions at \(v_0\), hence agrees on every such plane. Thus in either case infinitely many exceptional planes would give a nontrivial analytic residual \(f-r-a\cdot v\) vanishing on infinitely many distinct great circles. This forces it to vanish everywhere: select a countably infinite list of distinct normal lines \(u_i\); for a test normal outside the countable union of their pairwise spans, the test great circle meets the listed circles in infinitely many distinct pairs of antipodes. Analyticity on the test circle makes the residual vanish there. These test normals are dense, so it vanishes on the whole sphere by continuity, a contradiction. This proves finiteness.

Let \(M\) be the oriented sphere minus these finitely many normals, including both orientations of each. It is path-connected. Let \(d\) be the gcd of the indices \(m\ge2\) for which \(F_m\) is not identically zero. The diagnostic \(F_3\not\equiv0\) proves \(d\mid 3\), so \(d=1\) or \(3\). The latter includes the pure cubic case; no generic-asymmetry assumption is needed.

There is a well-defined continuous matching angle on \(M\) with values in \(\mathbb R/(2\pi/d)\mathbb Z\), taking locally analytic lifts that genuinely satisfy (2). To construct it, near a point \(u\in M\) choose a nonzero \(F_p\), \(p\ge2\), which stays nonzero on a small connected chart. Also \(|G_p|=|F_p|\), so the \(p\) local angle branches from \(e^{ip\alpha}=G_p/F_p\) can be taken real analytic there. If a branch does not identically solve all (2), choose one equation it fails identically to satisfy; the zero set of that analytic discrepancy has empty interior. A finite union of such zero sets cannot cover the chart, whereas the hypothesis supplies an actual angle at each point. Therefore at least one branch solves all equations throughout the chart. Any two such local solutions on a connected common neighborhood differ by a constant angle as seen from the \(p\)-th mode. For each globally nonzero mode, its local section is not identically zero on an open set by analytic continuation, so the constant difference acts trivially on that index. The common rotation group is precisely \((2\pi/d)\mathbb Z\bmod 2\pi\). Conversely these constant shifts always preserve the equations. This proves that robust local branches are unique modulo the stated period and agree on overlaps, even if an individual projection has additional isolated symmetries.

Changing \(u\) to \(-u\) reverses the circle orientation, conjugates the coefficients in compatible frames and negates the angle. Hence the angle classes at antipodes are negatives. On a path from \(u\) to \(-u\) in \(M\), continuity forces a class fixed by negation: either \(0\) or \(\pi/d\) modulo \(2\pi/d\), since a nonfixed class and its negative lie in different components of the circle minus these two classes. Because \(d\) is odd, the second class has a representative \(\pi\). At the resulting point \(u_0\in M\), choose a local genuinely matching real lift \(\alpha\) with \(\alpha(u_0)=0\) or \(\pi\).

## 4. The horizontal differential identity fixes this angle locally

At any normal choose the local frame to be parallel to first order at the point (its tangential derivatives on \(S^2\) vanish there). Write \(D_+=\partial_{e_1}+i\partial_{e_2}\), \(D_-=\partial_{e_1}-i\partial_{e_2}\) for derivatives at that point in this gauge. The ambient derivatives of \(v_u(t)\) in directions \(e_1,e_2\) are respectively \(-u\cos t,-u\sin t\), by differentiation of \(v_u(t)\cdot u=0\). Thus \(D_+F_m\) and \(D_-F_{m-2}\) are both the negative \((m-1)\)-st angular coefficient of the normal derivative \(\nabla_S f(v_u(t))\cdot u\). Consequently
\[
 D_+F_m=D_-F_{m-2},\qquad D_+G_m=D_-G_{m-2}.
 \tag{4}
\]
Use a gauge of this kind at each point; the angle itself is independent of rotating the initial frame vectors by the same phase. For \(m\ge4\), differentiating the two equations (2) and using (4) gives
\[
 i m e^{2i\alpha}F_m D_+\alpha-i(m-2)F_{m-2}D_-\alpha
   =(1-e^{2i\alpha})D_+F_m . \tag{5}
\]
At \(u_0\) at least one \(m\ge4\) has \(m|F_m|\ne(m-2)|F_{m-2}|\): otherwise each even and odd sequence of \(m|F_m|\) would be constant from \(2\) and \(3\) onward, yet both tend to zero by integration by parts and the Riemann–Lebesgue lemma. This would make \(u_0\) exceptional. Fix such \(m\); the absolute difference of the two magnitudes stays bounded below near \(u_0\). Since the lift \(\alpha\) is real, \(|D_+\alpha|=|D_-\alpha|=|\nabla_S\alpha|\). The reverse triangle inequality in (5) and the locally bounded normal derivative of \(f\) in (4) then give
\[
 |\nabla_S\alpha|\le C|\sin\alpha|\le C|\alpha-\alpha(u_0)|.
\]
On each short geodesic from \(u_0\), the integral form of Grönwall's inequality forces \(\alpha\) to equal \(\alpha(u_0)\). This supplies the open family required by (3), so the claim in dimension three follows also in the constant-even-part case.

## 5. Higher dimensions

For any linear three-space \(V\subset\mathbb R^n\), the restrictions of the analytic \(f,g\) to its unit sphere satisfy (1), so by the dimension-three proof one of the two residuals \(q_+(v)=g(v)-f(v)\), \(q_-(v)=g(v)-f(-v)\) restricts to a linear form on that sphere. For each sign the set of success three-spaces is closed: equivalently (3) holds on all orthonormal pairs in \(V\), a continuous condition under small orthogonal changes of \(V\). The two closed sets cover the Grassmannian, so one has nonempty interior. For that sign (3) holds on a nonempty open set of orthonormal pairs in \(\mathbb R^n\): every small perturbation of a pair inside one interior three-space extends, by completing its third vector continuously, to a nearby three-space. The manifold of orthonormal pairs is connected (it is an image of \(SO(n)\) for \(n\ge3\)). Analytic continuation in (3) and the great-circle ODE now make this residual globally linear as before. This proves the exact conclusion in every dimension.
