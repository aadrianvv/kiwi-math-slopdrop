# Infinite exact Helly number for cap-cut balls in sufficiently high dimension

Let \(0<h<1\) and \(K_h^d=B^d\cap\{x_1\le h\}\). Fix the shape \(K_h^d\), allowing translations, orthogonal transformations and homotheties, but compare copies at one prescribed positive volume.

**Theorem.** For each \(h\in(0,1)\) there is an explicit \(d_0(h)=O((1-h)^{-1})\) such that for every \(d\ge d_0(h)\) and every integer \(N\ge1\) there is a finite family of compact convex bodies in \(\mathbb R^d\) with the following properties:
* the intersection of any at most \(N\) family members contains a scaled isometric copy of \(K_h^d\) of volume one;
* the intersection of the whole family contains no such copy.

This gives a negative answer in high dimension to Messina–Soberón [*Isometric and affine copies of a set in volumetric Helly results*](https://arxiv.org/abs/2010.04135), Problem 3.0.4, and thus a partial answer to their Problem 5.0.1 (also Naszódi [Question 5.1](https://link.springer.com/content/pdf/10.1007/s10476-025-00127-z.pdf#page=6)). The parent ball is the smallest enclosing ball, because two untouched antipodal points remain. Every closed half-sphere has positive measure of spherical contact with \(K_h^d\), since the removed spherical cap has measure strictly less than \(1/2\). Thus the prior half-sphere-null criterion of Messina–Soberón Theorem 1.0.1 does not apply; their Example 3.0.3 supplies finite-sized lower bounds, not infinite Helly number for this fixed positive \(h\). No planar, fixed-small-dimensional, or affine-copy classification is claimed.

## 1. The circle of normals and strictly smaller optimal radius

Set \(\alpha_1=(1+h)/2\), choose \(\theta_0=\frac12\arccos(h/\alpha_1)\), and pick \(m\ge2\) so that
\[
  (m+1)\sin^2(\theta_0/2)\ge 2 .
\]
We take \(d_0(h)=2m\) for the least such \(m\). Since \(1-h/\alpha_1=(1-h)/(1+h)\), this choice is \(O((1-h)^{-1})\). Choose arbitrary positive \(\alpha_2,\ldots,\alpha_m\) with \(\sum_{j=1}^m\alpha_j^2=1\). In \(V=\mathbb R^{2m}\), let
\[
 u(t)=(\alpha_1\cos t,\alpha_1\sin t,\ldots,\alpha_m\cos mt,\alpha_m\sin mt),
 \qquad t\in\mathbb R/(2\pi\mathbb Z).
\]
The \(u(t)\) have norm one and span \(V\) by independence of the trigonometric harmonics. The group \(D_\theta\) of rotations by \(j\theta\) in the \(j\)-th coordinate plane satisfies \(D_\theta u(t)=u(t+\theta)\). Every linear functional of \(u(t)\) has time-average zero. For \(x\ne0\), \(\max_t\langle x,u(t)\rangle>0\), since otherwise average zero and continuity would force \(\langle x,u(t)\rangle\equiv0\), contradicting spanning. Compactness of the unit sphere gives
\[
   g(x):=\max_t\langle u(t),x\rangle\ \ge\ \kappa\|x\|\quad(\kappa>0).
\]
Thus \(C=\{x:g(x)\le1\}\) is a compact convex body containing the unit ball.

For a unit cap direction \(a\), write \(K_a=B^{2m}\cap\{\langle a,x\rangle\le h\}\). In any unit direction \(u\) its support is \(\varphi(\langle a,u\rangle)\), where
\[
 \varphi(s)=
 \begin{cases}
  1,&s\le h,\\
  hs+\sqrt{1-h^2}\sqrt{1-s^2},&s>h .
 \end{cases}
 \tag{1}
\]
Indeed if \(s\le h\) the unit-ball support point \(u\) is admissible. Otherwise the maximum is attained with \(\langle a,x\rangle=h\) (the only unconstrained support point is inadmissible), and the other coordinates range over the radius-\(\sqrt{1-h^2}\) perpendicular disk, giving (1). For \(s=1\) the same formula holds. In particular \(\varphi\) is nonincreasing, strictly decreasing above \(h\).

Define
\[
 R_*=\min_{c\in V,\ a\in S^{2m-1}}\max_t
       \bigl(\langle c,u(t)\rangle+\varphi(\langle a,u(t)\rangle)\bigr).
 \tag{2}
\]
The minimum is attained because the expression is continuous, at least \(g(c)\) (the untranslated shape contains zero), and \(g(c)\ge\kappa\|c\|\). It is strictly positive: each placed cap-cut ball contains a Euclidean ball of radius \(h\), so its maximum of \(g\) is at least \(\kappa h\).

Crucially \(R_*<1\). Take \(a\) to be the first coordinate direction in the first rotation plane. Then \(p(t)=\langle a,u(t)\rangle=\alpha_1\cos t>h\) throughout \(|t|\le\theta_0\), with a positive uniform gap. The Fejér kernel
\[
 F_m(t)=\frac1{m+1}\left|\sum_{j=0}^m e^{ijt}\right|^2
       =1+2\sum_{j=1}^m \left(1-\frac{j}{m+1}\right)\cos jt
\]
satisfies \(F_m(t)\le[(m+1)\sin^2(\theta_0/2)]^{-1}\le1/2\) when \(\theta_0\le |t|\le\pi\). This follows directly from the geometric-sum formula and \(|\sin((m+1)t/2)|\le1\). The function \(F_m-1\) is a linear functional \(\langle b,u(t)\rangle\), since all \(\alpha_j>0\). Take \(c=\lambda b\) with \(\lambda>0\) small. Outside \(|t|<\theta_0\), the expression in (2) is at most \(1-\lambda/2\); inside the closed arc \(|t|\le\theta_0\), \(\varphi(p(t))\) is uniformly below one, and the bounded added term is smaller than that gap for small enough \(\lambda\). This exhibits a strict improvement simultaneously at every normal.

## 2. Each optimizer has only finitely many contact normals

Fix a minimizing pair \((c,a)\) in (2), and put \(p(t)=\langle a,u(t)\rangle\), \(q(t)=\langle c,u(t)\rangle\). Both are real trigonometric polynomials of mean zero. The function \(p\) is nonconstant, because \(a\) is a unit vector and the orbit spans. We show that equality \(q(t)+\varphi(p(t))=R_*\) holds only at finitely many \(t\) modulo \(2\pi\).

For \(p(t)\le h\), equality implies \(q(t)=R_*-1\). This constant is negative and \(q\) has mean zero, so the associated trigonometric polynomial is not identically zero. Its zero set is finite. For \(p(t)>h\), equality implies the squared trigonometric equation
\[
 (R_*-q(t)-h p(t))^2+(1-h^2)p(t)^2=1-h^2 .
 \tag{3}
\]
This implication does not require a nonzero radical and includes \(p(t)=1\). If the polynomial identity (3) held everywhere, the Laurent polynomial on the circle
\[
 L(e^{it})=(R_*-q(t)-h p(t))+i\sqrt{1-h^2}\,p(t)
\]
would have constant modulus. A nonzero Laurent polynomial of constant circle modulus is one monomial: if its lowest and highest nonzero Fourier frequencies differ, the coefficient of their positive difference in \(|L|^2\) is the product of the top coefficient and the conjugate of the bottom one, and is nonzero. Here the constant coefficient of \(L\) is \(R_*>0\), so that monomial would have frequency zero. This forces \(p\equiv0\) from its imaginary part, a contradiction. Hence (3) is a nonzero trigonometric equation and has only finitely many roots. There is no sign or regularity issue at the join \(p=h\), handled by the unshaved formula. This proves finiteness of the contact set.

## 3. Uniform slack for finite normal lists; finite obstructions

For \(t\) on the circle let \(H_t=\{x:\langle x,u(t)\rangle\le R_*\}\). Their full intersection \(R_*C\) contains no \(s K_a+c\) with \(s>1\): dividing by \(s\) would fit an unscaled cap-cut ball at gauge radius \(R_*/s<R_*\), contradicting (2). On the other hand, for any list of \(N\) normals \(t_i\), rotate the fixed minimizing pair by \(D_\theta\). This shifts its finite set of contact parameters by \(\theta\), so some \(\theta\) strictly avoids contact at every \(t_i\). The quantity
\[
  b(t_1,\ldots,t_N)=\max_\theta\min_{1\le i\le N}
    \bigl[R_*-\langle D_\theta c,u(t_i)\rangle-\varphi(\langle D_\theta a,u(t_i)\rangle)\bigr]
\]
is therefore positive for every list. It is continuous by continuity and compactness of the parameter spaces, and hence its minimum \(\delta_N\) over lists is positive. Repeating entries handles shorter nonempty lists. Since the support of the untranslated shape is at most one, keeping the same center and scaling the shape by \(s_N=1+\delta_N/2\) fits in the intersection of any such \(N\) halfspaces.

Choose finitely many normals giving a bounded intersection first. For instance, by compactness a finite set of normals gives a maximum of the corresponding linear functionals at least \(\kappa/2\) on every unit direction. Any translated \(s_N K_a\) in these halfspaces has its center in their bounded intersection (zero belongs to the untranslated shape). With the unit cap direction this makes the restricted parameter space compact. All further containment tests are closed in that space. The full family has no fit at scale \(s_N\), so the finite intersection property yields a finite subfamily of halfspaces, including the initial bounded selection, that already rules out such a fit. Every at most \(N\) of these halfspaces still admits a fit at scale \(s_N\).

## 4. Padding to every higher dimension and normalization of witness volume

Embed \(V\) as a subspace of \(\mathbb R^d\) and use the same finite halfspaces, as cylinders in complementary directions. When the cap direction and center belong to \(V\), the support values in these normals stay exactly (1), independent of ambient dimension, so the witnesses for every \(N\)-subfamily still fit with the same scales and centers. Conversely, suppose a copy with any unit cap direction \(a\in\mathbb R^d\) and center \(c\) fits in the full finite family. Let \(a_V\) be its projection, and if \(a_V\ne0\) set \(a'=a_V/\|a_V\|\). For each unit \(u\in V\),
\[
 \varphi(\langle a',u\rangle)\le \varphi(\langle a,u\rangle).
\]
Indeed for \(\langle a',u\rangle\ge0\) this is monotonicity, and if it is negative both arguments are at most \(h\) and thus both values are one. For \(a_V=0\) the same inequality holds with any unit \(a'\in V\). It follows that a copy at the same scale with cap direction \(a'\) and center \(c_V\) fits the original finite halfspaces in \(V\), a contradiction at scale \(s_N\).

For compact family members, intersect each halfspace with one common large closed ball; all small-subfamily witnesses stay inside it since their centers are rotations of a fixed center and the untranslated scaled shapes have radius at most \(s_N\). This does not create a new fit in the full family. Finally apply a common positive homothety to the entire finite family so that the witnessed scaled size has volume one. Any volume-one isometric-scale copy in the homothetic full intersection would pull back to scale \(s_N\) in the original family, which was ruled out. This proves the theorem.
