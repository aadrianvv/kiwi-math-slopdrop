# Ryabogin–Yaskin–Zvavitch, Question 16: bodies of revolution, and bodies covered by facets, with no parity condition on t

**AI-generated research draft, 22 December 2026. Not peer reviewed.**

**Source question.** [Ryabogin–Yaskin–Zvavitch survey, Question 16](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf):

> "Question 16. Let \(K\) be a convex body and \(t\) a continuous function on the sphere \(S^{n-1}\). Assume that for every \(\xi\in S^{n-1}\) the \((n-1)\)-dimensional body \(K\cap\{x\in\mathbb R^n:\langle x,\xi\rangle=t(\xi)\}\) has a center of symmetry. Is then \(K\) centrally symmetric?"

**Verdict: PARTIAL.** The question for all convex bodies stays **open**, in \(\mathbb R^3\) and in higher dimensions. This file adds two classes to those of [../ryz16/PROOF.md](../ryz16/PROOF.md). In both, \(t\) need not be odd, and in particular \(H(\xi)\) and \(H(-\xi)\) may differ for every \(\xi\).

## Results

Notation: \(d\ge3\), \(H(\xi)=\{x\cdot\xi=t(\xi)\}\), \(L=K-K\), \(h_K\) the support function. A *facet* is a \((d-1)\)-dimensional face.

* **Theorem 1 (bodies of revolution).** Let \(K\subset\mathbb R^d\) be a convex body invariant under all rotations about the axis \(\mathbb Re\) (the group \(O(d-1)\)). Let \(t\) be continuous on a half great circle \(M\) from \(e\) to \(-e\), and let \(K\cap H(\xi)\) be \((d-1)\)-dimensional and centrally symmetric for every \(\xi\in M\). Then \(K\) is centrally symmetric.
* **Theorem 2 (bodies covered by facets).** Let \(K\subset\mathbb R^d\) be a convex body such that all but countably many points of \(\partial K\) lie in facets. If for almost every \(\xi\in S^{d-1}\) some \((d-1)\)-dimensional section of \(K\) orthogonal to \(\xi\) is centrally symmetric, then \(K\) is centrally symmetric. No continuity is assumed.
* **Proposition 3 (continuity is needed).** For every \(d\ge3\) there are a convex body of revolution \(K\) that is not centrally symmetric and an **odd** function \(t\), continuous outside one great subsphere, for which all sections \(K\cap H(\xi)\) are \((d-1)\)-dimensional Euclidean balls.

By Theorem 1, Question 16 has the answer yes for bodies of revolution, for every continuous \(t\). The question is affine invariant (a linear map carries the family \(H(\xi)\) to another continuous family, and half great circles to half great circles), so Theorem 1 also holds for affine images of bodies of revolution. Theorem 2 contains the polytope case of the earlier note and allows infinitely many facets, for example \(\operatorname{conv}\) of a convergent sequence of points when only the limit point is outside the facets.

Theorem 2 fails for general bodies, by Proposition 3. So an answer to Question 16 for all bodies must use the continuity of \(t\) in a global way.

**Not claimed.** Nothing is claimed for general convex bodies, nor that \(K\) is an ellipsoid when the sections avoid its centre (the Bianchi–Gruber conjecture). For general \(K\) with \(H(\xi)\ne H(-\xi)\) on a whole great circle nothing is proved.

---

## 1. Proof of Theorem 1

### 1.1 Set-up

Write points as \((y,z)\in\mathbb R^{d-1}\times\mathbb R\), with \(e=(0,1)\). Then \(K=\{|y|\le r(z),\ \alpha\le z\le\beta\}\), where \(r\ge0\) is concave and continuous on \([\alpha,\beta]\), \(\alpha<\beta\), and \(r>0\) on \((\alpha,\beta)\). Put \(R=r^2\). Let \(M=\{\xi_\varphi=(\sin\varphi\,\psi,\cos\varphi):0\le\varphi\le\pi\}\), \(\psi\) a fixed unit vector, and write \(t(\varphi)=t(\xi_\varphi)\), \(H(\varphi)=H(\xi_\varphi)\).

Let \(\varphi\in(0,\pi)\), \(B=\cot\varphi\), \(A=t(\varphi)/\sin\varphi\). Points of \(H(\varphi)\) are \(((A-Bz)\psi+y',z)\) with \(y'\in\psi^\perp\cong\mathbb R^{d-2}\), so \((y',z)\) are affine coordinates on \(H(\varphi)\). In them the section is
\[
\{(y',z):z\in I,\ |y'|^2\le g(z)\},\qquad g(z)=R(z)-(A-Bz)^2,\quad I=\{z\in[\alpha,\beta]:g(z)\ge0\}.\tag{1}
\]
\(I\) is the projection of the section to the \(z\)-axis. It is a compact interval, not a point, because the section is \((d-1)\)-dimensional. The section is invariant under \(y'\mapsto-y'\), so its centre has \(y'=0\). Hence the section is symmetric if and only if, for some \(z_0\) and \(\ell>0\),
\[
I=[z_0-\ell,z_0+\ell]\quad\text{and}\quad g(z_0+\sigma)=g(z_0-\sigma)\ \ (|\sigma|\le\ell).
\]
With \(a=A-Bz_0\) (the centre is \((a\psi,z_0)\)), the second condition is
\[
R(z_0+\sigma)-R(z_0-\sigma)=-4aB\,\sigma\qquad(|\sigma|\le\ell).\tag{2}
\]
An end of \(I\) that is not \(\alpha\) or \(\beta\) is a zero of \(g\).

*Continuity.* \(H(\varphi)\) meets \(\operatorname{int}K\): otherwise \(K\cap H(\varphi)\) is a facet with normal \(\pm\xi_\varphi\ne\pm e\), and its rotated copies would be uncountably many facets. So the section depends continuously on \(\varphi\in(0,\pi)\), and \(z_0,\ell,a,A,B\) and \(I\) are continuous functions of \(\varphi\in(0,\pi)\).

*Limits at the poles.* If \(t(0)=\beta\), then \(z_0(\varphi)\to\beta\) as \(\varphi\to0\). Indeed every point \((x\psi+y',z)\) of the section has \(z\cos\varphi=t(\varphi)-x\sin\varphi\) with \(x\) bounded, so \(z\to\beta\) uniformly on \(I(\varphi)\). In the same way, if \(-t(\pi)=\beta\) then \(z_0(\varphi)\to\beta\) as \(\varphi\to\pi\). The same holds with \(\alpha\) in place of \(\beta\).

If \(t(\pi/2)=0\), the section at \(\varphi=\pi/2\) contains the axis: \(A=B=0\), \(g=R\), \(I=[\alpha,\beta]\), and (2) says that \(R\) is even about \((\alpha+\beta)/2\). So \(K\) is symmetric. **From now on \(t(\pi/2)\ne0\).** Put \(z^*=z_0(\pi/2)\in(\alpha,\beta)\).

### 1.2 \(R\) is a quadratic polynomial near \(z^*\)

At \(\varphi=\pi/2\) we have \(B=0\), so by (2) \(R\) is even about \(z^*\) near \(z^*\). Also \(a(\pi/2)=t(\pi/2)\ne0\). So for \(\varphi\ne\pi/2\) near \(\pi/2\), \(aB\ne0\), and (2) shows \(z_0(\varphi)\ne z^*\). By continuity the values \(z_0(\varphi)\), \(\varphi\) near \(\pi/2\), fill a nondegenerate interval \(Z\ni z^*\), and \(\ell\ge\ell_0>0\) there. Differentiating (2) twice in the sense of distributions, \(R''\) is even about every \(z_0\in Z\) on \((z_0-\ell_0,z_0+\ell_0)\). Composing the reflections in \(z^*\) and in \(z_0\in Z\), \(R''\) is invariant near \(z^*\) under translation by \(2(z_0-z^*)\), hence under all sufficiently small translations. So \(R''\) is constant near \(z^*\). Since \(R\) is even about \(z^*\),
\[
R(z)=Q(z):=q_0+q_2(z-z^*)^2\quad\text{near }z^*.\tag{3}
\]
Let \(J=(j_-,j_+)\) be the largest open interval in \((\alpha,\beta)\) that contains \(z^*\) and on which \(R=Q\).

### 1.3 A dichotomy

**Claim.** For every \(\varphi\in(0,\pi)\) we have \(z_0(\varphi)\in J\). If \(I(\varphi)\not\subset\bar J\), then \(z_0(\varphi)=z_1:=\frac12(j_-+j_+)\).

*Proof.* Let first \(z_0=z_0(\varphi)\in J\) and \(I(\varphi)\not\subset\bar J\). Put \(\Delta=R-Q\). By (2) and since \(Q\) is quadratic, \(\Delta(z_0+\sigma)-\Delta(z_0-\sigma)\) is linear in \(\sigma\) for \(|\sigma|\le\ell\). It vanishes for small \(\sigma\), so it is zero: \(\Delta\) is even about \(z_0\) on \(I\). Suppose \(I\) contains points above \(j_+\) (the other case is the same). By maximality of \(J\), \(\Delta\ne0\) at points of \(I\) arbitrarily close to \(j_+\) from above. By evenness \(\Delta\ne0\) at points arbitrarily close to \(2z_0-j_+\) from below, and \(\Delta=0\) on \((2z_0-j_+,z_0]\). By the definition of \(J\), \(j_-=2z_0-j_+\). So \(z_0=z_1\).

The set \(\Phi=\{\varphi\in(0,\pi):z_0(\varphi)\in J\}\) is open and contains \(\pi/2\). It is also closed in \((0,\pi)\): let \(\varphi_k\in\Phi\), \(\varphi_k\to\varphi\in(0,\pi)\). If \(I(\varphi_k)\not\subset\bar J\) for infinitely many \(k\), then \(z_0(\varphi)=z_1\in J\). Otherwise \(I(\varphi)\subset\bar J\), and its midpoint \(z_0(\varphi)\) is in \(J\) since \(\ell(\varphi)>0\). So \(\Phi=(0,\pi)\). ∎

### 1.4 The case \(J\ne(\alpha,\beta)\) is impossible

By the reflection \(z\mapsto-z\) (which exchanges the ends of \(M\)) we may assume \(j_+<\beta\).

*The point \((0,\beta)\) is on some \(H(\varphi)\), \(\varphi\in(0,\pi)\).* Let \(f(\varphi)=\beta\cos\varphi-t(\varphi)\). As \(H(0)\) and \(H(\pi)\) meet \(K\), \(t(0)\le\beta\) and \(-t(\pi)\le\beta\), so \(f(0)\ge0\ge f(\pi)\). If \(f\) has no zero in \((0,\pi)\), it has constant sign there, so \(f(0)=0\) or \(f(\pi)=0\), that is \(t(0)=\beta\) or \(-t(\pi)=\beta\). Then \(z_0(\varphi)\to\beta\) at that pole, which contradicts \(z_0\in J\), \(j_+<\beta\).

Let \(f(\varphi_t)=0\). Then \(\varphi_t\ne\pi/2\), since \(f(\pi/2)=-t(\pi/2)\ne0\). Now \(\beta\in I(\varphi_t)\), so \(I(\varphi_t)\not\subset\bar J\) and \(z_0=z_1\). Moreover \(\alpha\le2z_1-\beta<2z_1-j_+=j_-\). So \(\alpha<j_-\), and the same argument with \(\alpha\) (here \(\alpha\cos\varphi-t(\varphi)\) is \(\le0\) at \(0\) and \(\ge0\) at \(\pi\)) gives \(\varphi_b\in(0,\pi)\), \(\varphi_b\ne\pi/2\), with \((0,\alpha)\in H(\varphi_b)\) and \(z_0(\varphi_b)=z_1\).

By (2) at \(z_0=z_1\) for small \(\sigma\), the number \(aB\) is the same at \(\varphi_t\) and \(\varphi_b\). But \((0,\beta)\in H(\varphi_t)\) means \(A=B\beta\), so \(aB=B^2(\beta-z_1)>0\) at \(\varphi_t\). And \(A=B\alpha\) at \(\varphi_b\) gives \(aB=B^2(\alpha-z_1)<0\). Contradiction.

### 1.5 The case \(J=(\alpha,\beta)\)

Now \(R=Q\) on \([\alpha,\beta]\). If \(q_2=0\), \(K\) is a cylinder and symmetric. If \(q_2>0\), then \(r=\sqrt Q\) has \(r''(z^*)=q_2/r(z^*)>0\), which contradicts concavity. So \(q_2<0\). Let \(z_m=\frac12(\alpha+\beta)\). If \(z_m=z^*\), \(K\) is symmetric. Suppose not; by reflection we may assume \(z_m<z^*\). Then \(\beta\) is nearer to \(z^*\) than \(\alpha\), so \(R(\beta)>R(\alpha)\ge0\).

For each \(\varphi\), \(g\) is a quadratic polynomial with leading coefficient \(q_2-B^2<0\), so \(z_0\) is its vertex.

(i) *If \(\beta\in I(\varphi)\) and \(g(\beta)>0\), then \(z_0(\varphi)=z_m\).* By symmetry \(g>0\) at the lower end of \(I\), so that end is \(\alpha\).

(ii) *\((0,\beta)\notin H(\varphi)\) for \(\varphi\in(0,\pi)\).* Otherwise \(\varphi\ne\pi/2\) as before, \(A=B\beta\), \(g(\beta)=R(\beta)>0\), and \(z_0=z_m\) by (i). So \(aB=B^2(\beta-z_m)>0\). But (2) and (3) give \(4q_2(z_m-z^*)=-4aB\), so \(aB=|q_2|(z_m-z^*)<0\). Contradiction.

So \(f(\varphi)=\beta\cos\varphi-t(\varphi)\) has constant sign on \((0,\pi)\), and as in 1.4 either \(f<0\) on \((0,\pi)\) and \(t(0)=\beta\), or \(f>0\) on \((0,\pi)\) and \(-t(\pi)=\beta\). The substitution \(\varphi\to\pi-\varphi\), \(\psi\to-\psi\), \(t\to-t\) keeps all the planes and changes the second case into the first. So let \(f<0\) and \(t(0)=\beta\). As \(\varphi\to0\), \(z_0(\varphi)\to\beta\), so \(z_0\ne z_m\) for small \(\varphi\), and by (i) \(\beta\notin I\) or \(g(\beta)=0\). In both cases \(|A-B\beta|\ge r(\beta)\). As \(A-B\beta=-f/\sin\varphi>0\), we get \(A-B\beta\ge r(\beta)\). The centre \((a\psi,z_0)\) is in \(K\), hence
\[
r(z_0)\ge a=(A-B\beta)+B(\beta-z_0)\ge r(\beta)+B(\beta-z_0),\qquad z_0<\beta .
\]
So \(B=\cot\varphi\le(r(z_0)-r(\beta))/(\beta-z_0)\). The right side is bounded as \(\varphi\to0\), because \(R(\beta)>0\) makes \(r=\sqrt Q\) Lipschitz near \(\beta\). But \(\cot\varphi\to\infty\). Contradiction. ∎

---

## 2. A criterion for symmetry

**Lemma 4.** Let \(d\ge3\) and suppose that for a dense set of \(\xi\in S^{d-1}\) there is \(c_\xi\) with \(c_\xi+\frac12(L\cap\xi^\perp)\subset K\). Then \(K\) is centrally symmetric.

*Proof.* (This is the last step of Section 6 of the earlier note.) The points \(c_\xi\) lie in \(K\), and \(\xi\mapsto L\cap\xi^\perp\) is continuous, so by compactness the property holds for every \(\xi\). For almost every unit \(n\), \(K\) has unique support points \(x(\pm n)\) with outer normals \(\pm n\). Let \(n,m\) be two such vectors, \(d_n=x(n)-x(-n)\in L\), and choose \(\xi\perp d_n,d_m\), possible since \(d\ge3\). The points \(c_\xi\pm\frac12d_n\) are in \(K\), and \(d_n\cdot n=h_K(n)+h_K(-n)\), so they attain \(h_K(n)\) and \(h_K(-n)\). Hence they are \(x(\pm n)\) and \(c_\xi=\frac12(x(n)+x(-n))\). The same holds for \(m\). So \(c=\frac12(x(n)+x(-n))\) does not depend on \(n\), and \(h_K(n)-h_K(-n)=2c\cdot n\) for almost every, hence every, \(n\). ∎

## 3. Proof of Theorem 2

Let \(f_1,f_2,\dots\) be the facets of \(K\) (countably many), \(n_i\) their outer normals, and \(N\) the countable set of boundary points in no facet. Exclude the following \(\xi\):

(a) \(\pm n_i\); (b) \(\operatorname{span}(n_i,n_j)\cap S^{d-1}\) for \(n_j\ne\pm n_i\); (c) the unit vectors orthogonal to a \((d-2)\)-dimensional face \(F\) of some facet \(f_i\) (that is, to the direction space of \(\operatorname{aff}F\)).

Each \((d-1)\)-dimensional body \(f_i\) has countably many faces of dimension \(d-2\). So this is a countable union of circles and points, a null set. Take \(\xi\) not excluded with a symmetric section \(P=K\cap H\), \(H\perp\xi\), \(\dim P=d-1\), with centre \(c\). By (a) \(P\) is not a facet, so \(H\) meets \(\operatorname{int}K\) and \(\operatorname{relbd}P=H\cap\partial K\). Also \(H\) is not parallel to any \(\operatorname{aff}f_i\).

**Step 1.** *\(U=\bigcup_i(H\cap\operatorname{relint}f_i)\) is open and dense in \(\operatorname{relbd}P\).* It is open since \(\operatorname{relint}f_i\) is open in \(\partial K\). Suppose a nonempty open \(G\subset\operatorname{relbd}P\) misses \(U\). \(G\) is a manifold of dimension \(d-2\ge1\), and it is covered by the countable set \(N\) and the closed sets \(G\cap\operatorname{relbd}f_i\). By Baire's theorem some \(\operatorname{relbd}f_i\) contains a nonempty open \(G'\subset G\). Now \(G'\) lies in the \((d-2)\)-dimensional affine space \(A_i=H\cap\operatorname{aff}f_i\), so by invariance of domain it is open in \(A_i\). If \(H\) met \(\operatorname{relint}f_i\), then \(H\cap\operatorname{relbd}f_i\) would be the relative boundary of the \((d-2)\)-dimensional convex set \(H\cap f_i\) and would have no interior in \(A_i\). So \(H\cap\operatorname{relint}f_i=\varnothing\), and \(A_i\) supports \(f_i\) inside \(\operatorname{aff}f_i\) in the face \(H\cap f_i\), of dimension \(d-2\). As \(\xi\) is orthogonal to that face, \(\xi\) was excluded in (c).

**Step 2.** *If \(H\) meets \(\operatorname{relint}f_i\), then \(P-c\subset\{y:y\cdot n_i\le\frac12h_L(n_i)\}\), and there is equality \((w-c)\cdot n_i=\frac12h_L(n_i)\) for \(w\in H\cap f_i\).* Let \(\rho\) be the reflection in \(c\). Then \(\rho(H\cap\operatorname{relint}f_i)\) is open in \(\operatorname{relbd}P\), so by Step 1 it meets some \(H\cap\operatorname{relint}f_j\) in an open set. Both are flat, with outer normals in \(\xi^\perp\) that are positive multiples of the projections of \(n_i\) and \(n_j\). The reflection reverses the normal, so \(n_j+\lambda n_i\in\mathbb R\xi\) for some \(\lambda>0\). If \(n_j=n_i\), \(\xi=\pm n_i\), excluded in (a). If \(n_j\ne\pm n_i\), then \(n_j+\lambda n_i\ne0\) and \(\xi\) is excluded in (b). So \(n_j=-n_i\). For \(w\in H\cap f_i\) with \(\rho(w)\in f_j\), \(w\cdot n_i=h_K(n_i)\) and \((2c-w)\cdot n_i=-h_K(-n_i)\). Subtract: \(2(w-c)\cdot n_i=h_L(n_i)\). Since \(w\cdot n_i=\max_Kx\cdot n_i\), both statements follow.

**Step 3.** *\(\frac12(L\cap\xi^\perp)\subset P-c\).* Let \(x\in\xi^\perp\setminus(P-c)\). Then \(x=\kappa w_*\) with \(\kappa>1\) and \(w_*\in\operatorname{relbd}(P-c)\). By Step 1 there are \(w_k\to w_*\) with \(c+w_k\in\operatorname{relint}f_{i_k}\). Let \(u_k\) be the normalised projection of \(n_{i_k}\) to \(\xi^\perp\), and let \(u_k\to u_*\) (subsequence). Since \(P-c\) contains a ball of some radius \(\delta>0\) of \(\xi^\perp\) about 0, \(u_k\cdot w_k\ge\delta\). So \(u_*\cdot w_*\ge\delta\) and \(u_*\cdot x>u_*\cdot w_*\). For large \(k\), \(u_k\cdot x>u_k\cdot w_k\), that is \(x\cdot n_{i_k}>w_k\cdot n_{i_k}=\frac12h_L(n_{i_k})\). So \(x\notin\frac12L\).

The non-excluded \(\xi\) with a symmetric section are dense, so Lemma 4 finishes the proof. ∎

## 4. Proof of Proposition 3

Let \(0<\alpha<\pi/2\), \(\sin\alpha<s<1\), \(K=\{|x|\le1,\ x\cdot e\le\cos\alpha\}\), and \(t(\xi)=-s\) if \(\xi\cdot e>0\), \(t(\xi)=s\) if \(\xi\cdot e<0\). On \(\xi\cdot e=0\) choose \(t=\pm s\) with \(t\) odd. Let \(\varphi\) be the angle between \(\xi\) and \(e\), \(\varphi\le\pi/2\). On the removed part \(C=\{|x|\le1,\ x\cdot e>\cos\alpha\}\) one has \(x\cdot\xi\ge\min(0,\cos(\varphi+\alpha))\ge-\sin\alpha>-s\): the closure of \(C\) is the convex hull of the spherical cap of angular radius \(\alpha\), and on that cap \(x\cdot\xi\ge\cos(\varphi+\alpha)\) as \(\varphi+\alpha<\pi\). So \(\{x\cdot\xi=-s\}\) misses \(C\), and its section of \(K\) is a full ball of radius \(\sqrt{1-s^2}\). For \(\varphi\ge\pi/2\) use \(-\xi\) and the same plane. On \(\varphi=\pi/2\) both planes \(x\cdot\xi=\pm s\) miss \(C\). \(K\) is not centrally symmetric. ∎

## 5. What to check first

1. Section 1.4: that \((0,\beta)\) and \((0,\alpha)\) are each crossed by a plane with \(0<\varphi<\pi\), \(\varphi\ne\pi/2\). This is where continuity of \(t\) on the whole half circle is used, and the signs of \(aB\) at the two crossings give the contradiction.
2. Section 1.5, the case where \(H(e)\) is the plane of the top facet (the argument with \(\cot\varphi\to\infty\)).
3. Section 1.3, closedness of \(\Phi\).
4. Section 3, Step 1 (Baire's theorem and exclusion (c)).

`check_revolution.py` (numpy, scipy; about ten seconds) is a floating-point sanity check of Theorem 1 on balls cut by two parallel planes, and of Proposition 3. It is not part of the proofs. For the symmetric slab the set of pairs \((\varphi,t)\) with symmetric sections connects \(\varphi=0\) with \(\varphi=\pi\) on the grid; for the five non-symmetric slabs it stops at 0.58 to 0.85 of the way.
