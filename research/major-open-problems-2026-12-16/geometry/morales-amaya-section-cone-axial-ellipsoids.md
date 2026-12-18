# Axially symmetric section cones characterize ellipsoids, not spheres

**Theorem.** Let \(H\subset\mathbb R^d\) be an affine hyperplane, \(d\ge3\), and let \(D\subset H\) be a full-dimensional compact convex body in that hyperplane. For \(p\notin H\), let \(C_p(D)\) be its solid positive cone from \(p\). Say it is *axially symmetric* if the orthogonal involution about a line through \(p\), acting as \(+1\) on the line and \(-1\) on its orthogonal complement, preserves the cone. In \(d=3\) this is precisely a rotation by \(\pi\), not rotational symmetry at every angle.
 
If \(D\) is an ellipsoid, every \(p\notin H\) gives an axially symmetric cone. If \(D\) is not an ellipsoid, the set of such \(p\) has Hausdorff dimension at most \(d-2\). In particular, a convex body \(K\subset\mathbb R^d\) has this symmetry for every hyperplane section \(D=K\cap H\) through its interior and every apex \(p\in\partial K\setminus H\) **if and only if \(K\) is an ellipsoid**. In fact it suffices to use the hyperplanes through any one fixed interior point, and for each such section choose any set of admissible apexes of positive \(\mathcal H^{d-1}\)-measure.

This corrects the sphere conclusion in Theorem 3 of Morales-Amaya's [April 2026 preprint, arXiv:2604.06553v1, printed p. 2](https://arxiv.org/pdf/2604.06553v1#page=2), for its literal \(\pi\)-rotation symmetry. Any triaxial ellipsoid also refutes the revolution conclusion of his fixed-apex Conjecture 1 and Theorem 5 (printed p. 3), even at a regular boundary apex. We do not characterize the bodies for a single fixed apex, and do not address the separate additional stereographic compatibility in Theorem 4.

## 1. An upper bound on projective symmetry parameters

Let \(k=d-1\), write the section initially as a convex body in \(\mathbb R^k\), and consider the abstract pointed cone
\[
 C=\{t(x,1): t\ge0,\ x\in D\}\subset\mathbb R^{k+1}.
\]
Let \(G=\{g\in{\rm GL}_{k+1}(\mathbb R):gC=C,\ |\det g|=1\}\), a closed matrix Lie group (preservation survives an invertible limit and its inverse). Its Lie algebra \(\mathfrak g\) is contained in trace-zero matrices. A *point symmetry* here is an involution \(J\in G\) with one-dimensional \(+1\) eigenspace and \(k\)-dimensional \(-1\) eigenspace.

If such \(J\) exists, its \(+1\) ray is in \(C^\circ\): the average \((z+Jz)/2\) for \(z\in C^\circ\) is in \(C^\circ\) and it lies on the \(+1\) line. For every nonzero \(z\in C\), the same average is nonzero by pointedness. Thus the \(-1\) eigenspace misses \(C\setminus\{0\}\) and the spectral projection onto the positive axis is positive on the whole punctured cone. Choose an affine section of the cone with the \(-1\) eigenspace at infinity and the \(+1\) ray at the origin of the chart. This is a bounded chart: the defining functional is strictly positive on the compact original section, so it has a positive minimum there. It yields a centrally symmetric body with \(J=\operatorname{diag}(-I_k,1)\). Ellipsoid status does not depend on changing between these bounded convex charts: the cone over an ellipsoid is one nappe of a nonsingular form of signature \((k,1)\), and the restriction of the form to the direction space of a bounded transverse cutting hyperplane is positive definite. For the latter, if a nonzero direction in that space were nonpositive, one sign of it would lie in the closed nappe, contrary to strict positivity of the section functional on that nappe.

The \(-1\) eigenspace of conjugation by \(J\) on \(\mathfrak g\) consists of off-diagonal matrices
\[
 X(a,b)=\begin{pmatrix}0&a\\ b^{\mathsf T}&0\end{pmatrix}.
\tag{1}
\]
There is at most one \(b\) per \(a\): if \(a=0\) and \(b\ne0\), the flow \(\exp(sX)\) sends \((x,1)\) to \((x,1+s\,b\cdot x)\); some \(x\) in the interior has \(b\cdot x\ne0\), giving a nonzero cone vector at infinity for a suitable \(s\), impossible. If \(a\ne0\), the projective orbit of the origin under \(\exp(sX)\) solves \(x'=a-(b\cdot x)x\), so \(x(s)=t(s)a\) with \(t'=1-(a\cdot b)t^2,\ t(0)=0\). If \(a\cdot b\le0\), this orbit is either unbounded or hits infinity in finite time. Hence \(a\cdot b>0\).

Let \(r\) be the dimension of the space (1). We prove that \(r\ge k-1\) implies ellipsoid. The assertion is automatic for \(k=1\), since the body is a centrally symmetric interval in the chosen chart. For \(k\ge2\), a nonzero \(X(a,b)\) exists. Choose linear coordinates \((x,y)\in\mathbb R\times\mathbb R^{k-1}\) along \(a\) and \(\ker b^{\mathsf T}\). After rescaling the first coordinate and the time parameter, the flow is the Lorentz boost
\[
 (x,y,t)\mapsto (\cosh s\,x+\sinh s\,t,\ y,\ \sinh s\,x+\cosh s\,t).
\]
No \((x,y,1)\) in the body can have \(|x|>1\), since some boost would send it to infinity. For \(|x|=1\), boundedness of the chart as \(s\to\pm\infty\) forces \(y=0\). If \(|x|<1\), take \(\tanh s=-x\): in the chart the boost sends \((x,y)\) to \((0,y/\sqrt{1-x^2})\). Consequently the body is exactly
\[
 \{(x,y):x^2+\|y\|_{D'}^2\le1\},
\tag{2}
\]
where \(D'\) is its centrally symmetric section \(x=0\) and \(\|\cdot\|_{D'}\) is its gauge. The endpoint inclusion follows by closure.

In (2), reflection \(x\mapsto-x\) preserves the cone. The subspace of off-diagonal matrices (1) with \(a_x=0\) has dimension \(r-1\), since \(a\mapsto a_x\) is nonzero on the chosen boost. For each such matrix, conjugation by the reflection retains \(a\) and negates \(b_x\). Uniqueness of \(b\) gives \(b_x=0\), so the flow restricts to the cone over \(D'\). Restriction is injective on this subspace and its image is an off-diagonal subspace for the point symmetry of \(D'\). Its dimension is at least \(k-2\). Induction gives \(D'\) an ellipsoid and then (2) is an ellipsoid as well. Thus for a nonellipsoid \(D\), for **every** point symmetry \(J\), the orbit under conjugation by \(G^0\) has dimension \(r\le k-2\): the tangent dimension of the conjugation orbit is the rank of \(X\mapsto[X,J]\), exactly the off-diagonal dimension. It is a smooth orbit parametrized by the second-countable homogeneous space of \(G^0\) modulo the closed stabilizer of \(J\).

There are at most countably many such orbits. In fact each is relatively open in the set of point symmetries. If \(J'\) is another sufficiently near \(J\), then \(g=J'J\) is near identity and \(JgJ=g^{-1}\). The local matrix logarithm lies in \(\mathfrak g\). Put \(r_0=\exp(\tfrac12\log g)\in G^0\). Then \(Jr_0J=r_0^{-1}\) and \(r_0Jr_0^{-1}=gJ=J'\). A second-countable space has at most countably many disjoint relatively open sets.

## 2. The apex locus

Choose Euclidean coordinates in which \(H=\{z=0\}\), \(D\subset\mathbb R^k\), and an apex is \(p=(a,z)\), \(z\ne0\). The linear map on vectors from the apex is \(L_p(x,t)=(x-ta,-zt)\), sending \(C\) onto the translated physical cone. Orthogonality in physical space corresponds in the original abstract coordinates to the positive form \(Q_p=L_p^{\mathsf T}L_p\). The axial involution from a qualifying apex conjugates by \(L_p\) to one of the point symmetries \(J\) above. Whether the boundary or the solid is stipulated does not change this: a pointed full-dimensional closed cone is the convex hull of its boundary, because a bounded cutting section is the convex hull of its boundary.

For a specified \(J\), write its positive axis as \(\mathbb R(w,1)\) with \((w,1)\in C^\circ\), and its \(-1\) eigenspace as \(\ker q^{\mathsf T}\), normalizing \(q^{\mathsf T}(w,1)=1\). In terms of the spectral projector, \((I+J)/2=(w,1)q^{\mathsf T}\), so \(w,q\) vary smoothly along each conjugacy orbit (the axis has a unique representative with last coordinate one). Involutions are orthogonal for \(Q_p\) exactly when their two eigenspaces are \(Q_p\)-perpendicular. Thus
\[
 Q_p(w,1)=\tau q,\qquad \tau=(w,1)^{\mathsf T}Q_p(w,1)>0.
\]
Writing \(q=(q_{\parallel},q_{k+1})\) yields
\[
 a=w-\tau q_{\parallel},\qquad z^2=\tau\bigl(1-\tau |q_{\parallel}|^2\bigr).
\tag{3}
\]
In fact the first \(k\) components of \(Q_p(w,1)\) are \(w-a\), and the last is \(z^2-a\cdot(w-a)\). This proves (3), with \(q_{\parallel}=0\) also allowed. For each sign of \(z\), (3) is a smooth map on the set of \((J,\tau)\) with positive radicand. If \(D\) is not an ellipsoid, the domain for each conjugacy orbit has dimension at most \((k-2)+1=k-1\). By countably many smooth coordinate charts its image has Hausdorff dimension at most \(k-1\). The union over the countably many orbits and the two signs proves the claimed upper bound \(d-2\).

Conversely, when \(D\) is an ellipsoid, the physical cone is one nappe of a nonsingular real quadratic form of signature \((k,1)\). Diagonalize this form in a Euclidean orthonormal frame. Fix the one negative-eigenvalue direction and negate its Euclidean orthogonal complement. This preserves the form **and each nappe**, since it retains the coordinate of the negative direction; it is the required axial involution. In particular there is no rotational-shape constraint on the original ellipsoid in space.

## 3. From sections to the ambient body

For any hyperplane \(H\) through an interior point of \(K\), choose an open \(k\)-dimensional disk in \(H\) which, together with a constant small displacement in one normal direction, is inside \(K\). Taking the highest boundary point along the normal ray through each disk point gives a set of apexes off \(H\) whose orthogonal projections contain the disk. Since projection is Lipschitz this set has Hausdorff dimension at least \(k=d-1\). Thus the all-apex hypothesis, or the stated positive-\(\mathcal H^{d-1}\) hypothesis for each section, makes every such section an ellipsoid by §2.

For completeness one can reconstruct the global quadratic directly from the central sections through the one fixed interior point, translated to \(0\). Let \(r(u)>0\) be the radial length on the \(u\)-ray. On any such section the ellipsoid equation can be normalized as \(Q_H(x)+L_H(x)\le1\) with positive quadratic part and linear part (the origin is interior). For a unit direction in this plane the two line roots are \(r(u),-r(-u)\), so \(Q_H(u)=1/(r(u)r(-u))\) and \(L_H(u)=1/r(u)-1/r(-u)\). These expressions do not depend on the plane. Extend them with degree two and degree one homogeneity, respectively. Every pair of ambient vectors lies in a central cutting hyperplane, so the first expression globally satisfies the quadratic parallelogram identity and the second is additive. Thus they are a global positive quadratic form and a linear form, and their sublevel set is \(K\). This proves \(K\) an ellipsoid. Its converse is immediate from §2.

## 4. Source and nearby distinctions

Morales-Amaya's [v1 abstract and printed pp. 2–3](https://arxiv.org/pdf/2604.06553v1) explicitly use half-turn symmetry. Printed pp. 7–8, proofs of Theorems 3 and 5, infer convergence of the rotated planar sections to the same planar section from invariance of the surrounding cones. An axial symmetry of a cone need not preserve the chosen cutting plane; in the near-coplanar apex limit the ambient cones degenerate and one cannot make this section inference. The triaxial ellipsoid above gives concrete counterexamples, without taking limits.

The condition here concerns the cone through a **prescribed planar section** and allows the apex to vary. It is distinct from older ellipsoid characterizations using centrally symmetric affine sections, shadow boundaries, or cones of all lines from an external point tangent to the **whole body**, as well as from [Bezdek’s 1997 axial symmetry of the planar sections themselves](https://ems.press/content/serial-article-files/45990#page=12) (where arbitrary solids of revolution are also intended). In dimension three any orthogonal \(\pi\)-rotation through the apex is exactly the involution used here; in even ambient dimension this involution reverses orientation so we do not call it a rotation there. Targeted search of the cited preprint, older cone/section characterizations, and projective-symmetry literature did not locate the stated apex-dimension bound or the corrected exact all-apex cone characterization; this does not certify priority.
