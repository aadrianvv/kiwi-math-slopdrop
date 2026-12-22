# Coaxial circle, square, hexagon and octagon, and a near-round four-section theorem

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

Álvarez Paiva's [January 2014 question](https://mathoverflow.net/questions/153824/an-open-problem-in-convex-geometry) asks whether some four centrally symmetric plane bodies cannot be realized, up to separate linear equivalences, as central sections of a single centrally symmetric three-dimensional body. The question refers to Rolewicz's 1966 paper, and specifically asks whether a circle, a square, a regular hexagon and a regular octagon can be realized together. We give an explicit affirmative answer to that named feasibility test, even with a common axis. In addition, **every sufficiently near-Euclidean quadruple is compatible**, even on any fixed four distinct two-planes in general position. These statements do not answer the main existence question for arbitrary four prescribed shapes.

## 1. The named quartet on one axis

Put \(t=\sqrt2-1\) and \(A=2-3\sqrt3/4\). Define \(K\subset\mathbb R^3\) by
\[
 x^2+y^2\le1,\qquad |x|+|z|\le1,\qquad
 |3y/4+A z|\le1,\qquad
 |\pm t x+2y/3-z/(3t)|\le1
 \tag{1}
\]
where the last condition is imposed for both signs. It is a compact convex body with interior, centrally symmetric about 0 (the cylinder bounds \(x,y\), the second constraint bounds \(z\), and all are strict at 0). Our four planes have linear coordinates \((x,u)\) given by
\[
 (x,u,0),\quad (x,u/3,u),\quad (x,u,u/\sqrt3),\quad (x,u,-t u).
 \tag{2}
\]
They are distinct and all contain the \(x\)-axis.

The desired standard polygons in \((x,u)\)-coordinates are
\[
\begin{array}{ll}
Q_4:& |x|+|u|\le1,\\
Q_6:& |x|+|u|/\sqrt3\le1,\quad 2|u|/\sqrt3\le1,\\
Q_8:& |x|+t|u|\le1,\quad t|x|+|u|\le1.
\end{array}
\]
Indeed their vertices respectively are \((\pm1,0),(0,\pm1)\); \((\pm1,0),(\pm1/2,\pm\sqrt3/2)\); and \((\pm1,0),(0,\pm1),(\pm1/\sqrt2,\pm1/\sqrt2)\). All lie in the unit disk. The coordinate maps (2) are not required to preserve the ambient Euclidean metric.

On the first plane the cylinder imposes precisely the disk; the remaining constraints do not cut it, since \(t^2+4/9<1\). On the second, third and fourth planes respectively, the second constraint of (1) gives the first defining constraint of \(Q_4,Q_6,Q_8\). For \(Q_6\) the third constraint of (1) becomes \(2|u|/\sqrt3\le1\), and for \(Q_8\) the pair of last constraints becomes \(t|x|+|u|\le1\). It remains to check the nondefining inequalities:
- The cylinder is automatic on each polygon, since the coordinate \(y\) is either \(u\) or \(u/3\), and the normalized polygon is in the disk.
- On \(Q_4\) the coefficient of \(u\) in the third constraint is \(\tfrac14+A=(9-3\sqrt3)/4\in(0,1)\), while in the last constraints it is \(2/9-1/(3t)\) of absolute value below 1. Their \(x\)-coefficients are \(t<1\) in absolute value. Vertex evaluation suffices.
- On \(Q_6\) the last constraints have coefficient \(b=2/3-1/(3t\sqrt3)\) of \(u\), with \(0<b<2/3\). On its vertices the absolute values are bounded by \(\max\{t,t/2+\sqrt3 b/2\}<1\) (use \(t<1/2\) and \(\sqrt3/3<3/4\)).
- On \(Q_8\) the third constraint has coefficient \(3/4-tA\in(0,1)\), and \(|u|\le1\).

Thus the sections are exactly the four prescribed types. The signs in (1) reflect that the octagon plane runs with opposite \(z\)-slope to the hexagon plane; only the first of the three polytopal sections uses the transverse shrink \(y=u/3\).

## 2. All sufficiently near-Euclidean quadruples

**Theorem.** Fix distinct planes \(E_1,\ldots,E_4\) in Euclidean \(\mathbb R^3\) through 0, no three sharing a line. There exists \(\varepsilon_0>0\) depending only on the planes such that any four real normed planes whose Banach–Mazur distances from the Euclidean plane are at most \(1+\varepsilon_0\) embed linearly isometrically into a common three-dimensional normed space, with images \(E_i\). No smoothness or strict convexity of the given norms is required.

First put each norm on its intended \(E_i\) by a linear identification and positive scaling with \(N_i\) uniformly near \(|\cdot|\):
\[
 (1-\varepsilon)|w|\le N_i(w)\le(1+\varepsilon)|w|.
\]
This is possible with arbitrarily small \(\varepsilon\) by choosing the Banach–Mazur neighborhood sufficiently small. Work in each plane separately and take representatives \(u_1,u_2,u_3\) of unit Euclidean length along its three different intersection lines. For a symmetric endomorphism \(S:E_i\to E_i\) set
\[
 F_j(S)=N_i((I+S)u_j)-1,\qquad L(S)_j=\langle u_j,S u_j\rangle .
\]
The linear map \(L:\operatorname{Sym}(E_i)\to\mathbb R^3\) is invertible: a nonzero homogeneous quadratic on a plane has at most two distinct zero lines. Uniformly for small \(S\), Taylor expansion of the *Euclidean* norm and the above comparison (not differentiation of \(N_i\)) give
\[
 F(S)=L(S)+O(\|S\|^2+\varepsilon).
\]
For some fixed \(C\) large enough and all small \(\varepsilon\), the continuous map \(S\mapsto S-L^{-1}F(S)\) maps the closed ball \(\|S\|\le C\varepsilon\) into itself. Brouwer gives a fixed point and hence \(F(S)=0\). Replacing \(N_i(w)\) by \(N_i((I+S)w)\) therefore makes every intersection-line Euclidean unit vector a norm-unit vector, without changing the planar isometry type; the new norm remains uniformly \(1+O(\varepsilon)\)-close to Euclidean.

Here is the geometric extension step. It works for a finite family of planes with no three sharing a line and arbitrary already consistent near-round bodies, not just four. Denote the normalized planar unit balls by \(K_i\) and put \(K=\operatorname{conv}\bigcup_i K_i\). This is compact, symmetric and full-dimensional. We show every \(x\in\partial_{E_i} K_i\) still has a supporting functional on \(K\) of value 1. It then follows that \(K\cap E_i=K_i\): any point beyond \(x\) on the same ray violates that functional.

Let \(\hat x=x/|x|\), and let \(\ell_i\in E_i\) represent a supporting functional on \(K_i\) with \(\ell_i\cdot x=1\). Here and below Euclidean vectors represent functionals via the inner product. The near-round bounds imply \(|\ell_i|\le 1+O(\varepsilon)\) and \(\ell_i\cdot\hat x\ge1-O(\varepsilon)\). Hence \(|\ell_i-\hat x|=O(\sqrt\varepsilon)\), uniformly in \(x,i\). Every common oriented unit intersection vector \(u\in E_i\cap E_j\) has \(\|\operatorname{pr}_{E_k}u\|<1\) for each \(k\notin\{i,j\}\), by the no-three-line assumption. Since there are only finitely many such oriented unit vectors and pairs, the gaps are bounded below by a fixed \(\gamma>0\). Also the linear operation extending two restrictions which agree on \(E_i\cap E_j\) to a functional on \(E_i+E_j=\mathbb R^3\) has bounded norm, uniformly over the finite set of pairs.

Choose small disjoint Euclidean spherical neighborhoods (of fixed radius \(\eta\)) of the oriented intersection vectors in each \(E_i\). If \(\hat x\) is outside all such neighborhoods in \(E_i\), compactness gives \(\|\operatorname{pr}_{E_j}\hat x\|\le1-\gamma_\eta\) for every \(j\ne i\), for some fixed \(\gamma_\eta>0\). On these planes \(\ell_i\), regarded as an ambient vector, has dual norm strictly below 1 once \(\varepsilon\) is small: its projected Euclidean norm is at most \(1-\gamma_\eta+O(\sqrt\varepsilon)\), and \(K_j\) is contained in the Euclidean ball of radius \(1+O(\varepsilon)\). Thus \(\ell_i\) already supports \(K\).

Otherwise choose the oriented unit vector \(u\in E_i\cap E_j\) whose spherical neighborhood contains \(\hat x\); the orientation is chosen near \(\hat x\), not arbitrarily. It is the same norm-unit boundary point in \(K_i,K_j\). Choose a supporting functional \(v_j\) for \(K_j\) at \(u\) of value 1, and set \(\ell_j=(\ell_i\cdot u)v_j\). This functional has dual norm at most 1 in \(E_j\) because \(|\ell_i\cdot u|\le1\); it agrees with \(\ell_i\) along their shared line. As above \(|v_j-u|=O(\sqrt\varepsilon)\). Since \(|\ell_i-u|=O(\eta+\sqrt\varepsilon)\), also \(\ell_j\) differs from \(u\) by at most \(O(\eta+\sqrt\varepsilon)\). Their unique common extension \(\ell\) to \(\mathbb R^3\) therefore satisfies
\[
 |\ell-u|\le C_{\mathrm{planes}}(\eta+\sqrt\varepsilon).
\]
Choose \(\eta\) small first so this is bounded by \(\gamma/4\) up to the \(O(\sqrt\varepsilon)\) term, and then choose \(\varepsilon\) small. On either remaining plane \(E_k\), the projected norm of \(\ell\) is at most \(1-\gamma/2\); as before its maximum on \(K_k\) is less than 1. On \(K_i\) it supports with value 1 at \(x\), and on \(K_j\) it has dual norm at most 1 by construction. This finishes the proof.

**Scope and source.** The exact older context is S. Rolewicz, *Plane sections of centrally symmetric convex bodies*, Israel J. Math. **4** (1966), 135–138, as identified in the primary [Álvarez Paiva question](https://mathoverflow.net/questions/153824/an-open-problem-in-convex-geometry), which has no posted solution. The 1966 coaxial obstruction concerns *some* triples and does not conflict with the explicit feasible quartet. The generic-plane hypothesis is important to the near-round extension argument; the exact example in §1 has a different arrangement. Targeted searches for the circle–square–hexagon–octagon tuple and for a Banach–Mazur neighborhood theorem for four planar norms, including the two research repositories, did not reveal an exact prior. No assertion about all quadruples or surrounding rank is made.
