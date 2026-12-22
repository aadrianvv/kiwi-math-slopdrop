# The two leading coefficients of the Kaplan–O'Neill counts

We prove both coefficient claims in [Kaplan–O'Neill, *Numerical semigroups, polyhedra, and posets I: The group cone*, Combinatorial Theory 1 (2021), no. 19, printed Conjecture 7.2(a),(b), p. 23](https://escholarship.org/content/qt5b43h4dq/qt5b43h4dq_noSplash_9818b9d898ab4fd8165b8e2f4a07dadb.pdf?t=r96vm0#page=23) (numbered 7.3(a),(b) in [arXiv v4](https://arxiv.org/pdf/1912.03741v4#page=23)). For every finite abelian \(G\) with \(|G|\ge5\), the two highest coefficients of its group-cone count \(L_G(g)\) are constant, with second-to-first ratio \(\binom{|G|-1}{2}\). For every \(m\ge4\), the two highest coefficients of the eventual quasipolynomial \(p_m(g)\) counting genus \(g\) at multiplicity \(m\) are constant, with ratio \(2\binom{m-1}{2}\). In either setting with \(D=|G|-1\) or \(m-1\) and \(D\ge4\), at least the highest \(\lceil D/3\rceil\) coefficients are constant. Consequently, writing \(c_m>0\) for the leading coefficient, for every fixed \(m\ge4\),
\[
 N_m(g+1)-N_m(g)=(m-2)c_m g^{m-3}+O_m(g^{m-4}).
\]
This proves the eventual form of [Kaplan's 2012 Conjecture 7](https://www.math.uci.edu/~nckaplan/research_files/kaplancountingsemigroups.pdf#page=22) for every fixed multiplicity, not its all-genus assertion. It does not claim Kaplan–O'Neill's separate exact-onset clause (c).

Kaplan 2012, Proposition 7, proved the eventual quasipolynomial; [Alhajjar–Russell–Steward 2019, Theorem 4](https://doi.org/10.1007/s00233-019-10028-x) identified the constant leading term, and Kaplan–O'Neill (6.1), Theorem 6.1 and the tables provide its volume formula and special-case data. Small multiplicity formulas and all-genus inequalities in particular cases predate this argument; e.g. [García-Sánchez–Marín-Aragón–Robles-Pérez](https://arxiv.org/abs/1803.06879) give explicit formulas and prove monotonicity at \(m=4,5\), and [Hayan Nam, 2019 dissertation, §§3.2–3.3](https://escholarship.org/uc/item/6bd6v62h) treats Kaplan monotonicity at \(m=4,6\). The unshifted-cone period argument is also an application of [McMullen's face-index period bound](https://doi.org/10.1007/BF01226481): a free unit tangent gives an integral point of grade one in the corresponding face span. We give one direct argument that also handles the nonhomogeneous Kunz polyhedron. [Liu's 2026 result](https://arxiv.org/abs/2611.38230) concerns the total over multiplicities, not the fixed-multiplicity comparison.

## 1. Pole control by face lattices

Let a rational polyhedron \(Q\subset\mathbb R^D\) have recession cone \(C\), and let \(w\) be an integral linear functional strictly positive on \(C\setminus\{0\}\). Write \(F_Q(z)=\sum_{x\in Q\cap\mathbb Z^D}z^{w(x)}\). For any root of unity \(\zeta\), put \(\chi(x)=\zeta^{w(x)}\). The radial estimate as \(r\uparrow1\) is
\[
 |F_Q(r\zeta)|=O((1-r)^{-f_\chi}),\qquad
 f_\chi=\max\{\dim E:\ E\text{ a face of }C,\ 
       \chi|_{\operatorname{span}(E)\cap\mathbb Z^D}=1\}.                 \tag{1}
\]
Include the zero face, so the maximum is defined. In the applications \(F_Q\) is rational with poles at roots of unity, so (1) bounds the actual pole order.

For the proof, a polyhedron of recession dimension \(f\) has at most \(O((g+1)^{f-1})\) lattice points of weight \(g\) when \(f>0\), and a bounded polyhedron has only finitely many points. Indeed it is the Minkowski sum of a bounded polytope and its recession cone (which here is pointed); modulo the rational span of that cone the lattice projects to a discrete lattice, leaving finitely many cosets. In each coset, positivity on the cone bounds the norm by \(O(g+1)\), and a fixed-weight lattice section has rank \(f-1\). This proves (1) when \(\chi\) is trivial on the recession-span lattice, since then \(f_\chi=f\).

Otherwise choose an integral vector \(v\) in that span with \(\chi(v)\ne1\). Then
\[
 (1-z^{w(v)})F_Q(z)=F_Q(z)-F_{Q+v}(z).
\]
Represent \(Q\) by affine inequalities with integral normals. In either difference of point sets, partition by the first inequality of the other polyhedron that fails: for a normal \(a\), this places \(a\cdot x\) in a bounded interval between its two parallel thresholds, with strictness harmless on integer levels. Split it into the finitely many possible equalities \(a\cdot x=j\). Earlier nonfailed tests add only parallel inequalities already present. The recession cone of each nonempty piece is therefore the old cone cut by \(a\cdot x=0\). The threshold changed, so \(a\cdot v\ne0\); since \(v\) is in the old span, this is a proper face. Apply induction on recession dimension to each piece and divide by \(1-z^{w(v)}\), nonzero at \(\zeta\). This proves (1).

In particular, suppose \(C\) is full-dimensional in \(\mathbb R^D\), every defining row touches at most \(b\) coordinates, and \(w(x)=\sum_i x_i\). A face of codimension \(k\) has its span cut out by \(k\) linearly independent active rows. If \(bk<D\), there is an unused coordinate; its unit vector is in the span, at weight one. Thus for \(\zeta\ne1\) the pole order is at most \(D-\lceil D/b\rceil\). For an eventual quasipolynomial of degree \(D-1\), partial fractions at roots of unity show that its top \(\lceil D/b\rceil\) terms are constant: a pole of order \(j\) at \(\zeta\) yields \(\zeta^{-g}\) times a polynomial of degree at most \(j-1\). A polynomial part of the generating function affects only finitely many values.

## 2. Reciprocity and its first two coefficients

For a full-dimensional pointed rational cone \(C\) with positive grading as above and rational translation \(s\), cone reciprocity gives
\[
 F_{s+C}(z^{-1})=(-1)^D F_{-s+C^\circ}(z).                              \tag{2}
\]
For completeness, choose a rational simplicial triangulation and a generic vector in \(C^\circ\), avoiding all simplicial facet spans. A point an infinitesimal step along that vector lies in the interior of a unique simplicial piece; this partitions \(C\) by half-open cones. Using the opposite vector partitions \(C^\circ\) with all open/closed facets reversed. In a simplicial piece generated by integral \(u_i\), the numerator is the lattice generating polynomial of \(s+\sum_i I_i u_i\), with \(I_i=[0,1)\) or \((0,1]\) according to its facet convention, and denominator \(\prod_i(1-z^{w(u_i)})\). Reflection \(y\mapsto\sum_i u_i-y\) interchanges the numerator parallelepipeds for the opposite convention and shift; replacing \(z\) by \(z^{-1}\) inverts each denominator factor with a minus sign. Summation gives (2). This also proves rationality and root-of-unity poles for the translated cones used below.

Suppose \(F(z^{-1})=(-1)^D z^R F(z)\), the two leading constituent coefficients are constants \(A>0,B\), and the degree is \(D-1\). Expanding \(H(t)=F(e^{-t})\) at \(t=0\) gives
\[
 H(t)=(D-1)!A\,t^{-D}+(D-2)!B\,t^{-D+1}+O(t^{-D+2}).
\]
This follows by differentiating \(1/(1-e^{-t})=t^{-1}+O(1)\) for the two monomial sequences, and by summing the lower-order error. Comparing the second Laurent terms in \(H(-t)=(-1)^De^{-Rt}H(t)\) yields
\[
 B/A=R(D-1)/2.                                                        \tag{3}
\]

## 3. Application to the group cone and character translates

For \(D=|G|-1\), use the coordinates indexed by \(a\ne0\) with \(x_0=0\). The cone \(C=C(G)\) is defined by the rows \(\ell_{a,b}(x)=x_a+x_b-x_{a+b}\ge0\), for \(a,b,a+b\ne0\). These inequalities imply all coordinates are nonnegative if \(|G|\ge3\). For an element \(a\) of order \(q\ge3\), the repeated-sum bounds \(x_{2a}\le2x_a\), \(x_{-a}\le(q-1)x_a\) and \(x_a\le x_{2a}+x_{-a}\) give this. For order two, take any \(b\notin\{0,a\}\), add \(x_a+x_b\ge x_{a+b}\) to \(x_a+x_{a+b}\ge x_b\). Thus \(C\) is pointed and the total grade is positive on its nonzero points. The all-ones vector \(\mathbf 1\) has every row value one, so \(C\) is full-dimensional and its interior requires strict inequalities in every displayed row. Every row touches at most three coordinates. Section 1 applies with \(b=3\).

More generally, for a character \(G\to\mathbb Q/\mathbb Z\), let \(\delta_a\in[0,1)\) be its real representatives. Write \(P_\delta=C-\delta\) and \(e_a=\mathbf 1_{\{\delta_a\ne0\}}\). Every \(\ell_{a,b}(\delta)\) is integral. Hence
\[
 (C^\circ-\delta)\cap\mathbb Z^D
   = \mathbf 1+\bigl(P_\delta\cap\mathbb Z^D\bigr);
\]
the equality simply replaces each strict integer inequality by its threshold increased by one. The coordinate permutation \(J:a\mapsto-a\) preserves the cone, grade, and lattice, and \(J\delta=e-\delta\). Applying (2) to \(s=-\delta\), then using this permutation and the interior shift, gives
\[
 F_{P_\delta}(z^{-1})=(-1)^D z^{D+w(e)}F_{P_\delta}(z).                 \tag{4}
\]
The two leading coefficients are constant when \(D\ge4\) by Section 1. Their ratio from (3) is \((D+w(e))(D-1)/2\). This includes the unshifted cone (\(\delta=0\)), proving (a), and every character translate of every such group cone. The leading coefficient is positive (a full-dimensional cone cuts a positive-volume grade-one section; shifting its apex does not change the leading volume). Existence of the unshifted degree \(D-1\) quasipolynomial is ordinary Ehrhart theory; for the translates the rational functions in (2) and the same volume argument give the eventual version.

## 4. Pass from the relaxed cone to fixed multiplicity; the endpoint \(m=4\)

For \(G=\mathbb Z_m\), take the faithful character \(\delta_i=i/m\). The relaxed Kunz polyhedron is \(P_\delta\): its lattice points are the Kunz vectors of numerical semigroups containing \(m\), with genus \(w(x)\); fixed multiplicity \(m\) means every coordinate \(x_i\ge1\). This is [Kaplan–O'Neill, Definition 4.2 and Theorems 4.4, 4.6](https://escholarship.org/content/qt5b43h4dq/qt5b43h4dq_noSplash_9818b9d898ab4fd8165b8e2f4a07dadb.pdf?t=r96vm0#page=11). Also \(x_i\ge0\) for an integral point of \(P_\delta\), since \(x_i+\delta_i\ge0\).

For each removed slice \(x_i=0\), the recession cone is \(C\cap\{x_i=0\}\). If \(x_i=0\) in \(C\), subadditivity now extends to all pairs (the previously omitted zero-sum inequality holds by nonnegativity), so \(x\) vanishes on the subgroup generated by \(i\) and is constant on its cosets: adding either sign of a subgroup element cannot raise a coordinate. This recession cone has dimension at most \(m/|\langle i\rangle|-1\le\lfloor m/2\rfloor-1\). For \(m\ge4\) this is at most \(D-2\). The counting bound in Section 1 shows that these slices cost at most \(O(g^{D-3})\) points at genus \(g\) (bounded slices eventually vanish). Hence the top two coefficients are unchanged. The stronger top \(\lceil D/3\rceil\) constancy for the actual count follows directly from (1) on the strict Kunz polyhedron, which has the same recession cone \(C\). Here \(w(e)=D\) and (4) gives the second-to-first ratio \(D(D-1)\) of the relaxed count, hence also of \(p_m\), for \(m\ge5\).

For completeness the case \(m=4\) in (b) is also covered. Write the relaxed coordinates as \((a,b,c)\) of sum \(g\). They obey \(b\le2a,\ b\le2c+1,\ c\le\lfloor g/2\rfloor,\ a\le\lceil g/2\rceil\). Substitute \(u=\lceil g/2\rceil-a,\ v=\lfloor g/2\rfloor-c\), so \(b=u+v\). The bounds are \(3u+v\le2\lceil g/2\rceil,\ u+3v\le2\lfloor g/2\rfloor+1\), with \(u,v\ge0\). They imply \(a,c\ge0\) on integer points (including \(g=0,1\)). Swap \(u,v\) in the odd case: for every \(g\ge0\) this is exactly the integer count with \(3u+v\le g,\ u+3v\le g+1,\ u,v\ge0\). Its recession cone in \((u,v,g)\) has grade-one integral tangent vectors in every facet span: use \((0,0,1)\) for coordinate facets, \((0,1,1)\) for \(3u+v=g\), and \((1,0,1)\) for \(u+3v=g\). Thus (1) now bounds all nontrivial poles by order one. Both top coefficients are constant. Equation (4) still holds for the original relaxed count and gives the ratio \(6\) by (3). The removed slices cost \(O(1)\) here and do not change it.

The same-argument first difference follows from \(N_m(g)=c_m g^{m-2}+(m-1)(m-2)c_m g^{m-3}+O_m(g^{m-4})\). It is eventually positive. The elementary cases \(m=2,3\) are already nondecreasing by the known exact formulas (or direct genus slices).