# A rigidity theorem for finite Euclidean transplantation of Robin Laplacians

## 1. Statement and prior

Let \(\Omega_1,\Omega_2\subset\mathbb R^d\), \(d\ge2\), be bounded connected Lipschitz polyhedral domains. Here the boundary is the union of finitely many flat polygonal faces, and away from their lower-dimensional intersections each face has one interior side. Let \(H_j\) be the Robin Laplacian defined by the \(H^1(\Omega_j)\) form
\[
a_j(u,v)=\int_{\Omega_j}\nabla u\cdot\overline{\nabla v}
+\beta_j\int_{\partial\Omega_j}u\bar v,\qquad
\beta_j\in\mathbb R\setminus\{0\}.
\]
The inward normal condition is \(\partial_{\nu_{\rm in}}u=\beta_j u\).

A finite Euclidean superposition is an operator \(U:L^2(\Omega_1)\to L^2(\Omega_2)\) of the form
\[
(U f)(y)=\sum_{F\in\mathcal F} a_F(y)\,\widetilde f(Fy),
\tag{1}
\]
where \(\mathcal F\) is a finite set of distinct rigid motions of \(\mathbb R^d\), \(a_F\in L^\infty(\Omega_2)\) are possibly complex, and \(\widetilde f\) is the zero extension. Take \(a_F=0\) off \(F^{-1}\Omega_1\) without changing \(U\). No common tile, matching partition, invertibility, or unitarity is imposed.

**Theorem.** If \(U\) maps \(D(H_1)\) into \(D(H_2)\) and \(H_2 Uf=U H_1f\) there, it is a linear combination, with constant coefficients, of pullbacks by true Euclidean congruences \(F:\Omega_2\to\Omega_1\), and these are allowed only when \(\beta_1=\beta_2\). Conversely each such pullback intertwines the operators. In particular for noncongruent domains there is no nonzero intertwiner of the form (1). If the \(a_F\) are already piecewise constant on a finite polyhedral partition (in particular in the standard tile-transplantation model), the operator-domain inclusion alone implies the same conclusion.

**What this does and does not answer.** [Arendt–ter Elst–Kennedy, *Analytical aspects of isospectral drums*, 2014, §7, Theorem 7.4](https://files.ele-math.com/articles/oam-08-14.pdf#page=22) exclude invertible constant-matrix transplantation between their representative seven-tile warped propellers; their Proposition 7.3 is a computation on those two particular assemblies. Their broader [open question, p. 257](https://files.ele-math.com/articles/oam-08-14.pdf#page=3) asks whether any noncongruent Euclidean domains are Robin-isospectral. The present result rules out a whole standard mechanism, not arbitrary isospectral pairs. [Arendt–Kennedy, *Disjointness-preserving operators and isospectral Laplacians*, 2021, Theorem 6.6](https://ems.press/journals/jst/articles/2856273) address disjointness-preserving unitary intertwiners; a sum (1) need not be disjointness-preserving. The [Gordon–Herbrich–Webb mixed planar examples, §4.1](https://ems.press/content/serial-article-files/12186#page=11) have Neumann or Dirichlet boundary pieces and are not in the nonzero full Robin scope. Their genuine Robin-isospectral Riemannian manifold examples are not Euclidean domains of this class. Focused searches for general finite or piecewise-rigid Euclidean Robin transplantation found no previous exact result at this scope.

## 2. Reduction to constant coefficients on finitely many cells

Take the finite hyperplane arrangement consisting of all supporting hyperplanes of both the output boundary faces and the inverse images \(F^{-1}\) of every input face, for every \(F\in\mathcal F\). For each nonempty coincidence locus \(\{y:Fy=Gy\}\) of distinct motions, include a list of hyperplanes whose intersection is exactly that locus: one if it is a hyperplane, and at least two distinct hyperplanes if it has codimension at least two. In the piecewise-constant case include the hyperplanes of that partition too. The open full-dimensional cells that meet \(\Omega_2\) lie entirely inside \(\Omega_2\), since their interiors do not meet its boundary. On each cell \(F y\) is either entirely in \(\Omega_1\) or entirely out. Its coefficient is already zero in the latter case.

Fix \(y_0\) in a cell with \(Fy_0\in\Omega_1\). Distinct motions have distinct images there. Choose a small ball \(B\ni y_0\) such that \(F(B)\) lies in \(\Omega_1\), separated from all other motion images \(G(B)\). Take a smooth compactly supported input \(f\) equal to 1 near \(F(B)\) and vanishing near all other images. On \(B\), \(Uf=a_F\) and \(U H_1f=0\). Intertwining implies \(\Delta a_F=0\) there in distributions. Repeat with \(f\) equal to each Cartesian coordinate near \(F(B)\); the resulting product with \(a_F\) also has zero Laplacian on \(B\). The product rule gives \(\nabla a_F\cdot \nabla(Fy)_i=0\) for all \(i\). These constant gradients form a basis, so \(a_F\) is constant on \(B\). Thus \(a_F\) is a.e. constant on each open cell. This step is unnecessary under the piecewise-constant hypothesis.

## 3. Local matching, including the two possible reflections

Consider a generic point \(y\) of an interface in one arrangement hyperplane \(L\) with open cells on either side inside \(\Omega_2\), or a generic point of a flat boundary face of \(\Omega_2\). Generic means outside intersections with other arrangement hyperplanes and the finitely many lower-dimensional faces or pulled-back corner sets. If \(F y\) lies on the input boundary, it lies in the interior of a face and \(F(L)\) is its supporting hyperplane. Two motions taking \(y\) to the same input point must agree on \(L\): any proper affine coincidence set not containing \(L\) was excluded by the arrangement and generic choice. At most two distinct motions can agree on \(L\), namely \(F\) and \(F\circ R_L\), where \(R_L\) is reflection in \(L\). Assign coefficient zero to the second motion if it is not present. Choose test inputs supported in a sufficiently small neighborhood of \(Fy\) to isolate these motions from all others in a small neighborhood of \(y\).

If \(Fy\) is interior, choose compactly supported smooth test inputs with independently prescribed value and normal derivative at \(Fy\). If \(Fy\) is on an input face, a smooth test with arbitrary face value and satisfying the Robin condition can be made in a small collar by taking a tangential bump times \(e^{\beta_1 t}\) and an inward-normal cutoff equal to 1 near \(t=0\). The test is supported away from the other input faces. These tests belong to the operator domain by the weak form and integration by parts.

In every case the isolated output is smooth up to \(L\) on each of its occupied sides. At an internal output interface its value and its derivative in one fixed normal direction match on the two sides: \(Uf\in D(H_2)\subset H^1(\Omega_2)\) and \(\Delta Uf\in L^2\) locally give interior \(H^2\), or equivalently the two trace equalities follow by testing distributions across the hyperplane. At an output boundary face it obeys the Robin condition there, by locally integrating the weak form by parts. These trace identities may be evaluated at the given generic point because the one-sided pieces are smooth.

1. **Internal output interface, interior input point.** Write the two motions' coefficients on the two sides as \(a_+,b_+\) and \(a_-,b_-\). Values agree in the two evaluations at the interface, while normal derivatives of the two evaluations are negatives of one another. Independent input value and normal derivative therefore give
\[
a_++b_+=a_-+b_-,\qquad
a_+-b_+=a_--b_-,
\]
so each individual coefficient is unchanged.

2. **Internal output interface, boundary input point.** Choose the plus side so \(F\) maps it into \(\Omega_1\). Only \(F\) can contribute on that side, and only \(F\circ R_L\) on the minus side, since the other evaluations are outside. Let the two coefficients be \(a_+\) and \(b_-\). A test with nonzero trace gives \(a_+=b_-\). Its two normal slopes, in the fixed normal pointing to plus, are \(\beta_1 a_+\) and \(-\beta_1 b_-\) times the common input value, respectively. Thus both coefficients are zero since \(\beta_1\ne0\).

3. **Output boundary face, interior input point.** Both motions can be active on the output interior side, with coefficients \(a,b\). Independent input trace and derivative yield \(a-b=0\) and \(\beta_2(a+b)=0\) from the output Robin condition. Thus both are zero.

4. **Output boundary face, boundary input point.** Exactly one of the two motions maps the interior side to the input interior side. For its coefficient \(a\), the local Robin condition and a test with nonzero trace give \(\beta_1 a=\beta_2 a\).

## 4. Propagation and global classification

The full-dimensional arrangement cells lying in connected \(\Omega_2\) are connected by crossings of their relative facet interiors inside \(\Omega_2\). Indeed, a compact path in the open domain between any two cell interiors can be approximated by a polygonal path in that domain. Choose its finitely many intermediate vertices in small neighborhoods generically so its segments avoid all codimension-at-least-two arrangement strata and cross hyperplanes transversely. This gives only the stipulated generic crossings.

Suppose \(F\) has a nonzero coefficient in one cell. Apply the path property to any other output cell. Until an input boundary is encountered, rule 1 propagates the same coefficient. Rule 2 makes a first generic input boundary encounter impossible from a nonzero side. Thus \(F\) maps all output cell interiors into \(\Omega_1\) and its coefficient is the same nonzero constant on them. In fact \(F(\Omega_2)\subset\Omega_1\): the cell interiors are dense, so every output point maps into \(\overline{\Omega_1}\); an input face or corner point cannot be the image of an output interior point since \(\Omega_1\) is Lipschitz and every input boundary neighborhood contains exterior interior points.

Now \(F(\overline{\Omega_2})\subset\overline{\Omega_1}\), and rule 3 excludes an interior image for every generic output boundary point. By density and closedness \(F(\partial\Omega_2)\subset\partial\Omega_1\). The nonempty open set \(F(\Omega_2)\) is therefore relatively closed in connected \(\Omega_1\) as well, hence equals it. Rule 4 gives \(\beta_1=\beta_2\). This applies to every nonzero coefficient, proving the classification. The converse is immediate by Euclidean invariance of the volume and boundary forms.