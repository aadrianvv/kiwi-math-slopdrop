# Zero-free Bergman kernels on bounded simplicial logarithmic Reinhardt domains

Research draft, 17 December 2026. Independently proof-checked. Targeted searches located the subcases and formula precedents credited below, but no matching full classification.

For an invertible real \(d\)-by-\(d\) matrix \(B\), suppose \(B^{-1}\) is entrywise nonnegative. Let
\[
 \Omega_B^*=\{z\in(\mathbb C^*)^d:B\log |z|<0\}.
\tag{1}
\]
Equivalently one can take the domain \(\Omega_B\) defined by the strict inequalities \(\prod_i|z_i|^{B^+_{ji}}<\prod_i|z_i|^{B^-_{ji}}\), allowing any coordinate hyperplanes admitted by those inequalities, with \(0^0=1\). This includes the usual integer monomial polyhedra with \(d\) simplicial inequalities. The inverse-matrix hypothesis is exactly boundedness of (1): if \((B^{-1})_{ij}<0\), send the \(j\)-th coordinate of \(B\log|z|\) to minus infinity with the others fixed negative. Under the hypothesis, (1) is contained in the punctured unit polydisk.

**Theorem.** The Bergman kernel of \(\Omega_B^*\), or of \(\Omega_B\), is zero-free if and only if a positive rescaling of the rows of \(B\) is a matrix in \(\mathrm{GL}_d(\mathbb Z)\). Equivalently the lattice \(B^{-T}\mathbb Z^d\) is rectangular in these coordinates, i.e. a product of one-dimensional discrete lattices. In particular for an integer defining matrix, divide each row by the gcd of its entries; the answer is exactly whether the resulting primitive-row determinant is \(\pm1\). The theorem allows arbitrary real row ratios, not just finite quotients. For upper-triangular normalized matrices describing Hartogs chains or other triangular monomial inequalities with diagonal one, it reduces to requiring every off-diagonal exponent to be an integer. This is not a classification for non-simplicial logarithmic polyhedra.

## 1. Exponential series for the kernel in a logarithmic lift

Write \(\Gamma=B^{-T}\mathbb Z^d\) and \(\Gamma_+=\Gamma\cap(0,\infty)^d\). The domain in (1) is Reinhardt and connected. Laurent monomials are the complete orthogonal set of torus characters in its Bergman space (the usual Laurent/Fourier expansion on a logarithmically convex Reinhardt domain). For a monomial of integer exponent \(m\), integration in \(x=\log|z|\) followed by \(y=-Bx\in(0,\infty)^d\) gives
\[
 \|z^m\|^2=(2\pi)^d|\det B|^{-1}\int_{(0,\infty)^d}
            e^{-2v\cdot y}\,dy
       =\frac{\pi^d}{|\det B|}\prod_{i=1}^d v_i^{-1},
 \quad v=B^{-T}(m+\mathbf1)\in\Gamma_+.
\]
If any \(v_i\le0\) the integral diverges. Thus, with \(s_i=z_i\bar\zeta_i\), the kernel at \(z,\zeta\) is
\[
 \frac{|\det B|}{\pi^d}\prod_i s_i^{-1}\,{\cal K}(B\log s),\qquad
 {\cal K}(w)=\sum_{v\in\Gamma_+}\Big(\prod_i v_i\Big)e^{v\cdot w},
 \qquad \Re w_i<0 .
\tag{2}
\]
This is independent of choices of logarithms on the physical coordinates, since at \(w=B\log s\), \(v\cdot w=(m+\mathbf1)\cdot\log s\). The series on the tube converges absolutely and uniformly on compact subsets. Indeed the number of lattice points of \(\Gamma\) in a Euclidean ball grows at most polynomially, and \(\prod_i v_i=O((1+\|v\|)^d)\) while \(e^{v\cdot\Re w}\le e^{-c\|v\|}\) on any such compact set. The same argument proves uniform convergence of any similar series below with a fixed strictly positive linear cost.

Conversely, every \(w\) in this tube is realized: take \(s=\exp(B^{-1}w)\), choose the indicated logarithm of \(s\), and realize \(s=z\bar\zeta\) by taking \(|z_i|=|\zeta_i|=|s_i|^{1/2}\) and matching the phases. Both points are in \(\Omega_B^*\), because their log moduli have \(B\)-image \(\Re w/2<0\). Thus a zero of \({\cal K}\) anywhere on the logarithmic lift is an actual kernel zero, not a statement about a branch outside the domain. The set \(\Gamma_+\) is nonempty: any point sufficiently far inside the positive orthant has a lattice point at uniformly bounded distance by a compact fundamental cell.

## 2. A tradeoff between positive lattice points forces zeros

Suppose \(\Gamma_+\) has no componentwise minimum. Pick \(d^{(0)}\in(0,\infty)^d\) so that \(d^{(0)}\cdot v\) for distinct lattice points \(v\in\Gamma_+\) are distinct (avoid the countably many proper equality hyperplanes). This cost attains a unique minimum at \(v^{(0)}\), since its sublevel sets contain finitely many lattice points. As \(v^{(0)}\) is not a componentwise minimum, there exist an index \(j\) and \(v^{(1)}\in\Gamma_+\) with \(v^{(1)}_j<v^{(0)}_j\). Increase the coefficient of coordinate \(j\), keeping the others fixed, until it first ties another minimizer. This occurs at a finite positive increment, since eventually \(v^{(1)}\) beats \(v^{(0)}\). More explicitly, on any fixed compact parameter interval only finitely many points can minimize, because their costs are at most the bounded costs of \(v^{(0)}\) and the original positive coefficients are lower bounds; their affine costs have a first breakpoint. At that breakpoint the minimizers have at least two distinct \(j\)-coordinates, because a point of equal \(j\)-coordinate cannot newly tie an initially distinct cost.

Let \(d^*\) be this positive cost vector, \(h\) its minimum, and \({\cal M}\) the finite set of minimizers. Put \(w_i=d_i^*\log t\) for \(i\ne j\), \(w_j=d_j^*\log t+s\), with real \(t\downarrow0\). On each compact complex \(s\)-set these points lie in the tube eventually. Then
\[
 t^{-h}{\cal K}(w)\ \longrightarrow\
  f(s)=\sum_{v\in{\cal M}}\Big(\prod_i v_i\Big)e^{v_j s}
\tag{3}
\]
locally uniformly. Indeed each term is \((\prod v_i)t^{d^*\cdot v-h}e^{v_j s}\). For \(t\le t_0<1\) it is dominated by the term with \(t_0\), and \(t_0\) can be chosen so small on a given compact \(s\)-set that all coordinates of \(d^*\log t_0+(\sup\Re s)e_j\) are strictly negative. The majorant is summable by the lattice count from §1.

Combining equal exponents, \(f\) has at least two distinct real exponential frequencies with positive coefficients. A zero-free entire function of finite order at most one must be \(e^{as+b}\) by the Hadamard factorization theorem. This is impossible here: along the positive and negative real axes \(\log f(x)/x\) tends respectively to the maximum and minimum frequencies, and these differ. Thus \(f\) has a complex zero. Hurwitz on a small disk around such a zero, within a fixed compact \(s\)-set, gives a zero of the normalized kernel for sufficiently small \(t>0\). This proves the assertion in the no-minimum case.

## 3. A dense coordinate projection implies there is no minimum

An additive subgroup of \(\mathbb R\) is either discrete or dense. If the projection of \(\Gamma\) onto coordinate \(j\) is dense, the dual lattice \(\Gamma^*=\{\xi:\xi\cdot v\in\mathbb Z\ \forall v\in\Gamma\}\) has no nonzero vector on the \(j\)-axis. In the hyperplane \(x_j=0\), choose \(u_i>0\) for \(i\ne j\) so that \(u\cdot\xi\ne0\) for every nonzero dual lattice vector. Such a choice avoids a countable union of proper hyperplanes, all proper by the observation on axis-supported vectors. The continuous ray \(t u\) is equidistributed modulo \(\Gamma\) as \(t>0\) increases, by the Weyl criterion on the torus: the average of each nonconstant dual character is \(T^{-1}\int_0^T e^{2\pi i t\,\xi\cdot u}dt\to0\).

Given \(\varepsilon>0\), approximate the point \(-(\varepsilon/2)e_j\) modulo \(\Gamma\) within distance \(\varepsilon/4\) by \(t u\) for arbitrarily large \(t\). Thus for some \(v\in\Gamma\) the difference \(tu-v\) is within \(\varepsilon/4\) of \(-(\varepsilon/2)e_j\). Then \(v_j\in(\varepsilon/4,3\varepsilon/4)\) and all other coordinates of \(v\) are strictly positive for sufficiently large \(t\). Hence the infimum of the positive-lattice \(j\)-coordinate is zero and is not attained. By §2 the kernel has zeros.

## 4. Finite axis-period reduction in the remaining case

We may now assume \(\Gamma_+\) has a componentwise minimum and every coordinate projection is discrete. Since \(\Gamma\) is of full rank, every projection has a positive step. The lattice is thus finite index inside the product of its discrete coordinate projections, so along every axis \(j\) it has a least positive period \(q_j\). Scale each lattice coordinate by \(q_j^{-1}\) and replace the dual tube coordinate by \(q_j w_j\). This does not change zero-freeness (the kernel series changes only by the constant product of the scaling factors). We can assume the rescaled lattice \(\Lambda\) contains \(\mathbb Z^d\), and no axis contains a lattice vector of positive coordinate strictly less than one. It is a finite extension of \(\mathbb Z^d\). Use a common denominator \(M\ge1\) for \(\Lambda/\mathbb Z^d\).

For \(h\in H=\Lambda/\mathbb Z^d\), denote its representative with \(0<\alpha_i(h)\le1\) by \(\alpha(h)\). The mapping that forgets any one coordinate on \(H\) is injective: different residues with identical remaining coordinates would yield a fractional axis vector by subtracting appropriate integers. All positive points in each class are \(\alpha(h)+\mathbb Z_{\ge0}^d\). Let \(u_i=e^{w_i/M}\) for the new tube coordinates. Up to the nonvanishing denominator \(\prod_i(1-u_i^M)^2\), (2) becomes the finite polynomial
\[
 {\cal P}(u)=\sum_{h\in H}
   \prod_{i=1}^d u_i^{M\alpha_i(h)}
          [\alpha_i(h)+(1-\alpha_i(h))u_i^M],\qquad 0<|u_i|<1 .
\tag{4}
\]
This is just summing \(\sum_{m\ge0}(\alpha_i+m)e^{(\alpha_i+m)w_i}\) in each class. Every point of the punctured unit polydisk in (4) is obtained from some tube point, by a complex logarithm. If \(H\) is trivial, (4) is a monomial and the kernel is zero-free. Suppose \(H\) is not trivial. Its coordinatewise minimum \(\alpha^*\) is among the representatives, since subtracting a positive integer from an individual coordinate greater than one preserves positivity and lattice membership. Each minimum coordinate is \(1/m_j\) if the finite \(j\)-coordinate projection of \(H\) has order \(m_j\), including minimum one if the projection is trivial.

Fix a coordinate \(j\) with \(m_j\ge2\). In (4) set all \(u_i=T\), \(i\ne j\), and divide by \(T^{M\sum_{i\ne j}\alpha_i^*}\). This produces a polynomial \({\cal P}_j(T,u)\) in \(T\) and the free coordinate \(u=u_j\): the exponents in \(T\) are nonnegative integers. At \(T=0\), projection injectivity implies that only \(\alpha^*\) contributes, so the polynomial in \(u\) is a positive nonzero constant times
\[
 u^{M/m_j}[\,m_j^{-1}+(1-m_j^{-1})u^M\,].
\tag{5}
\]
If some coordinate order \(m_j\ge3\), (5) has a nonzero root in \(|u|<1\), and Rouché gives the desired zero of (4) for small positive \(T\).

Otherwise every nontrivial coordinate projection has order two. Fix any such \(j\) and \(u_0\) with \(u_0^M=-1\). This is a simple zero of (5). The analytic implicit function theorem gives a root branch \(u(T)\), \(u(0)=u_0\), of \({\cal P}_j(T,u)\). The branch is nonconstant. For every small positive real \(T\), evaluating at \(u_0\) kills all terms with \(\alpha_j(h)=1/2\), whereas each term with \(\alpha_j(h)=1\) is strictly negative: \(u_0^M=-1\) and the other factors are positive real. There is at least one latter term, the trivial class. Thus \({\cal P}_j(T,u_0)\ne0\). The image of the nonconstant branch on any small complex disk about \(T=0\) is open and contains \(u_0\) on the unit circle. Some sufficiently small \(T\ne0\) therefore gives \(0<|u(T)|<1\), with \(0<|T|<1\) in the other coordinates. This is the required zero. The finite lattice case is complete.

## 5. Defining matrices, filled coordinate planes, and prior comparison

Rectangularity of \(\Gamma=B^{-T}\mathbb Z^d\) is equivalent to \(D B\in\mathrm{GL}_d(\mathbb Z)\) for some positive diagonal \(D\), by applying \(D^{-1}\) to the lattice. In particular for integer \(B\), \(q_j\) prior to normalization is the reciprocal of the gcd of the entries in the \(j\)-th row, since \(q_j B^T e_j\) is its least integer rescaling. The resulting matrix \(DB\) has the primitive integer rows. In the rectangular case the corresponding monomial biholomorphism takes (1) to the punctured unit polydisk, whose Bergman kernel has no zeros.

Any coordinate hyperplanes present in \(\Omega_B\) but missing from \(\Omega_B^*\) are removable for square-integrable holomorphic functions: locally a polydisk and a Laurent expansion in the missing coordinates show that the negative Laurent powers cannot be square integrable, so the functions extend. The Bergman spaces and kernels therefore agree by restriction. A zero inside \(\Omega_B^*\) is still a zero inside \(\Omega_B\). Conversely, in the rectangular case write \(C=DB\in\mathrm{GL}_d(\mathbb Z)\) and \(\tau_j=s^{C_{j\cdot}}\). The kernel on \(\Omega_B^*\) is
\[
 \frac1{\pi^d}
 \frac{\prod_i s_i^{(\sum_j C_{ji})-1}}
      {\prod_j(1-\tau_j)^2}.
\]
If \(\Omega_B\) contains a point with coordinate \(i=0\), column \(i\) of \(C\) must be nonnegative, otherwise a strict defining inequality would have right-hand side zero. Its sum is at least one. At a point in \(\Omega_B\) with that coordinate zero and all others nonzero (obtain one by openness), the kernel on the diagonal stays strictly positive; the displayed expression, whose denominators extend there with \(|\tau_j|<1\), shows that the column sum is exactly one. Hence there is no numerator zero on any allowed coordinate hyperplane and the expression extends without zeros. For the bound on denominators on an arbitrary pair in the completed domain, \(\tau_j\) factors into the two monomials at the two points, each of modulus \(<1\) by the strict inequality; negative exponents occur only in always nonzero coordinates. This proves the full stated equivalence.

For precise priority: Chakrabarti–Cinzori–Gaidhane–Gregory–Wright [*Bergman kernels of Monomial Polyhedra*](https://arxiv.org/abs/2308.05834) give rational kernel formulas for integer defining matrices via finite quotients; no general zero-locus classification is stated there. Almughrabi [*Bergman kernels of two dimensional monomial polyhedra*](https://arxiv.org/abs/2303.14268), and Bender–Chakrabarti–Edholm–Mainkar's quotient framework are also kernel/formula predecessors. Edholm–Mathew [Math. Z. 2026, DOI 10.1007/s00209-026-04059-8](https://doi.org/10.1007/s00209-026-04059-8), Question (Q1), ask the exact two-dimensional question for \(1<\gamma<2\) and construct some rational zeros; their introduction explicitly notes the more general issue of when taking quotients of zero-free domains produces kernel zeros. The Hartogs classification has since been proved for rational exponents by [Deng–Fu, arXiv:2611.07480](https://arxiv.org/abs/2611.07480) and for all positive exponents by [Qian Fu, arXiv:2611.15406](https://arxiv.org/abs/2611.15406), phrased there as zero-free iff \(\gamma\) is reciprocal to a positive integer. Our result includes but does not claim first resolution of that subcase. In fact in rational dimension two, an integer unimodular coordinate change puts one primitive row in the form \((0,1)\); a sign and integer shear put the other in the form \((m,-b)\), \(m,b>0\), \(\gcd(m,b)=1\). This is the rationals-only Hartogs case \(\gamma=m/b\), so rational dimension two is also covered by the November work via this reduction. A Hartogs kernel zero on the filled axis persists off that axis: the one-variable product-coordinate kernel at zero for the inner product coordinate is not identically zero (its diagonal values are positive), so perturbing the inner coordinate off zero preserves a nearby outer-coordinate zero by Rouché’s theorem. Jong-Do Park [JMAA 2018](https://doi.org/10.1016/j.jmaa.2017.12.002) gives kernels for integer-powered 3D Hartogs triangles and proves zeros for particular families. The proposed new result is the exact classification for all bounded simplicial logarithmic Reinhardt domains of arbitrary dimension and arbitrary real defining matrices, by the positive-lattice tradeoff and residue argument above. It does not claim an unrestricted Lu Qi-Keng classification.