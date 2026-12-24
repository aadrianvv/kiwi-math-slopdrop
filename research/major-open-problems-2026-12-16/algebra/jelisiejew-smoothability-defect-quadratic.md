# Quadratically large smoothability defect

Research manuscript, 19 December 2026 UTC. [Jelisiejew's Problem XXXV](https://arxiv.org/pdf/2307.08777v2#page=14), posed in 2023 and published in 2024, asks in particular whether the smoothability defect can exceed the degree of the scheme. The July 2026 revision still asks this explicitly. We answer yes over every algebraically closed field, already for a general member of a specified family of local schemes of length 25. In the balanced quadratic family we also compute the exact leading asymptotic over \(\mathbb C\). The argument is about containment of finite schemes, not their tensor powers or any of the neighboring problems.

Let \(\Gamma\subset\mathbb A_K^n\) be finite, and let \(b_{\min}(\Gamma)\) be the smallest length of a smoothable finite scheme in \(\mathbb A^n\) containing it scheme-theoretically. As in Problem XXXV, the defect is the **excess** \(\delta(\Gamma)=b_{\min}(\Gamma)-\deg\Gamma\). A scheme is smoothable if its Hilbert-scheme point lies in the closure of the locus of reduced schemes of that length. For local \(\Gamma\), the minimum may use covers supported at its point: the component there of any smoothable cover is smoothable on its own. This is a standard component property of smoothability, as in [Buczyński–Jelisiejew](https://www.mimuw.edu.pl/~jjelisiejew/pdf/OnSmoothability06062014.pdf#page=1). Indeed, take a smoothing over a complete discrete valuation ring, and lift the special-fiber idempotents in its finite algebra. The resulting summands give finite flat smoothings of the individual components, with their original embeddings.

## 1. Exact dimension lower bound

Write \(M=\binom{n+1}{2}\), \(D=1+n+M\). For \(1\le s\le M\) let \(\Gamma\) be a general homogeneous length-\(d=1+n+s\) local scheme of Hilbert function \((1,n,s)\). Concretely, its ideal is \(\mathfrak m^3\) plus an arbitrary codimension-\(s\) subspace of the homogeneous quadrics, where \(\mathfrak m=(x_1,\dots,x_n)\). The parameter space is the Grassmannian of dimension \(s(M-s)\). We claim
\[
             \boxed{\quad b_{\min}(\Gamma)\ \ge\
                          \left\lceil\frac{sD}{n+s}\right\rceil .\quad}        \tag{1}
\]
The lower bound asserts a nonempty Zariski open condition in the Grassmannian, without requiring that the field be uncountable.

For a fixed length \(b\ge d\), the family of smoothable covers has dimension at most \(nb\), the dimension of the main Hilbert-scheme component (the closure of the family of \(b\) distinct points). We may restrict to covers supported at the origin by the idempotent argument. Fix a cover with coordinate algebra \(C\) and maximal ideal \(\mathfrak n\). A quotient onto one of our algebras forces \(C\) to have embedding dimension \(n\): it cannot exceed that of the ambient \(\mathbb A^n\), and it surjects on the \(n\)-dimensional cotangent space of the quotient. Thus the quotient kernel lies in \(\mathfrak n^2\) and contains \(\mathfrak n^3\). All such quotient kernels lie in the Grassmannian of codimension \(s\) subspaces of \(\mathfrak n^2/\mathfrak n^3\), whose dimension is at most \(s(b-1-n-s)=s(b-d)\). Requiring the smaller embedded ideal to be homogeneous can only shrink this bound. These incidences are constructible in the relative Grassmannian of the universal finite algebra; the subspace condition of being an ideal is closed. Their image therefore has dimension at most \(nb+s(b-d)\). This is smaller than the dimension of the Grassmannian of \(\Gamma\)'s precisely when \((n+s)b<sD\). Only finitely many integer lengths \(b\) below the displayed bound need be excluded, so their image closures do not exhaust that Grassmannian.

For example, \(n=15,s=9\) gives \(d=25,D=136\), and hence \(b_{\min}\ge51\) and \(\delta\ge26>d\). If \(s/n\to t\in(0,\infty)\), then
\[
             \liminf \frac{\delta(\Gamma)}{d^2}
                      \ \ge\ \frac{t}{2(1+t)^3}.
\]
It is \(2/27\) along \(s/n\to1/2\). These same families have a quadratic upper bound \(b_{\min}\le D\) from the smoothable cover \(V(\mathfrak m^3)\), so the growth scale is quadratic. In fact (1) and this upper bound also give \(\delta(\Gamma)\sim M-s\) if \(s/n\to\infty\) and \(M-s\gg nD/(n+s)\).

For completeness, \(V(\mathfrak m^3)\) is smoothable in every characteristic by a direct distraction. Choose three distinct scalars \(a_0,a_1,a_2\), and use the configurations of \(D\) points \(u(a_{\beta_1},\dots,a_{\beta_n})\), \(|\beta|\le2\), for \(u\ne0\). For each \(|\alpha|=3\) use the polynomial \(\prod_i\prod_{j<\alpha_i}(x_i-u a_j)\), which vanishes on this configuration since some \(\beta_i<\alpha_i\). Their monic leading monomials \(x^\alpha\) allow reduction to the \(D\) monomials of degree at most two over \(K[u]\). Over \(K(u)\) the quotient already has these \(D\) distinct points, so the surjection from the free module on the \(D\) monomials has rank-zero kernel, hence zero kernel. The family is free and the special ideal is \(\mathfrak m^3\).

Allowing a cover in a larger ambient space, or an abstract smoothable finite algebra surjecting to the coordinate algebra of the prescribed embedded \(\Gamma\), cannot lower \(b_{\min}\). For such a cover take an abstract complete-discrete-valuation-ring smoothing \(\mathcal B\), finite free of rank \(b\), and lift the \(n\) prescribed coordinate elements of \(\mathcal O(\Gamma)\) to \(\mathcal B\). Perturb the first lift by the uniformizer times a general constant-coefficient linear combination of a basis of \(\mathcal B\). Over the fraction field this can separate all geometric points of the reduced generic fiber: for any pair the forbidden condition is a proper affine linear equation on the coefficients, since the basis separates them. The generic subalgebra generated by the lifted coordinates is then the full generic algebra (after algebraic closure it separates all points). Its integral subalgebra is a submodule of the finite free DVR module \(\mathcal B\), hence finite free of rank \(b\); its quotient modulo the uniformizer still surjects onto \(\mathcal O(\Gamma)\) with the prescribed coordinates. It gives the required length-\(b\) smoothable cover in \(\mathbb A^n\).

## 2. Sharp balanced constant over \(\mathbb C\)

For \(s=n\), over \(\mathbb C\) a general \(\Gamma\) in the family satisfies
\[
                   \delta(\Gamma)=\frac{n^2}{4}+O(n)
                                  =\frac{d^2}{16}+O(d).                     \tag{2}
\]
The lower bound is (1). For the upper bound, let \(W\) be the dual \(s\)-dimensional space of quadrics, meaning the annihilator of the degree-two part of the ideal. We identify a direction square with the functional \(f_2\mapsto f_2(v)\): use the divided-power (apolar) dual coordinates, equivalently a fixed diagonal rescaling of the ordinary monomial coefficient coordinates. A general \(n\)-dimensional \(W\) lies in the span of \(r=\lceil nM/(2n-1)\rceil=n^2/4+O(n)\) squares of linear forms. This follows from [Abo's 2010 diagonal \(\mathcal O(1,2)\) nondefectivity theorem](https://doi.org/10.1016/j.jsc.2010.06.008): the rank-\(r\) secant of \(\mathbb P^{n-1}\times\mathbb P^{n-1}\) has the expected full ambient dimension. The set of actual rank-\(\le r\) sums is constructible and dense, so contains a nonempty open subset; taking spans of the \(n\) quadratic slices gives the assertion for the Grassmannian. Only this diagonal case of the simultaneous-square decomposition is used.

In general, if \(W\) is contained in the span of squares of directions \(v_1,\dots,v_r\), a smoothable cover of length \(r+2n+1\) results by collapsing the distinct affine points
\[
                      0,\quad e_j,\ a e_j\ (1\le j\le n),\quad v_i\ (1\le i\le r)
\]
to the origin by one scalar parameter \(u\). Here \(a\ne0,1\), and directions can be individually rescaled without changing the square span to keep points distinct. To see the precise containment, take the evaluation image of \(K[[u]][x_1,\dots,x_n]\) in \(K[[u]]^{r+2n+1}\) at the scaled points. It is finite free of full rank and defines the flat limit. Its special-fiber dual contains the evaluation at zero, the coordinate-linear duals by first differences at \(0,u e_j\), and the coordinate divided squares by second differences at \(0,u e_j,u a e_j\). More explicitly \(\operatorname{ev}_{u a e_j}-a\operatorname{ev}_{u e_j}+(a-1)\operatorname{ev}_0\), divided by \(a(a-1)u^2\), gives the degree-two coefficient on that axis in the limit. The divided difference
\[
  u^{-2}\left(\operatorname{ev}_{u v_i}
       -\sum_j(v_i)_j\operatorname{ev}_{u e_j}
       +\big(\textstyle\sum_j(v_i)_j-1\big)\operatorname{ev}_0\right)
\]
gives the quadratic functional in direction \(v_i\) minus the indicated sum of coordinate quadratic functionals. All displayed quotients take values integrally since their numerator vanishes in the lower degrees; they descend to the special-fiber dual. Including the coordinate quadratics therefore yields the whole direction-square span, and in particular \(W\). The dual of the cover contains the constant and linear spaces and \(W\), which is precisely the containment of \(\Gamma\). Subtracting \(d\) from \(r+2n+1\) gives the upper bound in (2). The colength count and the collapse construction use no algorithmic or hardness assumptions.
