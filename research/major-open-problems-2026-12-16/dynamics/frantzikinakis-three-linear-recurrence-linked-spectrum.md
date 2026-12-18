# Three noncommuting linear recurrences with controlled linked spectrum

Let \(T_1,T_2,T_3\) be arbitrary invertible probability-preserving transformations of one standard probability space \((X,\mu)\), with no commutation assumptions. Let
\[
 L_i(m,n)=a_i m+b_i n,\qquad a_i,b_i\in\mathbb Z_{\ge0},\quad
 \gcd(a_i,b_i)=1,\quad a_i b_j-a_jb_i\ne0\quad(i\ne j).
\]
Use additive eigenvalues in \(\mathbb T=\mathbb R/\mathbb Z\). For a point \(x\), let \(\Lambda_i(x)\subset\mathbb T\) be the eigenvalue group of \(T_i\) on its own ergodic component at \(x\). These three component maps need not fit together as an ergodic decomposition of anything. Their linked group is
\[
 R_x=\{(\xi_1,\xi_2,\xi_3)\in\Lambda_1(x)\oplus\Lambda_2(x)\oplus\Lambda_3(x):
             \textstyle\sum_i a_i\xi_i=\sum_i b_i\xi_i=0\}.
\tag{1}
\]
The rational rank of an abelian group is the dimension of its tensor product with \(\mathbb Q\), not its number of generators.

**Theorem.** Suppose \(A_0,A_1,A_2,A_3\) have common intersection \(B\) of positive measure. Then there are \(m,n>0\) with
\[
 \mu(A_0\cap T_1^{-L_1(m,n)}A_1\cap T_2^{-L_2(m,n)}A_2
                         \cap T_3^{-L_3(m,n)}A_3)>0
\tag{2}
\]
under either of the following hypotheses (the spectral hypothesis only needs to hold almost everywhere on \(B\)):
* \(R_x\) has finite rational rank.
* For some \(i\), \(\Lambda_i(x)\) is contained in one fixed countable subgroup of \(\mathbb T\), independent of \(x\).

In particular, it suffices that **one** transformation is ergodic, with the other two arbitrary. It also suffices that one transformation has finite-rank eigenvalue group on almost every relevant component: the other two can each have infinite rank and completely arbitrary nonergodicity. Finite rank does not require finite generation or a compact-Lie Kronecker factor; for instance it includes irrational solenoidal fibres and arbitrary torsion spectrum. In the first hypothesis even all three individual ranks can be infinite, provided only their linked group has finite rank. In both cases the Cesàro averages of the left side of (2) on \([1,N]^2\) converge to a strictly positive limit.

**Original scope.** For \(A_0=\cdots=A_3\), the forms \(m,n,m+n\) are the \(k=2\) case highlighted in [Chu–Frantzikinakis, *Pointwise convergence for cubic and polynomial ergodic averages of non-commuting transformations*, §1.3, Problem 1, p.4](https://arxiv.org/pdf/1006.5239#page=4), which credits Assani for first studying that case and already reduces it to Kronecker fibres. Their Problem 2 and [Frantzikinakis's 2011 polynomial-problems chapter, Problem 11, p.6](https://users.math.uoc.gr/~frantzikinakis/OpenProblems/Polynomial.pdf#page=6) (numbered Problem 18 in his [2011 combined list and status page](https://users.math.uoc.gr/~frantzikinakis/OpenProblemsOld.html)), and [2016 Problem 21 special case, p.29](https://arxiv.org/pdf/1103.3808v3#page=29) highlight \(m,m+n,m+2n\); then \(R_x=\{(\xi,-2\xi,\xi)\}\) subject to the three fibre conditions. Reverse transformations to match the opposite sign convention. [Frantzikinakis–Zorin-Kranich, ETDS 2015](https://arxiv.org/abs/1302.5571) treats rationally independent shifted polynomials, not these dependent triples. [Ouyang–Wu, CF-Nil, Theorem C](https://arxiv.org/pdf/2510.17267#page=3) is a convergence theorem with one nonlinear iterate and a common transformation for the linear iterates. Targeted searches found no exact positivity overlap for the two spectral hypotheses; these are scoped results, not a claim for arbitrary three nonergodic transformations. Recent single-variable noncommuting counterexamples [Kosloff–Sanadhya](https://arxiv.org/abs/2507.15528) have a different parameter regime.

## 1. Pointwise reduction to the three individual Kronecker factors

Write \(F_i=1_{A_i}\), and let \(f_i\) be its conditional expectation onto the relative Kronecker factor of \(T_i\), meaning the factor whose restriction to each ergodic component is its ordinary Kronecker factor. The averages
\[
 \frac1{N^2}\sum_{m,n=1}^N\prod_{i=1}^3 F_i(T_i^{L_i(m,n)}x)
\tag{3}
\]
have a.e. the same asymptotic as with \(F_i\) replaced by \(f_i\).

Here is a direct verification for the full rectangular averages and all the stated linear forms. If \(g=F_i-f_i\), then on almost every component its spectral measure is continuous. For a.e. \(x\),
\[
 \sup_{\theta\in\mathbb T}\left|\frac1D\sum_{t=0}^{D-1}g(T_i^t x)e^{2\pi it\theta}\right|
   \longrightarrow0 .
\tag{4}
\]
Indeed apply elementary van der Corput for any fixed shift cutoff, independently of \(\theta\), and apply Birkhoff to \(g\circ T_i^h\,\bar g\), all integer \(h\). The resulting bound tends to zero with the cutoff by Cauchy–Schwarz and Wiener's lemma for the continuous spectral measure on this component; the latter follows by averaging \(e^{2\pi ih(\xi-\eta)}\) against two copies of that measure, whose diagonal product mass is zero.

Choose a fixed integer \(J>\max_i(a_i+b_i)\) divisible by all three nonzero pair determinants in absolute value, and use the cyclic group \(\mathbb Z/D\mathbb Z\), \(D=JN+1\). Every pair of the \(L_i\) is invertible as a two-coordinate linear map over this cyclic group. Use sequences \(u_i(t)=g_i(T_i^t x)\) on representatives \(0\le t<D\), where \(g_i\) is any of the bounded inputs. There is no modular wrap in the desired rectangle. Approximate the rectangle mask by a product of finite trigonometric polynomials in \(m/D,n/D\), with arbitrarily small limiting normalized \(L^1\) error. This follows by approximating the corresponding interval indicator on \(\mathbb T\); \(N/D\to1/J\) and the discrete Riemann sums for the approximants converge. Each term of the product is a linear character in \(m,n\), which can be absorbed as modulations of the first two sequences since the first two forms give an invertible matrix. The complete cyclic average then expands into a sum of products of three Fourier coefficients over the solutions of
\[
 \sum_i a_i\xi_i=\sum_i b_i\xi_i=0\pmod D .
\]
The kernel projects bijectively onto each coordinate, by invertibility of the other pair. By Cauchy–Schwarz and Parseval the absolute value is bounded by the largest Fourier coefficient of the chosen \(g_i\) sequence times the \(L^2\) norms of the other two. Modulation does not affect that largest coefficient. If one input is \(g=F_i-f_i\), (4) tends to zero. The factor \(D^2/N^2\) is bounded, and the rectangle approximation error can be sent to zero after \(N\). A telescoping product proves the reduction.

For each \(i\), on the component in question write its Kronecker rotation as \(z_i\mapsto z_i+\alpha_i\) on a compact metrizable abelian group \(K_i\), endowed with Haar probability. Its dual, identified by evaluation at the topological generator \(\alpha_i\), is \(\Lambda_i\). Denote the image of \(x\) by \(z_i\). Put
\[
 H=\overline{\{(L_1(m,n)\alpha_1,L_2(m,n)\alpha_2,L_3(m,n)\alpha_3):
                                  (m,n)\in\mathbb Z^2\}}\subset\prod_i K_i .
\]
Every projection of \(H\) onto \(K_i\) is onto because \(L_i\) is primitive, and its annihilator is exactly (1). For a.e. \(x\), the limiting average with the \(f_i\) is
\[
                   \int_H\prod_i f_i(z_i+h_i)\,dm_H(h).
\tag{5}
\]
For continuous fibre functions this follows by taking characters and averaging two geometric progressions. For the measurable functions in use, approximate globally by bounded functions that are continuous functions of finitely many measurable fibre eigenfunctions, with coefficients depending measurably on the component. Choose summably small \(L^1\) errors. Conditional mean errors on each component tend to zero for a.e. \(x\) by summability. Each time index \(t=L_i(m,n)\) is used at most \(N\) times in (3), and \(t\le JN\), so Birkhoff on the absolute error bounds its average by \(J\) times the conditional mean error in the limit superior. The Haar error in (5) has the same conditional marginal mean, since all projections of \(H\) are onto. This proves (5) without disintegrating \(\mu\) over the tuple of all three component labels.

## 2. Complete finite filters for the linked relation

At a fixed \(x\) write \(R=R_x\). Each projection \(p_i:R\to\Lambda_i\) has finite kernel: if the \(i\)-th coordinate is fixed, the two remaining coordinates must solve the other pair's linear system in \(\mathbb T^2\), whose integer determinant is nonzero. In particular \(R\) and each \(p_i(R)\) have the same rational rank.

Under the finite-rank hypothesis, choose a finitely generated subgroup \(R_0\le R\) of full rational rank containing all three finite projection kernels. Such a choice exists by taking a finite rational spanning set and adding the kernels. On the \(i\)-th dual group define
\[
  \Delta_i(M)=\{\xi\in\Lambda_i: M\xi\in p_i(R_0)\},
      \qquad \Delta_i=\bigcup_{M=j!,\ j\ge1}\Delta_i(M).
\tag{6}
\]
Each \(\Delta_i(M)\) is finitely generated since multiplication by \(M\) has finite kernel on \(\mathbb T\); the factorial stages are nested. Their union contains \(p_i(R)\), since \(R/R_0\) is torsion. The decisive exact closure property is that if **one** coordinate of a relation \(r\in R\) lies at its level \(M\), then all of them do: choose \(s\in R_0\) with \(p_i(s)=M p_i(r)\); \(Mr-s\) lies in the projection kernel already included in \(R_0\).

Under the fixed countable spectrum hypothesis, use the countable ambient relation group \(R^{\rm amb}\subset\mathbb T^3\) satisfying both column equations with the specified coordinate in the fixed countable subgroup. It is countable by the finite-fibre observation. Choose a fixed increasing exhaustion by finitely generated subgroups \(R^{\rm amb}_j\), each containing the three ambient projection kernels. Use
\[
 \Delta_i(j)=\Lambda_i\cap p_i(R^{\rm amb}_j),\qquad
 \Delta_i=\Lambda_i\cap p_i(R^{\rm amb}).
\tag{7}
\]
Again these are finitely generated levels, their union contains \(p_i(R)\), and the same exact all-or-none relation property holds (replace \(Mr\) by \(r\)). The filtrations in (7) on each marginal depend only on its own ergodic component.

For either construction, set \(K_i^\Delta=\widehat{\Delta_i}\), quotient of \(K_i\). Replacing \(f_i\) in (5) by its Haar conditional expectation \(g_i\) on this quotient leaves the value unchanged. Indeed the product of the three individual annihilators of \(\Delta_i\) lies in \(H\), by (1) and \(p_i(R)\subset\Delta_i\); integrate first over this product subgroup. Write \(H^\Delta\) for the image of \(H\) in \(\prod_iK_i^\Delta\). At level \(j\) let \(K_i^j=\widehat{\Delta_i(j)}\), where in (6) \(M=j!\), and \(H^j\) be its joint image, with \(L_j=\ker(H^\Delta\to H^j)\). Then **each projection of \(L_j\) onto the \(i\)-th coordinate is precisely the individual kernel \(\ker(K_i^\Delta\to K_i^j)\)**. To see this by duality, an \(i\)-coordinate character annihilating \(L_j\) lies in \(R+\bigoplus_i\Delta_i(j)\), since \(L_j\) is the intersection of \(H^\Delta\) and the product of the three individual kernels. Its other two coordinates are zero, so the representing relation has both other coordinates in their finite levels. By the exact closure property so is the remaining coordinate. Thus the annihilator of the projected group is precisely \(\Delta_i(j)\), proving the equality. Haar disintegration over \(H^j\) therefore has exactly uniform individual conditional marginals on the corresponding three cosets, whether or not there is independence.

## 3. Marginal genericity and strictly positive orbital density

The genericity assertions below all concern the **individual** Haar measures. They apply simultaneously a.e. in the original \(x\) despite unrestricted coupling. In (7) each filtration is fixed once the individual component is fixed. In (6), the complete marginal filtration and its union are specified by the one finitely generated subgroup \(p_i(R_0)\le\Lambda_i\). A fixed countable \(\Lambda_i\) has only countably many such subgroups, so use the full-measure marginal set good for all of these choices. In particular we do not presume a differentiation theorem along arbitrary joint enlargements.

For explicit measurability of these marginal full-measure sets, one can enumerate the fibre eigenvalues and their unit eigenfunctions measurably. Start with a countable family of bounded simple functions from a countable generating algebra, dense in \(L^2\) on each component. Their fibre spectral measures are measurable from their Fourier coefficients. Their atom relation is Borel with countable sections, so choose a Borel enumeration, retaining repetitions if needed. It contains every eigenvalue by density. For each slot, modulate the ordinary Cesàro means of these simple functions by the componentwise chosen eigenvalue and take their fibre \(L^2\) limits; dominated convergence makes the limits measurable global \(L^2\) functions. Choose the first nonzero projection and normalize (its modulus is constant on that ergodic fibre). This gives measurable eigenfunctions and hence measurable factors for groups selected by a finite tuple of slots and all the membership conditions in (6)–(7), which are countable integer-equation tests. Conditional expectations onto these factors agree a.e. with the Haar quotient expectations on the component. At a finitely generated stage one may pick the first finite slot list generating the subgroup, by countably many tests. Its evaluation map realizes the quotient as a translated closed subgroup of a finite torus, so the Lebesgue-point tests using ambient metric balls are measurable via the fibre conditional measures. This justifies taking the countable full-measure intersections before evaluating an adaptively selected subgroup.

For \(x\in B\), each \(f_i(z_i)\) is positive a.e.: a conditional expectation of \(1_{A_i}\) only vanishes on a null subset of \(A_i\). The same holds for each projected \(g_i(z_i)\) by the tower property and the preceding genericity. Hereafter \(z_i\) means the image in the quotient being used. Choose a rational \(\eta>0\) smaller than all three \(g_i(z_i)\), and put \(D_i=\{g_i>\eta\}\) in \(K_i^\Delta\). Let \(w_i^j\) be the conditional expectation of \(1_{D_i}\) on \(K_i^j\). The individual martingale theorem along the exhaustive filtration gives \(w_i^j(z_i)\to1\) for each \(i\). This conclusion holds simultaneously for all the individual choices just described and rational \(\eta\). Choose one \(j\) with all three values above \(9/10\). We may assume the starting \(z_i\) is also a Haar Lebesgue point of its \(w_i^j\), which is again an individual countably quantified assertion.

The group \(H^j\) and all \(K_i^j\) are compact abelian Lie groups. The onto maps \(H^j\to K_i^j\) are submersions on their identity components. In a small Euclidean chart about \(0\) in the identity component of \(H^j\), give the radius-\(r\) ball normalized Haar. Its marginal in \(K_i^j\) lies in a radius-\(C_i r\) ball in the identity component and has density at most \(C_i r^{-\dim K_i^j}\), by integrating the Euclidean chart over the kernel of the linearized homomorphism (the homomorphism is linear in local torus charts). A zero-dimensional marginal is a point. Hence the three averages of \(w_i^j(z_i+h_i)\) on this small joint ball tend to the corresponding \(w_i^j(z_i)\) by the individual Lebesgue-point properties. Lift this ball to \(H^\Delta\) with conditional Haar on the fibres. Section 2 gives exactly the marginal expectations \(w_i^j\) for the indicators of \(D_i\). By the union bound the lifted ball gives positive probability that all three indicators are one once \(r\) is small. Since the chart ball itself has positive Haar mass, (5) is strictly positive, bounded below by \(\eta^3\) times that positive mass of simultaneous success.

Thus (5) is positive at a.e. \(x\in B\) satisfying the stated hypotheses. Multiply (3) by \(1_{A_0}(x)\) and use bounded convergence to get a positive limiting averaged recurrence. Every summand is nonnegative, so some \(m,n>0\) work. No recurrence with one parameter fixed, no coefficient uniform in \(\mu(B)\), and no claim in the unrestricted case of an adaptively varying infinite-rank linked group are needed or asserted.