# Sharp edge isoperimetry and equality for even Hurwitz-stable supports

Research draft, 18 December 2026. A polynomial is Hurwitz stable here if it is nonzero whenever every variable has strictly positive real part.

**Theorem.** Let \(\Omega\subseteq\{0,1\}^n\) be nonempty, with all its vectors of the same parity, and suppose \(g(z)=\sum_{x\in\Omega}z^x\) is Hurwitz stable. Let \(G\) be the graph of \(\operatorname{conv}\Omega\). For every nonempty \(U\subseteq\Omega\),
\[
 |\partial_G U|\ \ge\ |U|\log_2\frac{|\Omega|}{|U|}.
 \tag{1}
\]
Equality holds exactly when there are disjoint coordinate pairs \(B_1,\ldots,B_k\) such that
\[
 \Omega=\Omega_0\times\prod_{j=1}^k\{a_j,\mathbf 1-a_j\},
 \qquad U=\Omega_0\times\prod_{j=1}^k\{b_j\},
 \tag{2}
\]
where \(a_j,b_j\) are two-bit vectors and \(b_j\in\{a_j,\mathbf 1-a_j\}\). The factors displayed in (2) are on the \(B_j\)'s; \(\Omega_0\) is on the remaining coordinates. In particular \(|U|/|\Omega|=2^{-k}\). For \(|\Omega|\ge2\) the unnormalized graph Laplacian also satisfies \(\lambda_2\ge2\). The Mihail–Vazirani lower bound \(h(G)\ge1\) is an equality precisely when there is at least one independent two-coordinate factor as in (2).

This applies to all regular even delta-matroids and hence to spanning quasi-tree polytopes of orientable ribbon graphs, and to additional nonbinary examples below. It concerns actual polytope edges, not an augmented transition graph. The unrestricted Mihail–Vazirani conjecture (1989) is false by [Yang, arXiv:2608.01870v2](https://arxiv.org/html/2608.01870v2); his small-expansion examples have cross-layer edges of unbounded Hamming lengths. This is a positive Hamming-length-two class, not a statement for all bounded-length-edge polytopes or all even delta-matroids.

**Prior.** For ordinary matroids, expansion at least one is [Anari–Liu–Oveis Gharan–Vinzant, Annals 2024](https://annals.math.princeton.edu/2024/199-1/p04); the logarithmic profile was previously known for balanced matroids ([Montenegro, Theorem 4.1](https://faculty.uml.edu/rmontenegro/research/EdgeIsoperimetry.pdf#page=5)), and [Ercan, arXiv:2611.00626 §10](https://arxiv.org/html/2611.00626#S10) gives the profile and rigidity for all ordinary matroids. The probabilistic ingredients below are also prior: [Alimohammadi–Anari–Shiragur–Vuong, arXiv:2102.02708v3 Theorem 51](https://arxiv.org/html/2102.02708#S4.Thmtheorem51) at right-half-plane aperture gives the sharp absolute influence row bound; [Anari et al., arXiv:2106.04105 Theorem 5, Corollaries 8 and 10](https://arxiv.org/pdf/2106.04105#page=6) gives exact integer-parameter entropy contraction with fractionally log-concave input and proves mixing results for the two-site walk on monomer distributions and nonsymmetric determinant laws. Thus the contraction and even the numerical profile obtained from it by the two-point edge-count identity are not claimed as new probabilistic estimates. The structural assertion here is the full equality characterization (2) for fixed-parity Hurwitz-stable supports and the specific application to their polytope edges, including orthogonal matroids; focused literature and Davis repository searches did not locate this scope.

## 1. Edges and exact local entropy

All points of \(\Omega\) are vertices. For any exposed face of their convex hull the sum of its monomials is Hurwitz stable: scale each variable by \(T\) to the power of the corresponding exposing coefficient, divide by the largest monomial power of \(T\), and take the nonzero limit as \(T\to\infty\). If an edge had endpoints of Hamming distance \(m\ge3\), contract the common monomial of its two-term face polynomial. Assign the differing coordinates phases \(+\pi/m\) on one side and \(-\pi/m\) on the other. At unit magnitudes the two surviving monomials have quotient \(-1\), a contradiction. Parity excludes distance one. Conversely two vertices at distance two are an edge, since the subcube fixing the other coordinates exposes a face with exactly those two vertices. Thus \(G\) consists exactly of the two-spin exchanges.

We give a directly normalized proof of the exact entropy input, to track its equality. Let \(\mu\) be a law on binary vectors whose multiaffine generating polynomial with nonnegative coefficients is Hurwitz stable. Pinnings of positive probability preserve stability, by positive-coordinate scaling and limits to zero or infinity (and removing a forced monomial). Positive external fields also preserve it.

Write \(p_i=\mu(X_i=1)\) and \(v_i=p_i(1-p_i)\). For \(0<p_i<1\), expand the polynomial as \(g_0+z_i g_1\); the two coefficient polynomials are themselves nonvanishing on the right half planes by limits. Nonvanishing of the full polynomial implies \(\operatorname{Re}(g_1/g_0)\ge0\) throughout those planes, and the inequality is strict since the quotient is positive at the all-ones point. Conjugate inputs and the quotient by right-half-plane Cayley maps centered at their respective positive values. In the \(j\)-th input use the map \((1+\epsilon_j w)/(1-\epsilon_j w)\) from the unit disk, with \(\epsilon_j\in\{-1,1\}\) aligning the signs of the derivatives. The Schwarz lemma gives
\[
 \sum_{j\ne i}\big|\partial_j \log (g_1/g_0)(\mathbf 1)\big|
  =\sum_{j\ne i}|\operatorname{Cov}(X_i,X_j)|/v_i\le1.
 \tag{3}
\]
The derivative identity is the conditional mean difference. This is precisely the right-half-plane case of the cited Theorem 51. Deterministic rows are zero before division. By \(2|ab|\le a^2+b^2\), (3) gives \(\operatorname{Cov}(X)\preceq2\operatorname{diag}(v_i)\), under all positive fields and pinnings.

For variables \(z_{ia}\), \(i\in[n],a=0,1\), put
\[
 H(z)=\mathbb E_\mu\prod_i z_{i,X_i},\qquad
 F(z)=\log H(\sqrt z),
\]
where the square root is coordinatewise on the positive orthant. Up to congruence by \(\operatorname{diag}(z)\), the Hessian of \(F\) is \(\tfrac14\operatorname{Cov}(Y)-\tfrac12\operatorname{diag}(\mathbb E Y)\), for \(Y_{ia}=\mathbf 1_{X_i=a}\) under the induced positive field. For any array \(b\), its covariance quadratic form is at most \(2\sum_i v_i(b_{i1}-b_{i0})^2\), at most \(2\sum_{i,a}\mu(X_i=a)b_{ia}^2\) by the binary variance formula (with probabilities evaluated under that field). Therefore \(F\) is concave. At \(\mathbf 1\) its tangent inequality is
\[
 F(z)\le \tfrac12\sum_{i,a}\mu_i(a)(z_{ia}-1).
 \tag{4}
\]
Given any \(\nu\ll\mu\), let \(r_{ia}=\nu_i(a)/\mu_i(a)\) when \(\mu_i(a)>0\), and set \(r_{ia}=1\) on unused labels. The right side of (4) vanishes at \(r\), by the marginal normalization. The value \(H(\sqrt r)\) is positive, since every configuration of positive \(\nu\)-mass has only positive selected ratios, so (4) applies by continuity. Let \(\mu_r\) be the probability law obtained from \(\mu\) by weighting with \(\prod_i\sqrt{r_{i,X_i}}\). The exact Gibbs identity is
\[
 D(\nu\Vert\mu)=\tfrac12\sum_i D(\nu_i\Vert\mu_i)-F(r)+D(\nu\Vert\mu_r).
 \tag{5}
\]
In particular \(\sum_iD(\nu_i\Vert\mu_i)\le2D(\nu\Vert\mu)\), with equality only if \(F(r)=0\) and \(\nu=\mu_r\).

For a uniformly random remaining pair \(B\subseteq[n]\), let \(D^{(2)}_n(\nu,\mu)\) denote the expected relative entropy between the conditional laws on \(B\) after the other coordinates are revealed, using \(\nu\) for the revealed spins. In general, if \(k>2\) coordinates remain, the chain rule and (5) give
\[
 \frac1k\sum_i \mathbb E_{a\sim\nu_i}D(\nu(\,\cdot\,|X_i=a)\Vert\mu(\,\cdot\,|X_i=a))
 \ge(1-2/k)D(\nu\Vert\mu).
\]
Iterating through a uniformly random order, down to two unrevealed coordinates, gives
\[
 D^{(2)}_n(\nu,\mu)\ \ge\
 \prod_{k=3}^{n}(1-2/k)D(\nu\Vert\mu)
 =\binom n2^{-1}D(\nu\Vert\mu).
 \tag{6}
\]
This is the cited integer inverse-fractional-log-concavity case. Importantly, all iteration factors are strictly positive. Equality for \(n\ge3\) therefore requires equality in (5) at the initial reveal and equality in (6) in every one-coordinate child of positive \(\nu\)-probability.

Take \(\mu\) uniform and \(\nu=\mu(\,\cdot\,|U)\). On a fiber fixing the complement of a pair, parity gives at most two states. A nonzero conditional entropy contribution is exactly \(\log 2\) for each two-state fiber with one in \(U\) and one outside. That fiber gives a unique crossing edge, and each crossing edge arises from exactly one pair. Thus \(D^{(2)}_n=|\partial_G U|\log 2/(|U|\binom n2)\), proving (1) by (6). The same contraction linearized at \(\nu=\mu\) gives \(\mathbb E_B\mathbb E_\mu\operatorname{Var}(f\mid X_{\bar B})\ge\binom n2^{-1}\operatorname{Var}_\mu f\). This also follows by applying the identical reveal iteration to variance, using (3) as a bound by two on the Gram matrix of normalized centered spin indicators. Each exchange fiber contributes \((f(x)-f(y))^2/(2|\Omega|)\) to the unaveraged pair-energy sum, so multiplying by \(2|\Omega|\) proves \(\lambda_2\ge2\). For \(n\le1\) the parity support is a singleton and (1) is immediate.

## 2. Two structural consequences of equality

First, equality in (1) for \(n\ge3\) gives equality in (5) for this \(\nu\). Let \(I\) be the coordinates on which \(U\) is constant, and let \(J\) be the rest. Since \(\nu=\mu_r\), and \(\mu_r\) excludes exactly the configurations violating at least one prescribed spin on \(I\), \(U\) is that whole pinned face. Deterministic coordinates of \(\mu\) may be in \(I\), but cannot be violated.

More strongly, **no feasible configuration violates exactly one of these pins**. Indeed \(F(1+t(r-1))=0\) for \(0\le t\le1\): the upper bound is (4), and the lower bound is concavity between endpoints of value zero. For \(0<t<1\) the Hessian is negative semidefinite, and its quadratic form on \(r-1\) is zero. Hence it annihilates \(r-1\) and the full gradient on that segment is constant. Writing \(z(t)=1+t(r-1)\) and \(\mu_t\propto \mu\prod_i\sqrt{z_{i,X_i}(t)}\), we obtain
\[
  \mu_t(X_i=a)=2z_{ia}(t)\partial_{ia}F(z(t))
              =(1-t)\mu_i(a)+t\nu_i(a).
 \tag{7}
\]
A state violating one pin would have \(\mu_t\)-mass asymptotic to a strictly positive constant times \(\sqrt{1-t}\): exactly one factor in its product has \(r_{i,X_i}=0\), and the normalization is one. This contradicts the \(O(1-t)\) marginal of its violated label in (7).

The second fact is a polynomial factorization rule. Let \(g\) be even and Hurwitz stable with \(g(0)=1\). If no quadratic monomial meets both a coordinate set \(I\) and its complement \(J\), then
\[
 g(z)=g(z_I,0_J)g(0_I,z_J).
 \tag{8}
\]
To prove (8), set \(h(z)=g(-iz)\), real multiaffine and stable on the upper half planes. For real \(z\) the Rayleigh difference \(\partial_i h\,\partial_j h-h\partial_{ij}h\) is nonnegative ([Brändén 2007, Theorem 5.6](https://arxiv.org/pdf/math/0605678#page=9)). Indeed, fix the other variables to real values by limits. For the resulting \(a+bu+cv+duv\) the root in \(v\) has imaginary part \((ad-bc)\operatorname{Im}u/|c+du|^2\), proving \(bc-ad\ge0\); the identically zero or missing-\(v\) cases are immediate. Thus \(-\partial_{ij}\log h\ge0\) on a real neighborhood of the origin where \(h>0\). If (8) fails, take the first nonzero homogeneous term \(R_d\) of \(h-h(z_I,0)h(0,z_J)\). It has only mixed squarefree monomials, of degree \(d\ge4\). The first term of \(\log h-\log h(z_I,0)-\log h(0,z_J)\) is the same \(R_d\). Select \(i\in I,j\in J\) in one of its monomials. Then the leading term of \(-\partial_{ij}\log h\) is a nonzero squarefree homogeneous polynomial of positive degree. It takes both signs on the Boolean sign cube (it has mean zero and its distinct monomials are linearly independent); rescaling toward zero contradicts nonnegativity. This proves (8), without any representability hypothesis.

## 3. Rigidity of every logarithmic minimizer

Twisting a support at \(x_0\in U\) means complementing precisely the coordinates with \(x_{0i}=1\); it preserves cube distances and the graph. It also preserves Hurwitz stability, since the corresponding polynomial operation is inversion of those variables followed by multiplying by their product. The new support contains \(0\), is even, and all the pins of \(U\) have value zero. By §2 the generating polynomial has no quadratic monomial with one index in \(I\) and the other in \(J\). Formula (8) now gives \(\Omega=\Omega_I\times\Omega_J\), exactly, with \(U=\{0_I\}\times\Omega_J\). All crossing edges are changes on the first factor. Equality in (1) for \(U\) is then equality in (1) for the singleton \(0_I\) in the first factor, with the trivial singleton case allowed.

We prove by induction that any even Hurwitz-stable uniform support containing \(0\) with equality in (1) at \(\{0\}\) is a product of independent two-coordinate pairs \(\{00,11\}\) and fixed zero coordinates. In at most three coordinates every two distinct even vectors are adjacent, so singleton degree \(M-1\) equals \(\log_2 M\) only for \(M=1,2\); these cases are as asserted. In at least four coordinates, equality propagates by (6) to every restriction \(X_i=0\) (the point mass always chooses that label), still with uniform base law. Its quadratic support graph is a matching by induction. Any two incident quadratic edges in the original graph of *coordinate indices* use only three coordinates, and thus survive one such deletion. This contradiction shows the original quadratic support graph is a matching. Repeatedly applying (8) to its components proves the product assertion: isolated vertices give factor one, and each matched pair gives \(1+z_a z_b\), with coefficient one by uniformity. Applying this to \(\Omega_I\) and undoing the twist gives (2). Conversely (2) gives exactly \(k\) crossing edges per vertex of \(U\), and its relative size is \(2^{-k}\), so it has equality. This proof covers disconnected coordinate factors and does not assume that a minimizing cut originally consists of exposed faces.

## 4. Classes and separation from ordinary matroids

For a real skew-symmetric \(A\), the polynomial
\[
 g_A(z)=\sum_{S\subseteq[n]}\det A[S]\,z^S
       =\left(\prod_i z_i\right)\det\left(A+\operatorname{diag}(1/z_i)\right)
\]
has nonnegative coefficients, supported on even sets, with empty coefficient one. The matrix in the determinant is strictly accretive for right-half-plane \(z_i\), so the polynomial is Hurwitz stable (a special case of AASV Lemma 39). When \(A\) is principally unimodular the determinants are \(0\) or \(1\), giving exactly the uniform hypothesis. Twisting gives the general regular even delta-matroid case. For ribbon graphs use Bouchet’s representation as described in [Baker–Ding–Kim, arXiv:2501.08796 §§1.3 and 2](https://arxiv.org/html/2501.08796#S1.SS3): feasible sets are the spanning quasi-trees and the orientable case has the required regular representation. No nonorientable case is claimed.

For example, for every \(n\ge4\) the support of \(1+e_2(z_1,\ldots,z_n)\) also satisfies the theorem: this is the multiaffine polarization of the right-half-plane-stable \(1+\binom n2 z^2\), by the Grace–Walsh–Szegő theorem. It is not a twist of an ordinary matroid: a twist giving all feasible sets the same size would have to meet every pair in exactly one element, which is impossible for three indices. Nor is it regular, since on any four indices a real principally unimodular normal skew representation would have all six skew upper-triangular entries equal to signs, giving a nonzero four-point Pfaffian (a sum of three signs). A representation twisted at a feasible set can be normalized at the empty set by the principal pivot transform, preserving principal unimodularity via its principal-minor quotient formula. This supplies a genuinely larger nonmatroid class in addition to the ribbon-graphic instances.
