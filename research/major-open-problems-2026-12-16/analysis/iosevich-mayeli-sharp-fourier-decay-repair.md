# Corrected approximate Fourier orthogonality at sharp decay scales

For an origin-symmetric convex body \(K\subset\mathbb R^d\), \(d\ge2\), with \(C^\infty\) boundary and everywhere positive Gaussian curvature, write \(N=h_K\) for its support norm, \(F(\xi)=\int_K e^{-2\pi i x\cdot\xi}\,dx\), and \(\alpha=(d+1)/2\). For an unbounded set \(A\), all pair bounds and limsups below concern \(R=N(a-b)\to\infty\) uniformly over \(a,b\in A\). One may in particular take \(A\) to be any infinite separated set. There is no rank, density, or short-pair condition.

* If \(d\not\equiv1\pmod4\), the estimate \(|F(a-b)|=O(R^{-\alpha-1/2})\) is impossible. It is sharp at every slower envelope: for any \(g(R)\to\infty\), there is an unbounded uniformly separated set with no three collinear points and \(|F(a-b)|=O(g(R)R^{-\alpha-1/2})\).
* If \(d\equiv1\pmod4\), the estimate \(|F(a-b)|=O(R^{-\alpha-1})\) is equivalent to the following geometry: after translation there is some \(v\) with \(N(v)=1\) such that \(t_a=DN(v)[a]\in\frac12\mathbb Z\) and \(w_a=a-t_av\) is bounded. An exact expression for its limsup constant follows below. In particular the little-\(o(R^{-\alpha-1})\) estimate holds precisely on subsets of a half-lattice line in a direction with vanishing second stationary-phase coefficient. The bounded-width conclusion fails at every genuinely slower envelope \(O(g(R)R^{-\alpha-1})\), \(g(R)\to\infty\).

For the Euclidean unit ball the little-o condition excludes every unbounded set in every dimension \(d\ge2\). When \(d\equiv1\pmod4\), the smallest possible finite limsup \(\limsup R^{\alpha+1}|F(a-b)|\) is \((d^2-1)/(16\pi^2)\), attained exactly on subsets of half-lattice lines, up to translation and rotation.

## 1. Uniform two-term expansion

The norm \(N\) satisfies the hypotheses of [the purely metric companion](iosevich-mayeli-sharp-approximate-distance-thresholds.md). Indeed the inverse Gauss map is smooth, and the Hessian of its support function restricted to the Euclidean tangent of the unit direction is the positive curvature-radius tensor, up to the radial scaling. The whole Hessian has radial kernel and is positive definite on any complementary hyperplane, in particular on \(\ker DN(v)\).

For \(N(z)=1\) and \(R\to\infty\), there are smooth even real functions \(c(z)>0\) and \(b(z)\) such that, uniformly in \(z\),
\[
 R^\alpha F(Rz)=c(z)\sin\theta+\frac{b(z)}R\cos\theta+O(R^{-2}),
 \qquad \theta=2\pi R-\frac{\pi(d-1)}4.
\tag{1}
\]
To see the signs and parity, apply the divergence theorem:
\[
 F(Rz)=-\frac1{2\pi i R|z|^2}\int_{\partial K}(z\cdot n_x)e^{-2\pi iRz\cdot x}\,dS(x).
\]
The two stationary points are opposite and nondegenerate. In a cutoff near the maximum of \(z\cdot x\), the phase \(-z\cdot x\) is a nondegenerate minimum, and the real amplitude \(z\cdot n_x\) at the point is positive. Its local expansion is \(R^{-(d-1)/2}e^{-i\theta}(C(z)+iB(z)/R+O(R^{-2}))\) with \(C>0,B\) real; the next coefficient is \(i\) times real by the stationary-phase expansion of a real amplitude with real phase. The term near the minimum is minus the complex conjugate by central symmetry. The remainder away from the stationary points is rapidly decreasing by integration by parts. The normalized angular sphere is compact; smooth families of local charts and positive curvature give uniform bounds. Multiplying by the divergence prefactor proves (1); replacing \(z\) by \(-z\) exchanges the points by central symmetry, yielding evenness.

## 2. Transfer from norm to frequency differences

Let \(h=1/2\), \(s=(d-1)/8\bmod h\), so that the distance of \(R\) to \(s+h\mathbb Z\) is comparable to \(|\sin\theta|\), uniformly in \(R\). Since \(\min c>0\), (1) shows in both directions that for \(\gamma\in\{1/2,1\}\)
\[
 |F(a-b)|=O(R^{-\alpha-\gamma})
 \quad\Longleftrightarrow\quad
 \operatorname{dist}(R,s+h\mathbb Z)=O(R^{-\gamma}).
\tag{2}
\]
The same transfer holds after multiplying the right-hand bounds by any function \(g(R)\to\infty\), because the term \(O(R^{-1})\) is absorbed. The metric theorem now gives both assertions and the sharp counterexamples, except for the exact constant and the little-o statement.

In the tube case, write \(H=D^2N(v)\), \(W=\overline{\{w_a:a\in A\}}\), and \(W_\infty=\bigcap_{L>0}\overline{\{w_a:|t_a|\ge L\}}\). Let \(D_v^2=\max_{u\in W_\infty,w\in W}H[u-w,u-w]\). For each long pair put \(q=|t_a-t_b|\in\frac12\mathbb Z\). Uniformly over such pairs \(z=(a-b)/R\) approaches either \(v\) or \(-v\), and \(R-q=H[w_a-w_b,w_a-w_b]/(2q)+O(q^{-2})\). Here \(\theta(q)\) is a multiple of \(\pi\), so
\[
 R^{\alpha+1}|F(a-b)|
    =\big|b(v)+\pi c(v)H[w_a-w_b,w_a-w_b]\big|+o(1).
\]
Thus, using the same two compact sets of limiting transverse coordinates as in the metric proof,
\[
 \limsup_{R=N(a-b)\to\infty}R^{\alpha+1}|F(a-b)|
  =\max\big\{|b(v)|,\ |b(v)+\pi c(v)D_v^2|\big\}.
\tag{3}
\]
Indeed the available curvature squares include \(0\) (use a common limit point in \(W_\infty\subset W\)) and \(D_v^2\), and are in the interval between them. The absolute value of an affine function has its maximum on that interval at an endpoint. This proves the zero-constant characterization and shows that the smallest finite constant over unbounded sets is \(\min_{N(v)=1}|b(v)|\), obtained by a half-lattice line.

## 3. Ball normalization

For the Euclidean unit ball, \(R=|\xi|\) and \(F(\xi)=R^{-d/2}J_{d/2}(2\pi R)\). The [large-argument expansion in DLMF 10.17.3](https://dlmf.nist.gov/10.17.E3) gives
\[
 R^\alpha F(\xi)=\frac1\pi\left(\sin\theta+\frac{d^2-1}{16\pi R}\cos\theta+O(R^{-2})\right).
\]
In this convention the first **radial displacement** of a true large zero from its leading shifted half-integer \(q\) is \(-(d^2-1)/(32\pi^2q)+O(q^{-2})\); this divides the cosine phase correction by \(2\pi\). In contrast the **normalized Fourier size** on the unshifted leading lattice is \((d^2-1)/(16\pi^2)\) in (3). For \(d\equiv1\pmod4\), (3) simplifies to
\[
 \limsup_{R\to\infty}R^{\alpha+1}|F(a-b)|
   =\frac{d^2-1}{16\pi^2}+D_v^2,
\]
where \(D_v^2\) is now the maximum squared Euclidean transverse distance with one endpoint escaping longitudinally. Hence the sharp half-lattice-line conclusion and the claimed obstruction. No noncollinearity bound is asserted for finite \(A\), nor is exact spectrality needed.

## 4. Source and priority

[Iosevich–Mayeli, arXiv:2301.09144, Theorem 1.7 and (1.5)](https://arxiv.org/pdf/2301.09144#page=5) claim line/finiteness conclusions under a decay factor tending to zero with no rate. That statement is false already for a ball. A separate [explicit integer-lattice lacunary counterexample](iosevich-mayeli-lacunary-parabola-counterexample.md) also embeds the exceptional set in a tight frame's frequency lattice. The present theorem does not claim their positive-density questions, and restores sharp rates rather than merely adding an arbitrary sufficient decay condition. [Their Theorem 6.1 and preceding formulas](https://arxiv.org/pdf/2301.09144#page=12) consider a stronger pinned-difference premise, a different condition from testing each Fourier pair independently. [Iosevich–Rudnev (2003), Lemma 1.4 and Proposition 1.5](https://people.maths.bris.ac.uk/~maxmr/imrn2003.pdf#page=6) prove the exact-orthogonality geometry and finite-ball result, with additional convex-body examples and nonexistence criteria in dimensions \(4k+1\); we do not claim these exact-orthogonality conclusions anew. [Iosevich–Jaming (2007), Theorem 1.2 and Proposition 2.2](https://arxiv.org/abs/0709.4133) obtain separate planar three-point obstructions for exact shifted distance constraints and exact second-order algebraic constraints. The sharper metric and Fourier envelopes here concern uniform, potentially nonzero errors on all long pairs.
