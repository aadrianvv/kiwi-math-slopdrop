# A sharp regularity threshold for the ball-target section comparison

Research draft. Proposed proof, pending independent review.

## 1. The transition

For \(4\le k<n\), let \(R=R_k\) denote averaging over the unit sphere of a \(k\)-dimensional linear subspace of \(\mathbb R^n\). Use invariant probability measures throughout. An origin-symmetric convex body with radial function \(\rho\) has normalized section data
\[
             q(E)=\frac{|K\cap E|_k}{|B^k|_k}
                  =R(\rho^k)(E).
\]
We ask when \(q\le1\) forces \(|K|_n\le |B^n|_n\), in the setting of [Bourgain's perturbation problem](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/BOURGAIN/1990-1995/M_90_13/M_90_13_web.pdf) and [Bourgain–Zhang, §§1–2](https://library.slmath.org/books/Book34/files/bourzhang.pdf). We obtain an endpoint even if regularity is imposed only on the section data.

Put \(s=k-1\). For a continuous function \(h\) of period \(2\pi\), set
\[
 Z_s(h)=\|h\|_\infty+
        \sup_{0<a\le1}a^{-s}\|\Delta_a^{s+1}h\|_\infty,
       \qquad \Delta_a h(t)=h(t+a)-h(t).
\]
For a continuous function \(g\) on the sphere or on \(G_{n,k}\), let \(Z_s(g)\) be the supremum of these Zygmund norms along \(t\mapsto g(U_{ab}(t)x)\) for all points \(x\) and coordinate-plane rotations \(U_{ab}\), \(1\le a<b\le n\). The coordinates can be chosen in any fixed orthonormal frame.

**Theorem.** There is an \(\varepsilon_{n,k}>0\) such that
\[
 0\le 1-q,\qquad Z_s(1-q)\le\varepsilon_{n,k}
 \quad\Longrightarrow\quad
 1-\frac{|K|_n}{|B^n|_n}
       \ \ge\ \frac{n}{2k}\int_{G_{n,k}}(1-q).
 \tag{1}
\]
In particular the comparison holds strictly unless \(K=B^n\). It suffices that \(Z_s(1-\rho^k)\) be small, since averaging commutes with rotations, and in particular that \(\rho-1\) be small in \(C^{k-2,1}\).

This threshold is sharp in the following sense. For **every** positive nonincreasing \(\omega:(0,1]\to(0,\infty)\) with \(\omega(0+)=\infty\), replace \(a^{-s}\) by \(a^{-s}/\omega(a)\) in the norm. Counterexamples with \(q<1\), yet \(|K|_n>|B^n|_n\), have arbitrarily small weakened norms of \(1-\rho\), \(1-\rho^k\), and \(1-q\) simultaneously. They may be analytic with positive curvature. Thus for hyperplanes in dimension \(n\ge5\) it is order \(n-2\) that separates these two types of neighborhoods.

The same endpoint applies to all-dilates comparison with a ball for a positive continuous nonincreasing radial density. Indeed comparison of the section measures on all dilates implies the volume comparison of the sections by sending the scale to zero. After scaling the ball to unit radius one can use (1), and a ball maximizes the radial measure at given volume. The counterexamples for the weakened norms transfer as in [the ball-target construction](BALL.md), using a common rescaling of the pair and testing closeness after the target is normalized to unit radius.

## 2. A one-dimensional interpolation bound

For every positive integer \(s\) one has
\[
 \sum_{m\in\mathbb Z}(1+|m|^s)|\widehat h(m)|^2
       \ \le\ C_s Z_s(h)\int |h|.
 \tag{2}
\]
Here is a proof including the endpoint. Write \(A=Z_s(h)\), assume \(0<A<\infty\), and put \(p=s+1\). On every interval of radius \(0<\ell\le1\) there is a polynomial of degree \(<p\) approximating the periodic lift of \(h\) uniformly there with error \(C_s A\ell^s\). To see this take a fixed even nonnegative smooth mollifier \(\eta\) of integral one supported in \((-1,1)\), and use
\[
 Q_\ell h(x)=\sum_{j=1}^{p}(-1)^{j+1}\binom pj
                          \int \eta(y)h(x+j\ell y)\,dy .
\]
The error has sup norm at most \(A\ell^s\) by the difference bound, and the \(p\)-th derivative of this operator has sup-to-sup norm \(O_s(\ell^{-p})\). For \(2\ell\le1\), write
\[
 Q_\ell h-Q_{2\ell} h
       =Q_\ell(h-Q_{2\ell}h)+Q_{2\ell}(Q_\ell h-h)
\]
using commutation. Its \(p\)-th derivative has sup norm \(O_s(A/\ell)\). Summing geometrically up to a scale in \((1/2,1]\) shows the same bound for \((Q_\ell h)^{(p)}\); Taylor approximation gives the assertion.

Fix \(\beta=3/4\), let \(M\) denote the centered Hardy–Littlewood maximal operator on the circle and put \(B(x)=(M(|h|^\beta)(x))^{1/\beta}\). For the interval \(I\) of radius \(\ell\) about \(x\), polynomial approximation gives
\[
 \sup_I |h|\le C_s (B(x)+A\ell^s).
\]
Indeed for bounded-degree polynomials the sup norm is controlled by their normalized \(L^\beta\) quasinorm, by scaling and finite-dimensional compactness. Apply this to the approximant. Consequently
\[
 \fint_I |h|\le C_s B(x)^\beta (B(x)+A\ell^s)^{1-\beta}.
\]
Let \(\psi=\eta^{(p)}\), and \(\psi_\ell*h(x)=\int\psi(y)h(x-\ell y)\,dy\). Polynomial cancellation and the last estimate give
\[
 |\psi_\ell*h(x)|\le C_s
    \min\{A\ell^s,\ B(x)^\beta(B(x)+A\ell^s)^{1-\beta}\}.
\]
For dyadic \(\ell=2^{-j}\), \(j\ge0\), sum the squares times \(\ell^{-s}\). Where \(A\ell^s\le B(x)\) the first bound gives a geometric sum \(O_s(AB(x))\). On the remaining scales the second gives terms \(O_s(AB(x)(A\ell^s/B(x))^{1-2\beta})\), again summable with the same bound. The maximal inequality at \(1/\beta>1\) gives \(\int B\le C\int |h|\). Finally for each integer \(m\ne0\) some dyadic scale has \(1/2\le |m|\ell\le1\), where the Fourier multiplier has absolute value
\(|m\ell|^p|\int\eta(y)e^{-im\ell y}dy|\ge2^{-p}\cos(1)\). Parseval and \(\int |h|^2\le A\int|h|\) prove (2).

## 3. Recovering the radial energy

For every even continuous \(f\) on \(S^{n-1}\) we claim
\[
                   \int f^2\le C_{n,k} Z_s(Rf)\int |Rf|.
 \tag{3}
\]
We give the spectral calculation for clarity. The self-adjoint \(R^*R\) acts by a scalar on each space of spherical harmonics, by rotation equivariance. In degree \(2j\) the scalar is
\[
 \lambda_{2j}=
 \frac{(1/2)_j\,((n-k)/2)_j}{(k/2)_j\,((n-1)/2)_j}
            \asymp_{n,k} (1+2j)^{-(k-1)} .
 \tag{4}
\]
To check it, evaluate on \((x_1+ix_2)^{2j}\) at \(e_1\). Take a random \(k\)-plane through \(e_1\) and a random unit vector in it. Its first two coordinates have law \((T,\sqrt{1-T^2}V)\), where \(T,V\) are independent first coordinates of uniform sphere points in \(\mathbb R^k,\mathbb R^{n-1}\), respectively. The conditional expansion after averaging in \(T\) is
\[
 \sum_{a=0}^j(-1)^a\binom{2j}{2a}
   \frac{(1/2)_{j-a}\,((k-1)/2)_a}{(k/2)_j}\,V^{2a}
 =
 \frac{(1/2)_j}{(k/2)_j}
 \sum_{a=0}^j(-1)^a\binom ja
       \frac{((k-1)/2)_a}{(1/2)_a}\,V^{2a}.
\]
Averaging in \(V\) replaces the last ratio times \(V^{2a}\) by \(((k-1)/2)_a/((n-1)/2)_a\), the \(a\)-th moment of a beta variable \(U\) with parameters \(((k-1)/2,(n-k)/2)\). Hence the sum contributes \(\mathbb E(1-U)^j\), proving (4) by the beta integral and the gamma-ratio asymptotic.

Put \(g=Rf\). Decompose \(g=\sum_{\ell\ {\rm even}} g_\ell\) in \(L^2\), with \(g_\ell=R f_\ell\) for the degree-\(\ell\) harmonic component of \(f\). These spaces are orthogonal by (4) and invariant under rotations. Write \(P_{ab,m}\) for Fourier projection to frequency \(m\) under the circle action \(U_{ab}\), i.e.
\[
 P_{ab,m}g(E)=\int_0^{2\pi} g(U_{ab}(t)E)e^{-imt}\frac{dt}{2\pi}.
\]
The integrated energy in (2), summed over coordinate planes, splits orthogonally over the \(g_\ell\). On one such component
\[
 \sum_{a<b,m} m^2\|P_{ab,m}g_\ell\|_2^2
       =\ell(\ell+n-2)\|g_\ell\|_2^2 .
\]
Indeed each infinitesimal rotation commutes with \(R\) in the two representations; on the sphere the sum of squares of infinitesimal coordinate rotations is the spherical Laplacian, and \(R\) scales the squared norm by \(\lambda_\ell\) on that space. Since the unweighted sum is \(\binom n2\|g_\ell\|_2^2\), Jensen for \(s/2\ge1\) gives
\[
 \sum_{a<b,m}(1+|m|^s)\|P_{ab,m}g_\ell\|_2^2
   \ \ge\ c_{n,k}(1+\ell)^s\|g_\ell\|_2^2
   \ \ge\ c'_{n,k}\|f_\ell\|_2^2 .
\]
Sum and apply (2) on the rotation circles, integrating in \(E\) and using invariance. This proves (3).

## 4. Proof of the threshold

Take \(f=1-\rho^k\) and \(g=Rf=1-q\). If \(Z_s(g)\le1/2\) and \(g\ge0\), the circumradius is bounded by a constant depending only on \(n,k\). Indeed if \(D\subset K\subset\sqrt n D\) is the centered John ellipsoid, the product of any \(k\) of its principal semiaxes lies between \(1/(2n^{k/2})\) and one by the corresponding sections. Comparing products differing in one index bounds their ratios, then each axis.

On the resulting bounded range \(0\le y=\rho^k\le C_{n,k}\), one has \(y^{n/k}\le1+(n/k)(y-1)+C'_{n,k}(y-1)^2\), by Taylor at one and continuity elsewhere. Combining this with (3) and \(\int f=\int g\) gives
\[
 \frac{|K|_n}{|B^n|_n}
      \le 1-\frac nk\int g + C''_{n,k} Z_s(g)\int g,
\]
which implies (1). If \(\int g=0\), (3) gives \(\rho=1\).

Finally take the [construction in BALL.md](BALL.md), §§2–3, with \(a=A\theta^{k-1}\) in place of \(\theta^{k-1}\log(1/\theta)\), for fixed \(A\) sufficiently large. The same calculation gives volume excess at least \((cA^2-CA)\theta^{2k-1}>0\), and all the section comparisons persist. For \(h=1-\rho\) or \(1-\rho^k\), the sup norm tends to zero and derivatives through order \(s\) along rotations are bounded independently of \(\theta\). These bounds pass to \(1-q\). Thus the unweakened \(Z_s\) norms stay bounded (use the \(s\)-th derivative to bound \(s\)-th differences). In the weakened norm split at any small fixed step \(a_0\): for smaller steps use this bound divided by \(\omega(a_0)\), for larger ones use the vanishing sup norm. Sending first \(\theta\) and then \(a_0\) to zero proves sharpness.
