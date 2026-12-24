# Dense Nevanlinna poles without zeros: a finite free Jacobi counterexample to Marletta's AIM question

Marletta's [2015 AIM §12.1, p. 5](https://aimath.org/pastworkshops/nonselfadjointproblems.pdf#page=5), also [the individual problem sheet](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-22/2015-22_AIM_Marletta.pdf#page=1), assumes strict Nevanlinna half-plane signs and divergence of the pole count on every nondegenerate subinterval of a real interval \(I\). It asks whether, for arbitrary \(g\) analytic in a complex neighborhood of \(I\), the number of zeros of \(m_n-g\) tends to infinity in every neighborhood of each such subinterval, and whether the zero–pole discrepancy is bounded. **Both statements are false even for resolvent Weyl functions of finite real symmetric tridiagonal matrices with bounded spectrum, simple poles, and an existing normalized pole count on every subinterval.** For this model, excluding exactly two matching boundary laws restores the local divergence conclusion, and away from their contacts the zeros satisfy a uniform quantization law.

## 1. The counterexample in an ordinary fixed disk

Let \(J_n\) be the \(n\)-vertex path adjacency matrix (diagonal zero, off-diagonal ones). Define
\[
m_n(z)=[(J_n-zI)^{-1}]_{11},\qquad m_0(z)=0.
\]
The sine eigenvectors give eigenvalues \(\lambda_{n,k}=2\cos(k\pi/(n+1))\), \(1\le k\le n\), with nonzero first-coordinate squares \(p_{n,k}=2\sin^2(k\pi/(n+1))/(n+1)\). Thus \(m_n(z)=\sum_k p_{n,k}/(\lambda_{n,k}-z)\) has the two strict half-plane signs and all the \(\lambda_{n,k}\) as simple poles. For every real interval \(J\) contained in \((-2,2)\) and of positive length,
\[
\#\{\lambda_{n,k}\in J\}=(n+1)\int_J\frac{dx}{\pi\sqrt{4-x^2}}+O(1).
\tag{1}
\]
This follows by counting an equally spaced angular grid, with the same estimate for either endpoint convention.

The Schur complement at the first site is
\[
m_n(z)=T_z^n(0),\qquad T_z(w)=\frac1{-z-w}.
\]
The identity is meromorphic; for each fixed \(z\), \(T_z\) is a bijection of the Riemann sphere, so its iterates make sense at poles too. On \(|z|<2\) let
\[
a(z)=\frac{-z+i\sqrt{4-z^2}}2,\qquad
b(z)=\frac{-z-i\sqrt{4-z^2}}2,
\]
with the square root positive at zero. These are the distinct nonzero fixed points of \(T_z\); they satisfy \(a(z)b(z)=1\). If \(m_n(z)=a(z)\), then \(T_z^n(0)=T_z^n(a(z))\), contrary to injectivity. The same applies to \(b\).

Take \(g=a\), \(I=(-1,1)\), \(J=(-1/2,1/2)\), and the fixed neighborhood \(U=\{|z|<3/4\}\). There are zero zeros of \(m_n-g\) in \(U\) for every \(n\), whereas \(U\) contains a positive asymptotic fraction of all the poles. The limit singled out after part (ii) on the problem sheet exists on every subinterval of \(I\) by (1), so it does not suffice under the printed hypotheses. A positive result with an unprinted reality or nonmatching assumption is not contradicted here. The window is a fixed smooth disk, not a choice of irregular neighborhoods depending on the zeros.

## 2. Complete divergence alternative in the same model

Let \(I\subset(-2,2)\) be an interval with nonempty interior and \(g\) be analytic in a connected neighborhood of \(I\). For the alternative, compare with \(a,b\) in the connected component of the intersection of that neighborhood with \(\{|z|<2\}\) containing \(I\).

If \(g\) is identically one of the two branches there, no zeros occur there. Otherwise, for each subinterval of positive length and each of its complex neighborhoods within the domain of \(g\), there are asymptotically infinitely many zeros. More precisely, if the compact real interval \([u,v]\subset I^\circ\), \(u<v\), contains no contacts of \(g\) with either branch, write \(u=-2\cos\beta_u,\ v=-2\cos\beta_v\) with \(0<\beta_u<\beta_v<\pi\). In a small enlarged phase rectangle around \([\beta_u,\beta_v]\), put
\[
L(\beta)=\log\frac{e^{i\beta}-g(-2\cos\beta)}
                       {e^{-i\beta}-g(-2\cos\beta)}.
\]
Both factors are nonzero after shrinking the rectangle, so a holomorphic logarithm exists there. For sufficiently small fixed \(h>0\), in the window
\[
U_{u,v,h}=\{-2\cos\beta:\ \beta_u<\Re\beta<\beta_v,\ |\Im\beta|<h\},
\]
the zero count and pole count each equal \((n+1)(\beta_v-\beta_u)/\pi+O(1)\). The zeros are simple for large \(n\), and each is labeled by an integer \(k\) with the uniform expansion
\[
\beta_{n,k}=\frac{\pi k}{n+1}
       +\frac{L(\pi k/(n+1))}{2i(n+1)}
       +O\big((n+1)^{-2}\big).
\tag{2}
\]
In particular, every grid point at distance more than \(C/(n+1)\) from the vertical sides gives exactly one such zero. Different choices of the logarithm relabel the grid.

Indeed, the fixed-point equation gives
\[
\frac{T_z(w)-a}{T_z(w)-b}=\frac ab\frac{w-a}{w-b},
\qquad
\frac{m_n(z)-a(z)}{m_n(z)-b(z)}=a(z)^{2n+2}.
\]
The initial ratio is \(a/b=a^2\). In the phase coordinate \(z=-2\cos\beta\), this gives \(m_n(z)=g(z)\) exactly when
\[
2i(n+1)\beta=L(\beta)+2\pi i k.
\tag{3}
\]
The cross ratio at \(m_n=\infty\) is \(1\), whereas \((a-g)/(b-g)\ne1\), so this step introduces no pole as a zero. The phase map is injective, with nonzero derivative, on \(0<\Re\beta<\pi\): equality of cosines requires the angles to differ by an integer multiple of \(2\pi\) up to sign.

In a closed rectangle lying strictly inside the enlarged logarithm domain, \(L\) and its derivative are bounded. Every solution of (3) in the observation window is within \(C/(n+1)\) of its own grid point. On a disk of that radius around each grid point within \(C/(n+1)\) of the window, with \(C>\sup |L|/2\) on a common enlargement, Rouché gives a unique simple root of \(\beta-\pi k/(n+1)-L(\beta)/(2i(n+1))\). For large \(n\) all these disks stay in the enlargement. Distinct labels cannot give the same point by (3); no disjointness of those disks is needed. The fixed horizontal sides cause no loss for large \(n\); only \(O(1)\) grid points lie near the vertical sides. Taylor's estimate for the logarithm proves (2), and the pole count is just the same grid (the alternately ordered roots of the free matrix). Finally, if neither matching identity holds, the contacts are isolated; every open real subinterval has a smaller closed contact-free one, and its window can be taken inside the given neighborhood.

See also the [general matching-germ classification](marletta-nevanlinna-matching-germ-classification.md).

## Scope and attribution

This uses the elementary free Jacobi transfer matrix and its two Weyl branches, not a new free resolvent formula. The exact use is a counterexample to both quantifiers on the 2015 problem sheet, plus the sharp local nonmatching alternative in this free model; no general bound for every shape of complex neighborhood is asserted. A targeted search for the named AIM question, Nevanlinna zero–pole discrepancy, and the free-Weyl counterexample did not locate this exact resolution in an accessible primary source; this is not a priority guarantee.
