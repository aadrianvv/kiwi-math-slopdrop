# Boundedness regularity for Perron solutions is not local

**Theorem.** There is a bounded simply connected planar domain \(\Omega\), with \(0\in\partial\Omega\), such that \(0\) is \(B\)-regular for \(\Omega\), while \(0\) is not \(B\)-regular for \(\Omega\cap B(0,r)\) for **every** \(0<r<1\). In fact \(0\) is strongly regular in Saidi's sense: if a resolutive boundary datum on \(\Omega\) is continuous at 0 with finite value, its Perron solution tends to that value at 0. This gives a negative answer to the \(B\)-regular versus locally \(B\)-regular converse asked in Saidi (1992), §6, and attributed to Armitage and Saidi in Hayman–Lingham Problem 3.33. No assertion is made that the boundary is a Jordan curve.

Here \(B\)-regularity of \(y\) for an open set means that every resolutive datum bounded on some relative boundary neighborhood of \(y\) has a Perron–Wiener–Brelot solution bounded on some interior neighborhood of \(y\). Local \(B\)-regularity means there is a sequence \(r_j\downarrow0\) for which \(y\) is \(B\)-regular in each intersection with \(B(y,r_j)\). The open sets in this latter definition need not be connected.

## 1. The domain and the local failures

Choose pairwise disjoint intervals \(I_j=(\theta_j,\theta_j+\alpha_j)\) with positive lengths and closures in a fixed compact subinterval of \((0,1)\) radians. For example,
\[
 \theta_j=\tfrac14+2^{-j-2},\qquad
 \alpha_j=2^{-j-4},\qquad j\ge1 .
\]
Take
\[
 \Omega=\{1<|z|<2,\ 0<\arg z<1\}
 \ \cup\ \bigcup_{j\ge1}\{0<|z|<3/2,\ \arg z\in I_j\}.
 \tag{1}
\]
This is bounded, and the logarithm \((z\mapsto(\log|z|,\arg z))\) identifies it with a connected open union of horizontal strips meeting one common rectangle. Every horizontal segment in these coordinates from a point to the line \(\log|z|=\log(5/4)\) is inside the union, and that full vertical section is an interval. The two consecutive linear contractions give contractibility, in particular simple connectivity.

For \(0<r<1\), \(\Omega\cap B(0,r)\) is the disjoint union of sectors
\[
 S_j(r)=\{0<|z|<r,\ \arg z\in I_j\}.
\]
Let \(A_j(r)=\{re^{i\theta}:\theta\in I_j\}\) be its open circular arc. Define a nonnegative datum on the boundary of this open union to be \(c_j\) on \(A_j(r)\), and zero elsewhere, including the ends of the arcs and the origin. It is Borel and zero for \(|z|<r\). On each component its harmonic measure integral is finite, because the only nonzero accessible boundary data there have the single finite value \(c_j\). By the harmonic measure characterization of resolutivity on bounded open sets (componentwise integrability), it is resolutive on the entire union. Its solution in \(S_j(r)\) is \(c_j\omega(\cdot,A_j(r),S_j(r))\). At the middle-angle point \(z_j=(r/(j+2))e^{i(\theta_j+\alpha_j/2)}\), this harmonic measure is strictly positive (equivalently by the half-disk kernel below). Choose \(c_j\) to make the value \(j\) at \(z_j\). Then \(z_j\to0\) and the solution is unbounded in every neighborhood of 0. This proves all the local failures.

## 2. A uniform sector inequality

Fix any \(a\in(0,1)\). Suppose \(F\ge0\) is harmonic-measure integrable on \(\partial\Omega\) and vanishes for \(|z|\le a\), and write \(u=H_\Omega F\), a finite nonnegative harmonic function. The standard PWB/harmonic measure identification also gives \(u(z)=\mathbb E_zF(B_{\tau_\Omega})\) for planar Brownian motion, using the completed sigma-field for resolutive data. Equivalently the PWB restriction rule gives the same formulas below, since the boundary data on the sides are zero. Choose
\[
 p_j=\pi/\alpha_j\ge1,\qquad \mu_j=\theta_j+\alpha_j/2,\qquad x_0=(5/4)e^{i/2}.
\]
We prove, for a single absolute constant \(C\),
\[
 u(z)\le C u(x_0)
       \left(\frac{(5/4)|z|}{a^2}\right)^{p_j}
 \quad\text{if }z\in S_j(a),\ |z|\le a/2 .
 \tag{2}
\]

In the smaller sector \(S_j(a)\), \(u\) is the harmonic extension of \(u\) on \(A_j(a)\) with zero data on the sides. Indeed stop Brownian motion at its first exit from this sector. Every sector boundary point other than the open arc is on \(\partial\Omega\) with datum zero (the endpoints are also there, and vertices have zero harmonic measure). On the open arc it is still in \(\Omega\) and the strong Markov property gives the expectation \(u\) from the arc point. This is equality for nonnegative data by monotone convergence and requires no boundedness of \(u\) near the endpoints of the arc.

The conformal map \(\zeta=(e^{-i\theta_j}z/a)^{p_j}\) sends the sector to the upper half unit disk. On its semicircular boundary \(e^{i\phi}\), \(0<\phi<\pi\), the harmonic measure density at \(\zeta\) is the full disk Poisson density at \(e^{i\phi}\) minus that at \(e^{-i\phi}\), by odd reflection across the real diameter. In particular, for \(|\zeta|\le1/2\) it is at most \(C|\zeta|\sin\phi\): subtraction of the two denominators gives numerator \(4(1-|\zeta|^2)\operatorname{Im}\zeta\sin\phi\) before division by their product and \(2\pi\). As \((|z|/a)^{p_j}\le1/2\) in (2), the sector representation yields
\[
 u(z)\le C (|z|/a)^{p_j}
 \int_0^\pi u(ae^{i(\theta_j+\phi/p_j)})\sin\phi\,d\phi .
 \tag{3}
\]

To bound this arc integral use instead the **larger** sector \(S_j(3/2)\subset\Omega\), where \(u\) is nonnegative harmonic. Map it to the upper half unit disk by the corresponding same power, and this half disk to the upper half-plane by \(T(\zeta)=-(\zeta+\zeta^{-1})\). This is a conformal bijection: the two quadratic roots for a given image are reciprocal, exactly one has modulus less than one for a point in the upper half-plane, and its imaginary part is positive by the formula for \(\operatorname{Im}T\). If \(\rho=(a/(3/2))^{p_j}\le2/3\), then \(T(i\rho)=iY\) with \(Y=\rho^{-1}-\rho\), and
\[
 \operatorname{Im}T(\rho e^{i\phi})=Y\sin\phi,\qquad
 |T(\rho e^{i\phi})|\le \rho+\rho^{-1}\le C Y .
\]
The disk Harnack inequality after mapping \(iY\) to zero in the upper half-plane gives, for a positive harmonic function \(U\) there,
\[
 \frac{U(w)}{U(iY)}
 \le\frac{|w+iY|^2}{Y\,\operatorname{Im}w}.
\]
Therefore
\[
 u(ae^{i(\theta_j+\phi/p_j)})\le
 C(\sin\phi)^{-1}u(ae^{i\mu_j}).
 \tag{4}
\]
For the identically zero case the inequality is trivial without division. This controls (3) uniformly, including angular approaches to either wedge wall.

Set \(b=5/4\). Under the same mappings, \(ae^{i\mu_j}\) and \(be^{i\mu_j}\) have images \(iY_a,iY_b\), where
\[
 Y_s=((3/2)/s)^{p_j}-(s/(3/2))^{p_j}.
\]
The exact Harnack factor for two points on the positive imaginary axis is \(Y_a/Y_b\) when \(a<b\), so
\[
 u(ae^{i\mu_j})\le (Y_a/Y_b)u(be^{i\mu_j})
 \le C(b/a)^{p_j}u(be^{i\mu_j}).
\]
Indeed \(1-(b/(3/2))^{2p_j}\ge1-(5/6)^2>0\). The points \(be^{i\mu_j}\) are in a single compact arc in the outer open sector of (1), so \(u(be^{i\mu_j})\le C u(x_0)\) by a fixed Harnack chain. Substitution in (3)–(4) proves (2). None of these constants depends on the vanishing wedge angles.

## 3. Global regularity and exact source

If \(F\) is an arbitrary resolutive datum on \(\partial\Omega\) and \(|F|\le M\) on a relative boundary neighborhood of 0, choose \(a\in(0,1)\) smaller than its radius. The nonnegative datum \(G=|F|\mathbf1_{\{|z|>a\}}\) is harmonic-measure integrable at every point by resolutivity of \(F\). By (2), \(H_\Omega G\) is bounded close to 0, and in fact tends to zero there, since all \(p_j\ge1\) and for sufficiently small \(|z|\) the common base \(b|z|/a^2\) is less than one. The elementary estimate \(|H_\Omega F|\le M+H_\Omega G\) proves \(B\)-regularity of 0. If instead \(F\) is continuous at 0 with finite value \(F(0)\), apply the same estimate to \(F-F(0)\) with \(M\) arbitrarily small by choosing \(a\) small. This also proves the stated strong regularity.

The original source is [Amar Sadi, *Some types of regularity for the Dirichlet problem*, Nagoya Math. J. 126 (1992), 103–124](https://doi.org/10.1017/S0027763000004013), Definitions 2.1 and 6.1 and the question following (6.2), printed p.116. Sadi's Example 1.8 uses a disconnected union to show ordinary regularity need not imply \(B\)-regularity; it does not supply a globally \(B\)-regular domain with every small ball truncation failing. The present construction makes that precise distinction by the shared outer Harnack region and (2). The [Hayman–Lingham research problem list, Chapter 3, Problem 3.33](https://arxiv.org/abs/1809.07200) states the question for bounded open subsets of \(\mathbb R^n\), \(n\ge2\), and attributes it to D. H. Armitage and A. Sadi; the 2019 printed update likewise reports no progress. Targeted searches did not locate a later answer. For the standard harmonic-measure representation and integrable-data characterization, see [Garnett–Marshall, *Harmonic Measure*, Chapter III](https://doi.org/10.1017/CBO9780511546617.004) and [Papadimitrakis, *Notes on Classical Potential Theory*, Theorem 3.2](https://fourier.math.uoc.gr/tmem/lnotes/papadimitrakis%2Bnotes-on-classical-potential-theory.pdf#page=135), the latter explicitly for arbitrary bounded open sets.