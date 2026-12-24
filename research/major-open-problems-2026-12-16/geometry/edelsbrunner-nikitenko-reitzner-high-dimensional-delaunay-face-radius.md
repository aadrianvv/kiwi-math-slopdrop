# Fixed-dimensional faces in high-dimensional Poisson–Delaunay mosaics: exact intensity and empty-radius profile

Research proof, 19 December 2026. Companion to **Exact high-dimensional asymptotics of every fixed-type Poisson–Delaunay Morse interval**.

[Edelsbrunner–Nikitenko–Reitzner, Adv. Appl. Probab. 49 (2017), 745–767, §6 Question 1](https://pub.ista.ac.at/~edels/Papers/2017-J-04-Poisson.pdf#page=18) ask for the high-dimensional behavior of their \(C_{\ell,k}^n\) and \(D_j^n\). For all fixed face dimensions we obtain the sharp expected face intensity, their *actual* radius limit (not just the radius in the affine span), and the scale of the upper Morse interval index. On the Voronoi side this sharpens the exponential-base law in [Irlbeck–Kabluchko–Müller (2025), Theorem 6](https://arxiv.org/pdf/2506.02607#page=4) to a full equivalent in probability and in \(L^1\), and also determines the empirical distance-to-face profile in one cell. The 2025 paper's relative variance bound for an auxiliary, non-face tuple count is explicitly used for that last strengthening. [Kabluchko (2021)](https://doi.org/10.1016/j.aim.2021.107612) already gave finite-dimensional expected Voronoi face numbers. In codimension one, [Irlbeck's September 2026 thesis, Chapter 3](https://hdl.handle.net/11370/f85533d6-9576-4050-87de-6144058a90a7) already identifies the mean Poisson–Voronoi degree as \(n2^n/e\) ([author's summary](https://www.matthiasirlbeck.com/)); our \(j=1\) expectation is therefore a recovery, not a new value. The sharp higher fixed-codimension equivalents and actual least-empty-radius/Morse-index laws are the scope here. The present analysis is for fixed \(j\), not growing \(j\); it does not assert relative variance bounds for the true face count.

## 1. Statement

Let \(\Pi\) be homogeneous Poisson of intensity \(\lambda=\lambda_n>0\) in \(\mathbb R^n\), \(\kappa_n\) the unit ball volume. Write \(\lambda D_j^n\) for the intensity of \(j\)-faces of its Delaunay mosaic, with any translation-covariant center per face. Fix \(j\ge1\). With \(a_j,v_j\) as in the companion,
\[
  D_j^n\ \sim\ \frac{n^j}{e^j j!}C_{j,j}^n
       \ \sim\ \frac{a_j}{e^j j!}\,n^{(3j-1)/2}v_j^n .                \tag{1}
\]
The case \(j=0\) has \(D_0^n=1\). For a typical \(j\)-face, sampled by its intensity measure, let \(r\) be its circumradius measured in its own affine span, \(R\) the least radius of an empty circumsphere through its vertices (the source's radius function), and \(K_{\mathrm{up}}\) the dimension of its upper Morse interval simplex. Then
\[
  \left(\frac{\lambda\kappa_n r^n}{n},
         \frac{\lambda\kappa_n R^n}{n},
         \frac{K_{\mathrm{up}}}{n}\right)
   \Longrightarrow (U e^{-U},U,U),\qquad
  P(U\le u)=(e u e^{-u})^j \quad(0\le u\le1).                        \tag{2}
\]
The distribution function is zero below zero and one above one. For the Palm typical Voronoi cell \(V\), its number \(f_{n-j}(V)\) of faces of codimension \(j\) is asymptotic to \((j+1)D_j^n\) in probability and in \(L^1\) after division by this deterministic equivalent. The empirical law over those faces \(G\) of
\(\lambda\kappa_n \operatorname{dist}(0,G)^n/n\) converges weakly in probability to the same law \(U\).

## 2. A sharp Palm test, including the actual smallest empty radius

For a fixed inserted nondegenerate \(j\)-simplex with affine circumcenter zero, affine span \(L\) and affine circumradius \(r\), all possible ambient circumcenters are in \(L^\perp\). A center \(y\in L^\perp\) has squared radius \(r^2+|y|^2\). Put \(a=\lambda\kappa_n r^n\), and represent Poisson radii about zero by \(r(T_i/a)^{1/n}\) with \(T_i\) the successive times of a unit-rate Poisson process, and independent uniform directions \(U_i\). Writing \(y=(r/\sqrt n)z\), the ball is empty exactly when
\[
 \sqrt n\, U_i\cdot z\ \le\ n\sinh\!\left(\frac{\log(T_i/a)}{n}\right)
                       \quad \text{for all }i.                      \tag{3}
\]
This follows by comparing \(|x_i-y|^2\) to \(r^2+|y|^2\) and cancelling \(|y|^2\); the only tuple parameter is \(a\), not its angular shape. Let \(q_n(a)\) be the minimum \(|z|\) in (3), taken to be \(+\infty\) when infeasible. A minimum exists otherwise by closedness and coercivity. A valid center is precisely a common Voronoi point of the inserted vertices, so feasibility is precisely the Delaunay-face condition.

Fix \(s>0\) and \(a=ns\). We prove \(q_n(ns)\to q(s)\) in probability if \(0<s<1/e\), where \(q(s)^2/2=u(s)\in(0,1)\) solves \(u e^{-u}=s\); for \(s>1/e\) there is no feasible center with probability tending to one. No assertion at the single boundary \(s=1/e\) is needed.

First truncate at \(N=\lceil n^{7/4}\rceil\). Write \(U_i=G_i/|G_i|\) for independent \(n\)-dimensional standard Gaussians, and \(A_i\) their \(L^\perp\) components. The \(A_i\) form a standard Gaussian \(N\times(n-j)\) matrix \(A\). Uniformly over \(i\le N\), the true right sides of the inequalities \(A_i\cdot z\le |G_i| \sqrt n\,\sinh(\log(T_i/a)/n)\) differ from \(\log(T_i/a)\) by \(o(1)\) in probability: with probability tending to one \(T_1\ge n^{-3}\), \(T_N\le2N\) and \(\max_{i\le N}||G_i|/\sqrt n-1|=O(\sqrt{\log n/n})\). Thus for any fixed \(\eta>0\) the true system is sandwiched between the two systems \(Az\le b^\pm\) with \(b_i^\pm=\log(T_i/(ns))\pm\eta\). Those comparison thresholds are independent of \(A\); no such independence of the true thresholds is assumed.

For a prescribed radius cutoff \(Q\), test the sign of
\(\min_{|z|\le Q}\max_{w\in\Delta_N}(w^TAz-w^Tb)\), where \(\Delta_N=\{w\ge0,\ \sum w_i=1\}\). Nonpositive means feasibility. Conditional on the arrivals, both sets are compact convex and the added coupling is linear, so the two-sided [convex Gaussian min-max comparison, Theorem II.1(i)–(ii), PDF pp. 5–6](https://arxiv.org/pdf/1408.4837#page=5) applies against
\[
 \min_{0\le\rho\le Q}\max_{w\in\Delta_N}
        \{w\cdot(\rho g-b)-\rho |h|\,|w|\},
\]
with independent standard Gaussian \(g\in\mathbb R^N,h\in\mathbb R^{n-j}\). In obtaining this formula, for fixed \(\rho=|z|\) choose \(z\) opposite \(h\); this minimizes every inner objective simultaneously because \(|w|\ge0\). Define \(L_n(\rho)=|(\rho g-b)_+|-\rho |h|\). If some \(L_n(\rho)\le-\epsilon\sqrt n\), the auxiliary minimum is at most \(-\epsilon\sqrt{n/N}\): use \(w\cdot v\le |w||v_+|\) and \(|w|\ge N^{-1/2}\). If all \(L_n(\rho)\ge\epsilon\sqrt n\), then the auxiliary minimum is at least \(\epsilon\sqrt{n/N}\) by testing, at each \(\rho\), \(w=(\rho g-b)_+/\|(\rho g-b)_+\|_1\). The strict margins allow the corresponding Gaussian comparison tail estimates at half those margins. Using the simplex, not an unrestricted nonnegative unit ball with vertex zero, is essential to retain the strict negative margin.

For \(b_i=\log(T_i/(ns))+\eta'\), with \(\eta'\) either sign of \(\eta\), uniformly for \(\rho\in[0,Q]\),
\[
 \frac1n|(\rho g-b)_+|^2
  \ \xrightarrow{\mathbb P}\
 \int_0^\infty \mathbb E(\rho Z-\log(x/(s e^{-\eta'})))_+^2\,dx
            =2s e^{-\eta'}e^{\rho^2/2}.                             \tag{4}
\]
Here \(Z\) is standard normal; substitute \(x=s e^{-\eta'}e^t\) and integrate \(e^t(\rho Z-t)_+^2\) first. Details of uniformity: with probability tending to one, \(T_i/i=1+o(1)\) uniformly for \(i\ge(\log n)^3\) and \(i\le N\), by the exponential arrival-sum tails (use relative tolerance \((\log n)^{-1/2}\)). Before that cutoff, the \(O(\log n)\) bound on the logarithms and the Gaussian second moment make the divided contribution \(o_{\mathbb P}(1)\) uniformly. At \(i/n\) near zero, bound the remaining squared summands and their means by a constant times \(1+g_i^2+|\log(i/n)|^2\); the integrated logarithmic square is finite and its integral to \(\delta\) tends to zero. On each compact \(i/n\)-interval away from zero, the Gaussian variance bound gives convergence to the Riemann integral for fixed \(\rho\); the averaged Lipschitz bound in \(\rho\) and a finite mesh give uniformity. For large \(i/n\), uniformly bound the positive part by \((Q|g_i|-\log(i/n)+C)_+\); its expected square has integrable log-Gaussian decay, so the normalized tail vanishes uniformly as the cutoff grows. The omitted highly improbable arrival events do not need moment estimates. Also \(|h|/\sqrt n\to1\).

By (4) the auxiliary gap \(L_n(\rho)/\sqrt n\) tends uniformly to
\(\sqrt{2s e^{-\eta'} e^{\rho^2/2}}-\rho\). At \(\eta'=0\) its negative region is exactly \(s<(\rho^2/2)e^{-\rho^2/2}\). This function increases to \(1/e\) at \(\rho=\sqrt2\) before decreasing. For \(s<1/e\) every cutoff below \(q(s)\) has strictly positive gap on its entire interval; choose \(\eta>0\) small so this holds for the upper system. For every cutoff above \(q(s)\), some smaller radius has strictly negative gap, still so for the lower system with small \(\eta\). Apply Gaussian comparison as just described and then the uniform true-threshold sandwich.

For \(s>1/e\), no radius-bounded solution occurs with high probability. There is also a fixed bound on the norm of any *possible* solution of the finite true system, with probability tending to one. Consider \(i\) in a block from \(n\) to \(B n\) with a large fixed \(B\); all its right sides are bounded above by a constant depending on \(s,B\). With probability \(1-e^{-cn}\) the independent Gaussian rows in this block satisfy \(\inf_{|v|=1}\max_i A_i\cdot v\ge c\): for each fixed \(v\), a fixed fraction have \(A_i\cdot v>1\) except with exponentially small probability; control the Euclidean norm of the positive-part vector over a fixed fine net using the Gaussian matrix operator-norm upper bound \(C\sqrt{Bn}\) (itself by the usual sphere net and chi-square tails). Choose \(B\) large enough for the union bound. Then a feasible vector's norm is bounded by the maximum right side divided by \(c\). Thus finite infeasibility holds with high probability in the supercritical case, with no exception at escaping norms.

In the subcritical case choose a finite-system witness \(|z|<Q\) measurably using only the first \(N\) marked points, for any fixed \(Q>q(s)\). Strict negative comparison margin gives such a witness with strict inequalities for the true system, so a first admissible rational point from a fixed enumeration suffices. For \(i>N\) with \(T_N\ge N/2\), use \(n\sinh(\log(t/a)/n)\ge\log(t/a)\) and the standard sphere-coordinate bound \(P(\sqrt n\,U\cdot z>b)\le C e^{-c b^2/Q^2}\) for \(|z|\le Q,b\ge0\). Conditional on the first \(N\) marks, the later times are an independent rate-one PPP above \(T_N\) and directions are still independent. The expected number violating this chosen center is at most
\[
 C\int_{N/2}^\infty e^{-c(\log(t/(ns)))^2/Q^2}\,dt=o(1);
\]
substitution \(v=\log(t/(ns))\) shows decay faster than any power of \(n\). A union bound extends the witness to all points. The converse lower bounds for \(q_n\) already applied to the finite system, proving the claimed limit and feasibility threshold. Moreover on feasibility the least empty radius satisfies
\[
  \frac{\lambda\kappa_n R^n}{n}=\frac an(1+q_n(a)^2/n)^{n/2}
             \ \xrightarrow{\mathbb P}\ s e^{q(s)^2/2}=u(s)
                           \qquad(0<s<1/e).                         \tag{5}
\]

## 3. Spherical BP integration, the Morse mark and actual-cell concentration

Denote by \(p_n(a)=P(q_n(a)<\infty)\) the Palm feasibility probability. It has a uniform integrable tail on the scale \(a=ns\). For \(a\ge 16n\), with probability \(1-e^{-c a}\) the ball of radial arrival mass \(a/2\) contains at least \(a/4\) competing nuclei. All give strictly negative right side in (3). Feasibility would require their projections in \(L^\perp\) to lie in a common open halfspace through zero. Conditional on their count and radii, those projected directions are independent, centrally symmetric and in general position. Wendel's formula bounds the probability by \(e^{-c' a}\), since this count is at least four times the projected dimension. Thus \(p_n(a)\le C e^{-c''a}\) for \(a\ge16n\).

By [the source's spherical BP formula (11)](https://pub.ista.ac.at/~edels/Papers/2017-J-04-Poisson.pdf#page=8) and the Poisson Mecke formula, the angular integral over a candidate affine \(j\)-simplex is independent of \(a\), the radial measure is proportional to \(a^{j-1}da\), and the acceptance factor is \(p_n(a)\). Summing the source's formula for \(C_{\ell,j}^n\) over all visible patterns instead counts precisely those whose **affine** circumball is empty, with acceptance factor \(e^{-a}\); hence the proportionality factor per unit intensity is \(\sum_{\ell=0}^j C_{\ell,j}^n/\Gamma(j)\). This comparison computes the same simplex intensity even though the centers used for the integration are affine circumcenters, not minimum-empty centers. Indeed for any translation-equivariant marks and any chosen center, integrating the affine-center coordinate \(c\in\mathbb R^n\) against the indicator \(c+\text{mark displacement}\in\Omega\) gives \(|\Omega|\); translation invariance makes the displaced background law independent of \(c\). This is also the elementary mass-transport identity for changing centers.

Since \(v_\ell<v_j\) for \(\ell<j\), the fixed-interval theorem gives \(\sum_{\ell=0}^j C_{\ell,j}^n\sim C_{j,j}^n\). Dominated convergence using §2 and the uniform large-\(a\) tail yields
\[
 \frac{1}{n^j}\int_0^\infty a^{j-1}p_n(a)\,da
       \longrightarrow \int_0^{1/e}s^{j-1}ds=\frac{1}{j e^j}.
\]
This proves (1); the same dominated convergence with bounded continuous marks in (5) proves the joint typical-face law \((a/n,\lambda\kappa_n R^n/n)\Rightarrow(Ue^{-U},U)\). Indeed the first marginal has CDF \((e s)^j\) on \([0,1/e]\). Finally, by the source's Theorem 1 and equations (4)–(6), conditional on \(K_{\mathrm{up}}=k\) for a typical \(j\)-face, \(\lambda\kappa_n R^n\) is Gamma\((k,1)\), independent of the lower interval index. This remains true under counting faces inside each interval because the multiplicity factor in (4) depends only on the two dimensions. Its variance is \(k\le n\), so the second and third coordinates of (2) differ by \(o_{\mathbb P}(1)\), proving the full joint claim.

For a Palm typical Voronoi cell, anchor one simplex vertex at its nucleus zero. Each Delaunay \(j\)-face contributes to exactly \(j+1\) nuclei's codimension-\(j\) face lists. Thus the anchored expected tuple counts for the above simplex intensities, divided by the nucleus intensity, multiply the one-per-face answer by \(j+1\). This applies to any translation-invariant restriction on the two radii. Conversely the actual distance \(\operatorname{dist}(0,G)\) of an associated Voronoi face \(G\) is the smallest empty radius, by the allowed-center description in (3).

For a fixed \(c\in(0,1]\), compare the count of true faces with least radius mass divided by \(n\) at most \(c\), to the deterministic-test count of all \(j\)-tuples with affine circumradius mass at most \(n c e^{-c}\) (counting unordered tuples in both). Their expected symmetric difference is \(o(D_j^n)\) by the same anchored Mecke integral: for each \(s\ne 1/e,c e^{-c}\), the two predicates agree in probability by (5) and the feasibility threshold, and the large-\(s\) bound still applies. For the total true count use \(s\le1/e\) for the proxy. The proxy is exactly the tuple count in [Irlbeck–Kabluchko–Müller, Lemma 31(ii) and its proof](https://arxiv.org/pdf/2506.02607#page=21), divided by \(j!\) if using their ordered convention. By scaling take \(\lambda\kappa_n=1\), so its cutoff is \(r_n=(n c e^{-c})^{1/n}\to1\). Their relative variance proof is uniform here: each ordered overlap term for \(j+\ell\) distinct entries, \(\ell<j\), scales as \(r_n^{n(j+\ell)}\) while the squared mean scales as \(r_n^{2nj}\). Since \(r_n\ge1\) eventually, the overlap ratios are no larger than their \(r=1\) counterparts, which tend to zero in Lemma 31(ii). Hence the proxy relative error tends to zero in \(L^2\). The expected symmetric-difference bound transfers the normalized true count in \(L^1\); dividing by the total normalized true count gives the limiting CDF in probability and therefore weak convergence of the empirical laws (the limiting CDF is continuous). This proves the claimed upgrade of the 2025 result without treating its \(n\)-th-root asymptotic as if it supplied a prefactor.