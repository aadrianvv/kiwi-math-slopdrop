# Gaussian polynomial unlinking: tail directions without a Morse hypothesis

Research draft, 18 December 2026. This strengthens the directional conclusion of the dominant-ray companion without assuming isolated or nondegenerate maxima. It does not replace that companion's explicit criterion for which individual tied Morse maximizers carry mass.

Let \(X=X_E+Y\) be standard Gaussian on \(E\oplus E^\perp=\mathbb R^n\), with \(k=\dim E\ge2\). Let \(P=P_m+P_{m-1}+\cdots\) be a polynomial on \(E\) of degree \(m\ge2\), and let \(Q\) be any real polynomial on \(\mathbb R^n\). Write
\[
 K=\{v\in\mathbb R^n:\partial_v Q\equiv0\}
\]
for its linear space of translation-invariant directions. Assume only \(\mathbb E[Q(X)^2\mid P(X_E)]=\mathbb EQ(X)^2\).

**Theorem.** Take either sign \(\sigma\) for which \(M=\max_{\theta\in S(E)}\sigma P_m(\theta)>0\), and condition on \(\sigma P(X_E)>Mr^m\). As \(r\to\infty\), every subsequential weak limit of the conditional law of \(X_E/\|X_E\|\) is supported on
\[
 K\cap S(E)\cap \{\theta:\sigma P_m(\theta)=M\}.
 \tag{1}
\]
In particular there is a translation-invariant direction of \(Q\) in a maximizing direction for each applicable sign. Consequently if \(E\) is a two-dimensional input block and the leading *even-degree binary form* takes both signs, full unlinking follows, with arbitrary mixed lower terms and arbitrary ambient polynomial \(Q\): at least one maximizing direction and one minimizing direction lie in \(K\), and those lines are distinct because the top form has even degree. This removes the Morse restriction from the preceding binary sign-indefinite result.

The original [Kagan–Linnik–Rao U-conjecture (1973), as stated by Hong–Hu, §1](https://arxiv.org/pdf/2012.14568#page=1) asks full unlinking for arbitrary independent Gaussian polynomials. An ambient dimension of two is already known; the binary conclusion here concerns one two-dimensional input in arbitrary ambient dimension. No unrestricted full-unlinking statement is claimed. Targeted searches located the known convex, two-dimensional ambient and fixed-chaos cases but no matching general directional theorem or arbitrary-ambient binary sign-indefinite case.

## 1. Polynomial rigidity from bounded tangent-tube restrictions

Let \(\rho_j\to\infty\), \(\theta_j\to u\) be unit vectors in \(\mathbb R^n\). If the restrictions \(h\mapsto Q(\rho_j\theta_j+h)\) to the unit balls of \(\theta_j^\perp\) have uniformly bounded \(L^2\) norms, then \(u\in K\).

Indeed choose orthonormal frames of the tangent spaces converging to a frame of \(u^\perp\) (use a local section near \(u\)). All coefficients of these restrictions in the frame are bounded by norm equivalence in the fixed finite-dimensional space of polynomials of degree at most \(D=\deg Q\) on a unit ball. Write \(Q_D\) for the top homogeneous part. For each degree \(0\le \ell<D\), divide its Taylor coefficient tensor by \(\rho_j^{D-\ell}\) and pass to the limit. Each restricted derivative \(D^\ell Q_D(u)|_{(u^\perp)^\ell}\) is zero. By homogeneity the expansion of \(Q_D(tu+h)\) for \(h\in u^\perp\) then has only its degree-\(D\) term in \(h\), so \(Q_D\) is invariant along \(u\).

Let \(z_j\) be the projection of \(\rho_j\theta_j\) onto \(u^\perp\). The degree-\((D-1)\) Taylor coefficients of the original restrictions are still bounded. Their contribution from \(Q_{D-1}\) is bounded independently of the centers, by homogeneity; the remaining term is the degree-\((D-1)\) polynomial proportional to \(\partial_{z_j}Q_D\), evaluated on the projection of the tangent frame onto \(u^\perp\). These projections are uniformly invertible between the frames for large \(j\), so \(\partial_{z_j}Q_D\) is bounded in polynomial coefficient norm. The linear derivative map \(z\mapsto\partial_z Q_D\) has kernel exactly the translation-invariant space \(K_D\) of \(Q_D\), and is bounded below on its orthogonal complement. The centers' projections onto \(K_D^\perp\) are thus bounded (the omitted \(u\)-part already lies in \(K_D\)). It follows that \(Q_D\) itself is uniformly bounded throughout the unit tangent balls about the centers. Subtract \(Q_D\) and repeat, proving the lemma by induction on \(D\) (constant input is immediate).

In particular for each compact set \(C\) of unit vectors disjoint from \(K\),
\[
 \inf_{\theta\in C,\ \rho\ge L}
   \int_{\substack{h\in\theta^\perp\\ |h|\le1}}
      Q(\rho\theta+h)^2\,dh\ \longrightarrow\ \infty
 \qquad(L\to\infty).
 \tag{2}
\]
Otherwise extract a sequence with \(\rho_j\to\infty\), a limit \(\theta_j\to u\in C\), and bounded integrals, contrary to the lemma.

## 2. Angular tail density and a localized Fisher bound

Change the sign of \(P\) as indicated and write \(M=\max P_m>0\), \(Z_r=\Pr(P(X_E)>Mr^m)\), and \(\nu_r\) for the conditional law of direction. Let \(\mathcal M=\{P_m=M\}\subset S(E)\). If a closed angular set stays a positive distance from \(\mathcal M\), it has a fixed gap in \(P_m\). Bounding lower terms by \(O(1+\rho^{m-1})\) shows its points reaching the threshold must have radius \(\rho\ge(1+\epsilon)r\) for some \(\epsilon>0\) and large \(r\). Conversely a cap of angular radius \(1/r\) at one maximizer, with radii in \([r+C_0,r+C_0+1/r]\), all reaches the threshold for fixed sufficiently large \(C_0\): the leading coefficient loses only \(O(1/r)\) there and lower terms are \(O(r^{m-1})\). Its Gaussian mass is \(\ge c r^{-1}e^{-r^2/2-C_1 r}\), so the angular gap regions have \(\nu_r\)-mass tending to zero. This proves concentration near \(\mathcal M\), without any curvature assumption.

On a fixed angular neighborhood \(\mathcal O\) of \(\mathcal M\) with \(P_m(\theta)>M/2\), the ray threshold is \(\rho>R_\theta(r)\). On compact subsets the implicit-function theorem gives \(R_\theta(r)=r(M/P_m(\theta))^{1/m}+O(1)\) in \(C^2\) and \(\|R_\cdot(r)\|_{C^2}=O(r)\); radial monotonicity holds uniformly beyond a fixed radius there. With respect to normalized sphere measure, the conditional density there is
\[
 p_r(\theta)= Z_r^{-1}\,\overline F_k(R_\theta(r)),\qquad
 \overline F_k(R)=\Pr(\|X_E\|>R).
\]
Writing \(j_k(R)=-\log\overline F_k(R)\), Gaussian radial tails give \(j_k'(R)=R+O(R^{-1})\) and \(j_k''(R)=O(1)\) as \(R\to\infty\). For example two integrations by parts give \(\overline F_k(R)=c R^{k-2}e^{-R^2/2}(1+(k-2)R^{-2}+O(R^{-4}))\); use the exact density-to-tail ratio for \(j_k'\) and differentiate it via \(j_k''=j_k'((k-1)/R-R+j_k')\). It follows that \(\|\nabla\log p_r\|+\|\nabla^2\log p_r\|=O(r^2)\) on compact subsets of \(\mathcal O\), where derivatives are spherical.

Choose a smooth nonnegative cutoff \(\chi\) supported inside \(\mathcal O\), equal to one on a fixed smaller neighborhood \(\mathcal O_0\) of \(\mathcal M\). Spherical integration by parts of \(\chi p_r\nabla\log p_r\) gives
\[
 \int \chi |\nabla\log p_r|^2\,d\nu_r
 =-\int \bigl[\chi\Delta\log p_r+\nabla\chi\cdot\nabla\log p_r\bigr]\,d\nu_r
 \le C r^2 .
 \tag{3}
\]
Only the displayed smooth density on the support of \(\chi\) is used.

## 3. Integrating tangent tubes

If any subsequential limit gives positive mass outside \(K\), concentration near \(\mathcal M\) and weak convergence imply that a compact angular region \(C\subset\mathcal O_0\) disjoint from \(K\) has \(\nu_r\)-mass bounded below by \(c>0\) along a subsequence. Explicitly choose an open ball containing a support point outside \(K\), with closure in \(\mathcal O_0\setminus K\), and use its closure as \(C\). By (3), for fixed sufficiently large \(A\), the good centers
\[
 G_r=\{\theta\in C:\ |\nabla\log p_r(\theta)|\le A r\}
\]
have \(\nu_r(G_r)\ge c/2\). On \(G_r\), \(|\nabla R_\theta(r)|\le C_A\), because \(j_k'(R_\theta)\asymp r\). Also the Hessian of \(R_\cdot(r)\) is \(O(r)\) on a fixed compact neighborhood. Hence if \(\theta'\) is within \(O(1/r)\) of a good center, \(|R_{\theta'}(r)-R_\theta(r)|=O_A(1/r)\).

For each good \(\theta\), let \(T_r(\theta)\subset E\) consist of
\[
 x=(R_\theta(r)+\delta/r)\theta+z,\qquad
 D\le\delta\le D+1,\quad z\in E\cap\theta^\perp,\quad \|z\|\le1 .
\]
Its directions are within \(O(1/r)\) of \(\theta\). Choose fixed \(D>0\) larger than the preceding threshold-difference constant; then \(T_r(\theta)\subset\{P>Mr^m\}\). Its Gaussian density is bounded below by a positive constant times \(e^{-R_\theta(r)^2/2}\), since \(z\perp\theta\) and \(R_\theta(r)\asymp r\). Integrate also over the unit ball \(\|Y\|\le1\) in \(E^\perp\), with its Gaussian density bounded below (a space of dimension zero means unit mass). Together these transverse balls contain the unit ball of the full \(\theta^\perp\). By (2) and the axial width \(1/r\), the integral of \(Q^2\) over this tube with Gaussian measure is at least
\[
 c\, B_r\, r^{-1} e^{-R_\theta(r)^2/2},\qquad B_r\to\infty
\]
uniformly for \(\theta\in G_r\).

Every point in a tube has the center direction within \(O(1/r)\) of its own \(E\)-direction, so the sphere measure of the good centers whose tube contains a fixed point is at most \(C r^{-(k-1)}\). Integrate the tube lower bound over the good centers and apply Tonelli and this overlap bound. Since \(r^{k-2}e^{-R_\theta(r)^2/2}\asymp \overline F_k(R_\theta(r))\), it yields
\[
 \mathbb E[Q^2\,\mathbf 1_{\{P>Mr^m\}}]
 \ \ge\ c' B_r\int_{G_r}\overline F_k(R_\theta(r))\,d\sigma(\theta)
 =c' B_r Z_r\nu_r(G_r).
\]
After division by \(Z_r\), this contradicts the constant conditional moment. Every weak limit is consequently supported in \(K\), as well as in \(\mathcal M\), proving (1).