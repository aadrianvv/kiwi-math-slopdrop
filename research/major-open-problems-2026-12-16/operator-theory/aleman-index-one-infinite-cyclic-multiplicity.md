# Aleman's cyclic-multiplicity question: index one and infinitely many generators

## 1. The prescribed scope

[Alexandru Aleman, *Cyclic multiplicity of spaces of analytic functions*, Oberwolfach Report 36/2005, §5, printed p. 2086](https://ems.press/content/serial-article-files/46010?nt=1#page=44), asks for a Hilbert space \(\mathcal H\) continuously embedded in \(\operatorname{Hol}(\mathbb D)\) such that multiplication \(M_z\) by \(z\) is bounded, \(\sigma(M_z)=\overline{\mathbb D}\), and \(\dim\mathcal H/(M_z-\lambda)\mathcal H=1\) at every \(\lambda\in\mathbb D\), but such that no finite set of vectors generates \(\mathcal H\) under polynomial multiplication and norm closure. His account credits [Atzmon's 2001 Wiener-algebra ideal examples](https://doi.org/10.1090/S0002-9939-00-05759-2) in Banach spaces and unpublished noncyclic Hilbert examples for which finite generation was not known. The construction below gives such a Hilbert space; the obstruction is infinitely many independent bounded trace functionals at different approaches to the *same* boundary point. It does not assert the claim within any one standard weighted Bergman or Hardy space. The one-functional observation has a related antecedent in [Esterle (2021), §4 Proposition 4.1](https://arxiv.org/pdf/2005.02695#page=10); the new obstruction uses infinitely many independent traces at the same point. Targeted searches for the literal Aleman question, infinite cyclic multiplicity and the division property located no prior Hilbert example with this scope.

## 2. Independent traces by entire approximation

Choose pairwise disjoint closed angular intervals \(I_j\subset (0,\pi/4)\), \(j\ge1\), each separated by open gaps from its neighbors, tending only to angle zero; for example \(I_j=[2^{-j},(5/4)2^{-j}]\). Write \(\theta_j\) for the midpoint, and choose \(R_j\to\infty\), \(R_j>2\), large enough that the closed unit disk about \(r e^{i\theta_j}\) is contained in
\[
 E_j=\{w: |w|\ge R_j,\ \arg w\in I_j\}
 \quad\text{whenever }r\ge R_j+2.
\]
Indeed the angular-side distances are \(r\) times the sine of the fixed half-width, and the radial distance from \(\{|w|<R_j\}\) is at least two. Let \(E=\bigcup_j E_j\), closed by local finiteness. The complement of \(E\) in the Riemann sphere is connected and locally connected at infinity. To see both claims, every finite point outside \(E\) can be joined to infinity without decreasing its radius: if its angle lies in some \(I_j\), its radius is less than \(R_j\), so first rotate on that circle within \(I_j\) to a nearby open adjacent gap; otherwise keep the original angle. Then go out along the resulting ray. The origin can leave by a ray of negative argument. Thus in particular the intersections of the complement with \(\{|w|>R\}\cup\{\infty\}\) form a connected neighborhood basis at infinity.

Apply [Arakelian's entire uniform approximation theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=3049&wshow=paper) to the continuous function equal to \(\delta_{ij}e^w\) on \(E_j\), holomorphic on the interior of \(E\), for each fixed \(i\). The hypotheses are exactly a connected, locally connected-at-infinity complement in the sphere; see also [the standard theorem formulation](https://doi.org/10.1017/CBO9780511526220.005). We obtain an entire \(G_i\) within absolute error 1. Set \(F_i(w)=e^{-w}G_i(w)\); for \(w\in E_j\),
\[
 |F_i(w)-\delta_{ij}|\le e^{-\operatorname{Re}w}.
\]
Cauchy's estimate on the disk of radius one at \(w=r e^{i\theta_j}\), \(r\ge R_j+2\), gives \(|F_i'(w)|\le e^{\,1-\operatorname{Re}w}\). Both bounds are uniform in \(i,j\) (the derivative is taken locally after subtraction of the constant \(\delta_{ij}\)).

Let \(\Phi(z)=(1+z)/(1-z)\), mapping the disk to the right half-plane. Let \(\gamma_j\) be the image of the ray \(\{re^{i\theta_j}:r\ge R_j+2\}\) by \(\Phi^{-1}\), with limit endpoint \(1\) not included. The arc length of \(\gamma_j\) is at most \(2/(R_j+2)\), by integrating \(2/|1+w|^2\) along the ray and using \(\operatorname{Re}w\ge0\). Let \(f_i=F_i\circ\Phi\). Along \(\gamma_j\), \(\operatorname{Re}w\ge r/\sqrt2\) and \(\Phi'(z)=(1+w)^2/2\). It follows that
\[
 \lim_{\gamma_j\ni z\to1} f_i(z)=\delta_{ij},
 \qquad
 \sup_{i,j}\sup_{z\in\gamma_j} \big(|f_i(z)|+|f_i'(z)|\big)<\infty.
 \tag{1}
\]

## 3. The Hilbert space and its exact spectrum

Choose a radial disk weight \(0<\rho\le1\), bounded below by a positive constant on each compact subdisk, such that all \(f_i\) belong to \(L^2(\rho\,dA)\). For instance, put \(r_n=1-2^{-n}\) for \(n\ge0\), and on \(r_{n-1}\le |z|<r_n\) use the constant
\[
 \rho_n=\frac{2^{-n}}{1+\sum_{i=1}^n\ \sup_{|z|\le r_n}|f_i(z)|^2}.
\]
For each fixed \(i\), all annuli from \(n=i\) on have \(\rho_n |f_i|^2\le2^{-n}\); the finitely many earlier annuli are relatively compact. Define \(\mathcal H\) to be all holomorphic functions with finite squared norm
\[
 \|f\|_{\mathcal H}^2
 =\int_{\mathbb D}|f|^2 \rho\,dA+
 \sum_{j\ge1}2^{-j}\int_{\gamma_j}\big(|f|^2+|f'|^2\big)\,ds.
 \tag{2}
\]
The area term controls uniform convergence, with all derivatives, on compact subsets by the submean and Cauchy inequalities. Thus a Cauchy sequence for (2) has a locally uniform holomorphic limit. Applying Fatou to the squared differences, both in disk area and over the countably weighted family of arc integrals, shows convergence in the norm and finiteness of the limit norm. Hence this is a Hilbert space with continuous Fréchet-space inclusion. It contains every polynomial by finite total weighted arc length, and every \(f_i\) by (1) and the choice of \(\rho\).

Multiplication by any holomorphic \(a\) with both \(a,a'\) bounded in the disk is bounded for (2), by the derivative product rule. This applies to \(a(z)=z\), and to \(a(z)=1/(z-\lambda)\) when \(|\lambda|>1\); the latter multiplication is the inverse of \(M_z-\lambda\). For \(\lambda\in\mathbb D\), the range is precisely the closed hyperplane \(\{f:f(\lambda)=0\}\). For the nontrivial inclusion take \(f(\lambda)=0\) and divide by \(z-\lambda\) holomorphically. On the complement of a fixed small closed disk centered at \(\lambda\), the quotient and its derivative are pointwise bounded by a constant times, respectively, \(|f|\) and \(|f|+|f'|\). On the small disk the quotient is \(\int_0^1 f'(\lambda+t(z-\lambda))\,dt\); its derivative is the same integral with \(t f''\). Both are therefore uniformly bounded there by local Cauchy estimates in the area norm. The measures in (2) have finite total mass, so these bounds apply even if a curve crosses the small disk or passes through \(\lambda\). This proves the division claim. Point evaluation is nonzero because \(1\in\mathcal H\). Consequently the range has codimension one for every interior \(\lambda\), and spectrum contains \(\mathbb D\), hence its closure, with nothing outside.

For \(f\in\mathcal H\), each arc has positive finite length \(\ell_j\). The restriction has a finite limit at its endpoint, since the variation of \(f\) over any tail of the arc is bounded by the square root of the tail length times the \(L^2\) norm of \(f'\) there. Its limit functional \(L_j\) is bounded: \(|L_j(f)|\le \ell_j^{-1/2}\|f\|_{L^2(\gamma_j)}+\ell_j^{1/2}\|f'\|_{L^2(\gamma_j)}\), by averaging the starting value over the arc and applying Cauchy–Schwarz. All satisfy \(L_j(M_z f)=L_j(f)\), and (1) gives \(L_j(f_i)=\delta_{ij}\), so they are linearly independent. If \(m\) vectors generated \(\mathcal H\), some nonzero linear combination of \(L_1,\ldots,L_{m+1}\) would annihilate the generators, hence all their polynomial multiples and their closed span, a contradiction. This completes the example.