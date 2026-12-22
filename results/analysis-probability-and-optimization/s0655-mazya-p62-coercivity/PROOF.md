# Elliptic coercivity from capacitary translation profiles, including \(L^2\)

Let \(L(D)\) be a scalar constant-coefficient elliptic operator of order \(m\ge1\) in \(\mathbb R^d\), and let \(\Omega\) be any open set. Fix \(1\le p\le\infty\). For a closed \(F\subset\mathbb R^d\), an integer \(R\ge1\), and a smooth \(\phi\) on \(\overline B_{2R}\), define the local capacity seminorm
\[
 D_{F,R}(\phi)=
 \inf\left\{\|w\|_{\mathcal X_p(B_{2R})}:\
 w\in C_c^\infty(B_{2R}),\
 w=\phi\ \text{in a neighborhood of }F\cap\overline B_R\right\}. \tag{1}
\]
For \(1<p<\infty\) one may use the ordinary \(\mathcal X_p=W^{m,p}\) norm, and in particular this choice is independent of \(L\). For either endpoint, use
\[
 \|w\|_{\mathcal X_p(B)}=\|w\|_{W^{m-1,p}(B)}+\|Lw\|_{L^p(B)}. \tag{2}
\]
The graph norm (2) works at all \(p\) and is uniformly equivalent to \(W^{m,p}\) on compactly supported functions when \(1<p<\infty\). A **translation-limit capacity profile** of \(\Omega\) is a sequence of seminorms \(D_R\) which arise simultaneously as limits of \(D_{\Omega^c-y_j,R}\) for some sequence of translations, on all rational-coefficient polynomials (rational real and imaginary parts in the complex case). The limits uniquely extend to every smooth \(\phi\), as explained below. Translations need not escape to infinity.

**Theorem.** The estimate
\[
 \|u\|_{L^p(\Omega)}\le C\|Lu\|_{L^p(\Omega)}
 \qquad(u\in C_c^\infty(\Omega)) \tag{3}
\]
holds if and only if no translation-limit capacity profile of \(\Omega\) has a nonzero bounded entire \(L\)-solution \(v\) satisfying \(D_R(v)=0\) for every integer \(R\ge1\).

This gives a capacitary criterion for the scalar elliptic case of the actual \(L^2\) inequality (7.6) in [Maz’ya (2018), Problem 62, PDF pp. 31–32](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=31); for the explicitly printed \(\Delta+1\) follow-up it gives a criterion for every \(p\). It is a same-package extension of [the high-\(p\) Chabauty jet criterion](mazya-elliptic-coercivity-chabauty-jet-criterion.md), whose simpler geometric profiles are insufficient at low \(p\). Neither nonelliptic wave/heat operators nor a Dirichlet realization with only zeroth boundary trace are asserted here. The local Hilbert corrector energy is the established relative-capacity construction (compare [Noll 1999, Definition 3.1 and Proposition 3.2](https://www.numdam.org/article/JEDP_1999____A8_0.pdf#page=4); his spectral perturbation bounds concern a different spectral comparison). The new point is to organize these local data into translation limits tested on individual bounded entire solutions. The domain data in (1) use only **local polynomial capacities of translated complements**, not approximate solutions to the original PDE; the operator selects the bounded entire spectral test solutions. In \(L^2\) even the domain data are operator-independent. No earlier source for this exact profile criterion was found in targeted searches.

## 1. Profiles and a local compactness lemma

The infimum (1) is a seminorm by linearity of the admissible neighborhoods and the triangle inequality. A fixed cutoff \(\chi\in C_c^\infty(B_{2R})\) equal to one on a neighborhood of \(\overline B_R\) makes \(w=\chi\phi\) admissible. Hence
\[
 |D_{F,R}(\phi)-D_{F,R}(\psi)|
 \le D_{F,R}(\phi-\psi)\le C_R\|\phi-\psi\|_{W^{m,p}(B_{2R})},
\]
uniformly in \(F\). Smooth functions on the closed ball are approximable in \(C^m\) by polynomials (extend smoothly beyond the ball, convolve with Gaussians, and truncate the uniformly convergent Taylor series of each smoothed function on the ball). Rational coefficients suffice. Thus a profile on the countable tests determines the limits for every smooth function; every translation sequence has a subsequence with a profile by boundedness and diagonal selection. Equivalently for \(p=2\) use orthogonal projection in \(H_0^m(B_{2R})\): \(D_{F,R}(\phi)^2\) is the squared distance of \(\chi\phi\) to \(\overline{C_c^\infty(B_{2R}\setminus(F\cap\overline B_R))}^{H^m}\). Indeed subtracting \(\chi\phi\) from any admissible corrector gives exactly such a supported smooth function. This distance is the quadratic form of the complementary orthogonal projection, and its limits are restrictions of forms of positive contractions obtained along weak-operator subsequences. Thus the \(L^2\) profile can be described by countably many local quadratic capacity data on polynomials.

We will use the following local form of elliptic compactness, valid including \(p=1,\infty\). If smooth \(u_j\) are bounded locally in \(L^p\) and \(Lu_j\to0\) locally in \(L^p\), a subsequence converges locally in the graph norm (2) to a smooth entire \(L\)-solution. For \(1<p<\infty\) it also converges locally in \(W^{m,p}\).

For details, let \(P\) be the Fourier multiplier of symbol \(a(\xi)=(1-\zeta(\xi))/L(i\xi)\) where \(\zeta\) equals one on a large ball containing all real zeros of the symbol. It is smooth of order \(-m\); \(PL=I-Q\) with \(Q\) the smoothing multiplier \(\zeta\). The kernel of \(P\) and all its derivatives of orders \(k\le m-1\) are in \(L^1\), and the kernel is smooth off zero. Indeed on dyadic frequency annuli \(2^j\), after scaling to a fixed annulus the symbol multiplied by \(2^{mj}\) has uniform smooth norms. The inverse Fourier kernels after \(k\) derivatives have \(L^1\) norms \(O(2^{(k-m)j})\), by uniform Schwartz estimates after rescaling. The same scaled bounds give convergence of all differentiated kernels on compact sets separated from zero. Any bounded-frequency remainder has a smooth rapidly decreasing kernel.

Take a smooth cutoff \(\eta\) equal to one on a slightly larger ball than the compact region of interest. The identity
\[
 \eta u_j=P(\eta Lu_j)+P([L,\eta]u_j)+Q(\eta u_j)
\]
has first term tending to zero in \(W^{m-1,p}\) by the kernel bounds. On the compact region the commutator kernel acts over the separated shell, and integrating by parts transfers all derivatives of \(u_j\) to smooth bounded kernels and coefficients. With the \(Q\) term this yields uniform \(C^s\) bounds there for every fixed \(s\), from the local \(L^1\) bound on \(u_j\). Rellich or Arzelà–Ascoli on smaller balls, and a diagonal argument, give strong local \(W^{m-1,p}\) convergence; the limit solves \(Lv=0\) distributionally, is smooth by the same local parametrix, and the \(L^p\) residual convergence gives strong graph convergence. On compactly supported tests the usual order-zero multiplier theorem applied to derivatives of order \(m\) of \(P\) gives, for \(1<p<\infty\), \(\|w\|_{W^{m,p}}\lesssim \|w\|_p+\|Lw\|_p\) (the \(Q\) term is smoothing). The reverse graph-norm bound is immediate. Applying this to cutoffs of the differences gives the local \(W^{m,p}\) convergence, because their commutators involve derivatives only through order \(m-1\).

The same local formula for \(Lv=0\) bounds each fixed derivative at the center of a unit ball by a constant times the \(L^1\)-mass on a slightly larger ball. The constants are uniform under translation. A bounded-overlap covering and Hölder therefore bound the lower-derivative \(L^p\) norms in \(B_{2R}\) by \(C\|v\|_{L^p(B_{4R})}\), for large \(R\), also at \(p=1,\infty\).

## 2. Necessity from a failing sequence

For finite \(p\), take \(\|u_j\|_p=1\), \(\|Lu_j\|_p=\epsilon_j\to0\), with zero extensions of \(u_j\in C_c^\infty(\Omega)\). Fix \(N>d\), \(w(x)=(1+|x|)^{-N}\). Set
\[
 A_j(y)=\int w(x-y)|u_j(x)|^p dx,\qquad
 B_j(y)=\int w(x-y)|Lu_j(x)|^p dx,\qquad
 C_j(y)=\int_{B_1(y)}|u_j(x)|^p dx .
\]
Under probability density \(A_j/\int w\), the means of \(B_j/A_j,C_j/A_j\) are respectively \(\epsilon_j^p,|B_1|/\int w\). The latter random variable is bounded by \(2^N\); it therefore exceeds a fixed positive constant on a set of uniformly positive probability. Markov chooses a center \(y_j\) in that set with \(B_j(y_j)/A_j(y_j)\to0\). The normalized translates \(U_j(x)=u_j(x+y_j)/A_j(y_j)^{1/p}\) have \(L^p\)-mass bounded below on \(B_1\), \(p\)-th power \(L^p\)-mass at most \((1+R)^N\) on \(B_R\), and local residual tending to zero. Section 1 gives a nonzero entire solution \(v\), with \(U_j\to v\) in the strong local topology used in (1). The pointwise homogeneous estimate there gives polynomial growth of \(v\). At \(p=\infty\), normalize the sup to one and translate a point of modulus at least \(1/2\) to zero; the same local lemma immediately gives a nonzero bounded limit, with strong graph convergence.

For finite \(p\) we can also make the limit bounded without losing its actual approximants. Choose \(x_s\) maximizing \(|v(x)|e^{-|x|/s}\), whose maximum value exists and is finite and positive by polynomial growth. The homogeneous functions
\[
 V_s(x)=v(x_s+x)/v(x_s),\qquad |V_s(x)|\le e^{|x|/s},\quad V_s(0)=1,
\]
have a locally convergent subsequence with nonzero bounded homogeneous limit \(V\), by the homogeneous estimates and §1. For each \(s\) choose an original index \(j(s)\) large enough that the error between \(V_s\) and \(\widetilde U_s(x)=U_{j(s)}(x_s+x)/v(x_s)\) has norm at most \(2^{-s}\) on \(B_{2s}\) in the topology of (1); this follows from strong convergence of the original approximants on the fixed shifted ball \(x_s+B_{2s}\) for this \(s\). The indices can be chosen increasing. Thus \(\widetilde U_s\to V\) in that topology on every fixed compact ball, and \(\widetilde U_s\) is supported in \(\Omega-y_{j(s)}-x_s\). For the sup-norm sequence just use its already bounded limit and original translates.

For each fixed \(R\), a smooth cutoff of \(V-\widetilde U_s\) equal to it on a neighborhood of \(\overline B_R\) is an admissible \(w\) for (1): the approximant vanishes near the translated complement, as it is compactly supported in the translated open set. Its norm tends to zero. The multiplication is bounded for the graph norm also, by the product rule and the lower derivatives. Therefore \(D_{\Omega^c-y_{j(s)}-x_s,R}(V)\to0\) for every \(R\). A further subsequence supplies the announced translation-limit profile and preserves these zero values.

## 3. Sufficiency of the obstruction

Conversely let \(v\ne0\) be a bounded solution annihilated by a profile along \(F_j=\Omega^c-y_j\). Take a cutoff \(\chi_R\) equal to one on \(B_R\) and supported strictly inside \(B_{2R}\), with the usual derivative bounds. There are arbitrarily large integer \(R\) with
\[
 \|v\|_{L^p(B_{4R})}\le C\|v\|_{L^p(B_R)}.
\]
For finite \(p\) choose \(C>4^{d/p}\); otherwise iteration along \(R,4R,16R,\ldots\) contradicts boundedness of \(v\) and the volume upper bound. For \(p=\infty\) ball sups tend to the same finite positive limit. At these radii §1 and the product rule give \(\|L(\chi_Rv)\|_p\le C'R^{-1}\|\chi_Rv\|_p\).

For each such fixed \(R\), \(D_{F_j,2R}(v)\to0\). Choose an admissible corrector \(w_j\) with norm tending to zero. Then \(u_j=\chi_R(v-w_j)\) is smooth supported compactly in the translated domain: it vanishes in a neighborhood of the part of \(F_j\) in \(\overline B_{2R}\), and its support is strictly within that ball. The product rule in (2) gives
\[
 \|u_j-\chi_Rv\|_p+\|L(u_j-\chi_Rv)\|_p\longrightarrow0.
\]
Translate back into \(\Omega\), preserving norms, and choose one test for each large good \(R\) with \(\|Lu_j\|_p/\|u_j\|_p=O(R^{-1})\). This is failure of (3).

**Relation to the high-\(p\) test.** When \(p>d\) is finite, small \(W^{m,p}\) defects and Morrey give precisely the required vanishing jets on the ordinary Chabauty limit along the same sequence. For \(p=\infty\) the graph norm already controls the same jets. Conversely, for a Chabauty limit \(F\) and bounded nonzero \(v\) with full jets through order \(m-1\) vanishing on \(F\), the logarithmic cutoff of the main note gives admissible local correctors \(\chi(1-\eta_\epsilon)v\) along sufficiently late members of the sequence. Compact subsets of the moving holes are eventually inside the cutoff plateau by Chabauty convergence. The commutator errors go to zero as proved there. For finite \(p\), the remaining highest derivatives tend to zero by dominated convergence: \(F\) is null since \(v\) is nonzero analytic. To see analyticity here directly, the bounded solution is tempered, its Fourier distribution is supported on the compact real characteristic set of the elliptic symbol, and inverse Fourier transform of a compactly supported distribution is real analytic. For \(p=\infty\), the lower derivatives through order \(m-1\) vanish uniformly as the neighborhood shrinks, while (2) only needs those derivatives and the already small commutator. Thus the simpler Chabauty condition remains exact in its proved high-\(p\) regime, while the capacity profile retains the information it loses at low \(p\).
