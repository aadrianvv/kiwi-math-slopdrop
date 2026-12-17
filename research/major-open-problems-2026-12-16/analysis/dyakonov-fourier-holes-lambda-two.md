# Extreme points survive deletion of a \(\Lambda(2)\) set of Hardy coefficients

17 December 2026. Research draft for independent review. In [Dyakonov, *Questions About Extreme Points* (2023), Question 5](https://link.springer.com/article/10.1007/s00020-023-02733-8), the first question asks for which removed positive-frequency sets \(F\subset\mathbb Z_+\) the classical logarithmic criterion still describes the extreme points of ball(\(H^\infty(\mathbb Z_+\setminus F)\)). Finite holes were known. We prove it for every \(\Lambda(2)\) set of holes, including any Hadamard-lacunary set and every \(\Lambda(p)\) set with \(p>2\). We also obtain the corresponding strong extreme-point stability. This does not assert that the condition is necessary for stability or answer the second question about adding negative frequencies.

Write Haar probability as \(m\), and use
\[
 X_F=\{f\in H^\infty:\widehat f(n)=0\ (n\in F)\}.
\]
We use the \(L^1\)-form of the \(\Lambda(2)\) property: for some \(c_F>0\), every finitely supported polynomial \(p=\sum_{n\in F}b_n z^n\) satisfies \(\|p\|_1\ge c_F\|p\|_2\). This is equivalent to the convention using \(L^q\) for some \(q<2\) by interpolation and monotonicity. The empty set is allowed.

**Theorem.** For each \(f\in X_F\) of norm one:
1. \(f\) is extreme in the unit ball if and only if \(\int_{\mathbb T}\log(1-|f|)\,dm=-\infty\).
2. \(f\) is strongly extreme in the unit ball if and only if it is inner.

More generally, for every nonzero outer \(A\in H^\infty\),
\[
 \sup\{\|h\|_\infty:\ h\in X_F,\ |h|\le |A|\text{ a.e.}\}
    =\|A\|_\infty.                                             \tag{1}
\]
The mechanism is stable interpolation of the deleted coefficients after arbitrary bounded outer multiplication. The sharp approximate-midpoint radius is addressed separately.

## 1. Bounded interpolation on the deleted coefficients

Let \(T:H^\infty\to\ell^2(F)\), \(Tf=(\widehat f(n))_{n\in F}\). Parseval gives norm at most 1. For a \(\Lambda(2)\) set this map is onto, with a uniform bounded solution norm. In fact the converse holds for this interpolation assertion (not necessarily for the extreme-point theorem).

Use the bilinear \(L^\infty,L^1\) pairing \(\int gh\,dm\) and the predual \(L^1/H^1_0\) of \(H^\infty\), with \(H^1_0=zH^1\). A finite polynomial \(u=\sum_{n\in F}b_nz^{-n}\) satisfies the same \(L^1\)-to-\(L^2\) lower bound by conjugating coefficients and function. For \(x=|u|\), \(m\{x>\|u\|_1/2\}\ge\|u\|_1^2/(4\|u\|_2^2)\), by Cauchy–Schwarz on the upper set, so
\[
   \|u\|_{1,\infty}\ge c'_F\|b\|_2,\qquad
   \|v\|_{1,\infty}=\sup_{t>0}t\,m\{|v|>t\}.
\]
The projection onto the nonpositive frequencies on the circle is weak type \((1,1)\), by the classical conjugate-function theorem (the constant projection causes no change in this bound). For each \(v\in H^1_0\) it sends \(u+v\) to \(u\); therefore
\[
     \inf_{v\in H^1_0}\|u+v\|_1\ge c''_F\|b\|_2.               \tag{2}
\]
This uses the projection only on functions with a specified analytic part, not an \(L^1\) bounded projection. Conversely Parseval bounds this quotient norm above by \(\|b\|_2\).

Given \(y=(y_n)\in\ell^2(F)\), the linear functional on these polynomial cosets with values \(\sum b_n y_n\) has norm at most \(C_F\|y\|_2\) by (2). Extend it to the full predual by Hahn–Banach. Its representing \(g\in H^\infty\) satisfies \(Tg=y,\ \|g\|_\infty\le C_F\|y\|_2\). The identification of the dual follows from the vanishing pairings with \(zH^1\), which exactly impose all negative Fourier coefficients zero. Conversely if \(T\) is onto, the open mapping theorem gives the same bounded solution-norm property. Testing such \(g\) against \(u\) and taking the \(\ell^2\) unit-ball supremum yields \(\|u\|_2\le C_F\|u\|_1\). In particular no linear splitting of \(T\) has been used or assumed.

Every \(\Lambda(p)\) set with \(p>2\) satisfies the indicated \(\Lambda(2)\) lower estimate by interpolation between \(L^1\) and \(L^p\). Examples include finite unions of Hadamard-lacunary sets: split each such sequence into finitely many subsequences of ratio strictly greater than two, on which a sum of two frequencies identifies the unordered pair (compare largest entries first). Thus the \(L^4\) norm is at most \(2^{1/4}\) times the \(L^2\) norm on each piece, and the triangle and Cauchy–Schwarz inequalities combine finitely many pieces. The same conclusion holds when each sum has a uniformly bounded number of ordered pairs of representations, by expanding the \(L^4\) moment and applying Cauchy–Schwarz on each sum.

## 2. Interpolation is stable under outer multiplication

For nonzero outer \(A\in H^\infty\), the cyclicity of outer functions in \(H^2\) gives a polynomial \(P\) with \(\|AP-1\|_2<1/(2C_F)\). Write \(Sg=T(APg)\). Then
\[
  \|(S-T)g\|_{\ell^2(F)}
   \le \|(AP-1)g\|_2\le\|AP-1\|_2\|g\|_\infty .
\]
This implies \(\|S-T\|C_F<1/2\). Given \(y_0=y\), choose \(g_j\) satisfying \(Tg_j=y_j,\ \|g_j\|_\infty\le C_F\|y_j\|_2\), and set \(y_{j+1}=y_j-Sg_j\). Residual norms decrease at least geometrically by \(1/2\), so \(\sum g_j\) converges in \(H^\infty\), its \(S\)-image is \(y\), and its norm is bounded by \(2C_F\|y\|_2\). Thus the map \(r\mapsto T(Ar)\) is onto with solution norm at most \(2C_F\|P\|_\infty\|y\|_2\), by taking \(r=P\sum g_j\). This conclusion is for any single bounded outer \(A\); no uniform inverse bound over varying \(A\) is necessary.

A \(\Lambda(2)\) set cannot contain arithmetic progressions of arbitrarily large finite length: the corresponding sums of unit-coefficient monomials have \(L^1=O(\log L)\) and \(L^2=\sqrt L\) for an \(L\)-term progression, by the Dirichlet-kernel estimate, invariant under frequency shift and integer dilation. In particular \(F\) has arbitrarily long empty intervals starting arbitrarily far out. Otherwise color every sufficiently large integer \(N\) by one of finitely many \(a\in\{0,\ldots,W\}\) with \(N+a\in F\); the finite van der Waerden theorem in a sufficiently long interval contradicts the bounded arithmetic-progression length in \(F\).

Choose \(N\) with \(F\cap[N,N+W]=\varnothing\). Then \(\|T(Az^N)\|_2^2\le\sum_{n>W}|\widehat A(n)|^2\), which can be made arbitrarily small by taking \(W\) large. By the previous paragraph, solve \(T(Ar)=T(Az^N)\) with \(\|r\|_\infty\le\varepsilon\), where \(\varepsilon>0\) can be arbitrarily small. Consequently
\[
    h=\frac{A(z^N-r)}{1+\varepsilon}\ \in X_F,\qquad
    \frac{1-\varepsilon}{1+\varepsilon}|A|\le |h|\le |A|
       \quad\hbox{a.e.}
\]
This proves (1), with even pointwise lower domination. For the empty \(F\) take \(h=A\) directly.

## 3. Consequences for the geometry of the unit ball

If \(\int\log(1-|f|)>-\infty\), let \(A\) be outer with \(|A|=1-|f|\). The domination (1) supplies a nonzero \(h\in X_F\) with \(|f\pm h|\le |f|+|h|\le1\). Conversely when the integral is \(-\infty\), the classical extreme-point criterion in \(H^\infty\) implies extremality in the subspace. Alternatively, a midpoint perturbation would satisfy \(|h|^2\le1-|f|^2\) by averaging the two squares, so a nonzero bounded analytic \(h\) would have a divergent negative log integral, which is impossible.

If \(f\) is non-inner, let \(m_f=\operatorname*{ess\,inf}|f|<1\). For each \(\delta>0\) use an outer \(A\) of modulus \(1+\delta/2-|f|\), bounded below by \(\delta/2\), and choose \(h\in X_F\) as in (1) with norm at least \((1-m_f)/2\). Then \(\|f\pm h\|_\infty\le1+\delta/2\), ruling out strong extremality. Conversely, for inner \(f\), under \(\|f\pm h\|_\infty<1+\delta\) the parallelogram identity gives \(\|h\|_\infty^2\le (1+\delta)^2-1\), proving strong extremality in any subspace containing \(f\).

**Prior.** Dyakonov's [finite-hole theorem](https://arxiv.org/abs/2110.06713) and [Theorem 1.1 of *Inner Functions as Strongly Extreme Points* (2023)](https://arxiv.org/pdf/2301.11162#page=3) give the corresponding finite-codimensional statements. Classical lacunary interpolation includes prescribing a lacunary sequence as the full nonnegative part of an \(L^\infty\) function (e.g., [Rudin's result discussed in Alegría, Theorem 5.3](https://ems.press/content/serial-article-files/34716?nt=1#page=15)); here the interpolant is bounded **analytic**, with other positive coefficients left free. Extreme points of spaces with only lacunary **retained** spectrum (in particular the \(L^1\) results) are not about our deleted set. Searches for a solution of Dyakonov's precise positive-hole question and the outer-multiplication stability above found no prior answer for these infinite \(\Lambda(2)\) sets. No optimal criterion on arbitrary \(F\) is asserted.
