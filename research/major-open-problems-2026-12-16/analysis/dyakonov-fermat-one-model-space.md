# One Blaschke model space for a countable collection of projective curves

17 December 2026. Research draft, independently proof-checked.

**Theorem.** Given any countable collection of smooth connected complex projective curves \(X_j\subset\mathbb{CP}^{N_j}\), there is a single pure Blaschke product \(\Theta\) such that, for every \(j\), a tuple in \(K^\infty_\Theta\) with no common zero gives a nonconstant projective map into \(X_j\). Its boundary spectrum is arclength-null and can be confined to any prescribed open arc of \(\mathbb T\). In particular the same space contains linearly independent Fermat triples at every integer exponent \(n\ge3\). This is a companion to [Arbitrary Fermat exponents in Hardy model spaces](dyakonov-fermat-real-schottky.md); it is not a second placement.

In the individual construction \(X_j\) has a realization with defining function \(zA_j(z)\), for a Blaschke product \(A_j\) whose zero divisor \(\mathcal Z_j\) (with multiplicities) accumulates only on an arclength-null proper compact subset of \(\mathbb T\). Let \(p_*\) be any point of the prescribed open arc, fix \(\lambda=-p_*\), and choose an ordinary boundary point \(\zeta_j\in\mathbb T\setminus\overline{\mathcal Z_j}\). Use the disk automorphism
\[
 \phi_{j,r}(z)=\zeta_j\,\frac{r+\overline{\lambda}z}{1+r\overline{\lambda}z},
 \qquad
 \phi_{j,r}^{-1}(a)=\lambda\,\frac{\overline{\zeta_j}a-r}{1-r\overline{\zeta_j}a},
 \qquad 0<r<1 .
\]
As \(r\uparrow1\), the inverse tends uniformly to \(-\lambda=p_*\) on the compact \(\overline{\mathcal Z_j}\), since its denominator there stays bounded away from zero. Also
\[
 \sum_{a\in\mathcal Z_j}(1-|\phi_{j,r}^{-1}(a)|^2)
 =\sum_{a\in\mathcal Z_j}
       \frac{(1-r^2)(1-|a|^2)}{|1-r\overline{\zeta_j}a|^2}
 \ \longrightarrow 0
\]
by the uniform denominator bound and the original Blaschke condition. Thus choose \(r_j\) so that the transformed zeros are all within distance \(\varepsilon_j\) of \(p_*\), where \(\varepsilon_j\downarrow0\), \(\varepsilon_j\le2^{-j}\) and the corresponding boundary neighborhoods lie in the prescribed arc. Choose \(r_j\) also so that the transformed divisor has Blaschke cost \(\sum(1-|a'|^2)\le2^{-j}\) and has no zero at \(0\).

For clarity, \(A_j\circ\phi_j\), \(\phi_j=\phi_{j,r_j}\), is still a pure Blaschke product up to a unimodular constant. The transformed zeros satisfy Blaschke summability and \(|b_a(\phi_j(z))|=|b_{\phi_j^{-1}(a)}(z)|\) for the elementary factors, by pseudohyperbolic invariance. Multiply these equalities using the product representations; the corresponding analytic quotient extends at its canceled zeros and has constant modulus one. In particular \(-\log|A_j(\phi_j(0))|=\sum_{a'}-\log|a'|\), which also tends to zero and bounds \(\sum_{a'}(1-|a'|)\). Let \(A'_j\) be its normalization with \(A'_j(0)>0\). The full multiset union of the transformed zeros satisfies Blaschke summability, so \(\Theta=z\prod_j A'_j\) is a nonzero pure Blaschke product and each \(zA'_j\) divides \(\Theta\). The boundary accumulation set is contained in the union of the transported null sets and \(\{p_*\}\): a convergent sequence of zeros in finitely many groups accumulates in the corresponding finite union, and unbounded group indices force the limit \(p_*\). Disk automorphisms preserve arclength-null sets on the circle. This proves the spectrum claims.

Finally membership passes to the reparametrized space without changing the equations. If \(F\in K^\infty_{zA_j}\), then \(A_j\bar F\) is an \(H^\infty\) boundary trace. Precomposing the witness by \(\phi_j\), whose circle map preserves the boundary measure class and nontangential approach, gives the trace \((A_j\circ\phi_j)\overline{F\circ\phi_j}\). Hence \(F\circ\phi_j\in K^\infty_{zA'_j}\subset K^\infty_\Theta\), the final inclusion being inner divisibility. Simultaneous precomposition preserves the projective identity, nonconstancy, absence of common zeros, and linear independence when applicable.