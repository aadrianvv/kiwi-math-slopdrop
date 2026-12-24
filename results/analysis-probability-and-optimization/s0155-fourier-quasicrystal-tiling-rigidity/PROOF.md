# Finite-measure tiles force periodic structure for one-dimensional Fourier quasicrystals

**Theorem.** Let \(\Lambda\subset\mathbb R\) be nonempty with bounded density, and suppose its counting measure \(\delta_\Lambda\) is a Fourier quasicrystal: both supports are locally finite, its distributional Fourier transform is a pure-point measure, and the total variation of that transform grows at most polynomially. The following are equivalent.

1. Some nonzero \(f\in L^1(\mathbb R)\) for which \(\big|\{x:f(x)\ne0\}\big|<\infty\) tiles at a constant level by \(\Lambda\).
2. \(\Lambda\) is a finite **disjoint** union of complete arithmetic progressions.

The level, sign and reality of \(f\) are unrestricted. In (1) the tiling sums converge absolutely almost everywhere, as usual; the smallness assumption is on the essential cozero set, not on a bounded closed support. By [Wei, Corollary 6.8](https://arxiv.org/html/2610.10652v3#S6.Corollary8) (December 2026 preprint), the conclusion applies more generally whenever the distributional Fourier support of \(\delta_\Lambda\) is locally finite, without an a priori growth assumption. For uniformly discrete \(\Lambda\) one can instead import [Alon–Kummer, Theorem 2.1](https://arxiv.org/html/2611.24286v1#S2.Thmtheorem1) (November 2026 preprint). In particular either input covers the indicator/function question at level one with this spectral-support assumption: disjoint translates of a set of finite positive measure are uniformly separated, since the measure of its overlap with its translate is positive in a neighborhood of zero by \(L^1\) translation continuity.

This is an affirmative restricted answer to [Kolountzakis–Lev (2021), §6.2](https://arxiv.org/pdf/2009.09410#page=21), and rules out **all** unit-mass Fourier-quasicrystal translation sets as counterexamples, including the construction used in their Theorem 1.8. In that theorem they build nonperiodic tilings of all levels by prescribing support in any set containing arbitrarily long intervals, which is compatible with the obstruction. Their Theorems 1.5 and 1.6 give different sufficient conditions (compact support, or finite local complexity of the translation set). We do not assume finite local complexity or bounded cozero set; conversely we do not settle arbitrary bounded-density translation sets whose Fourier support is not locally finite. Sources on uniqueness for unbounded spectra and translational tilings were checked; no earlier form of this spectral subclass theorem or the quasi-grid mechanism below was located.

We use the Fourier kernel \(e^{-2\pi i x\xi}\).

## 1. An irrational half-grid is a uniqueness set for functions with finite fibers

Let \(a>0\), \(b/a\notin\mathbb Q\), and suppose \(f\in L^1(\mathbb R)\) satisfies
\[
   \widehat f(ma+nb)=0\qquad(n\ge n_0,\ m\ge M_n,\ m,n\in\mathbb Z),
   \tag{1}
\]
where the row cutoffs \(M_n\) may be arbitrary. Then the set of \(t\in[0,1/a)\) at which \(0<\#\{j\in\mathbb Z:f(t+j/a)\ne0\}<\infty\) is null. In particular (1) and finite cozero measure imply \(f=0\).

Rescale \(a=1\) and put \(\beta=b/a\). For \(n\ge0\) define the periodic \(L^1\) functions
\[
  u_n(t)=\sum_{j\in\mathbb Z}f(t+j)e^{-2\pi i(n+n_0)\beta(t+j)} .
\]
The sum is absolutely convergent almost everywhere by \(L^1\) periodization and its \(m\)-th Fourier coefficient is \(\widehat f(m+(n+n_0)\beta)\). Therefore, in \(z=e^{-2\pi it}\), \(u_n\) is the nontangential boundary value of a function \(U_n\) holomorphic on \(0<|z|<1\) and with at worst a finite pole at zero. Indeed multiplying the boundary function by a sufficiently large nonnegative power of \(z\) removes all negative powers of \(z\); its Poisson integral is then holomorphic and converges nontangentially almost everywhere. This applies simultaneously to all \(n\).

If the stated set of finite nonempty fibers has positive measure, by countability of the finite subsets of \(\mathbb Z\) there is a positive-measure set \(E\) with the same nonempty list of indices \(J\), \(|J|=s\). On \(E\),
\[
 u_n(t)=\sum_{j\in J}c_j(t)\lambda_j(t)^n,\qquad
 \lambda_j(t)=e^{-2\pi i\beta(t+j)},\quad
 c_j(t)=f(t+j)\lambda_j(t)^{n_0}\ne0.
\]
The \(\lambda_j\) are distinct by irrationality. Set \(H(z)=\det(U_{i+j}(z))_{0\le i,j<s}\) and \(H_+(z)=\det(U_{i+j+1}(z))_{0\le i,j<s}\). Factoring the two boundary matrices into a Vandermonde, a diagonal matrix, and the transposed Vandermonde yields, almost everywhere on \(E\),
\[
 H\ne0,\qquad H_+/H=\prod_{j\in J}\lambda_j(t)
   =C e^{-2\pi i s\beta t},\qquad C=e^{-2\pi i\beta\sum_{j\in J}j}.
 \tag{2}
\]
In particular neither determinant is identically zero. Choose an open arc from \(0<t<1\) meeting \(E\) in positive measure and an annular sector locally adjoining it. There take the branch of \(z^{s\beta}\) with argument \(-2\pi t\) on the arc. The holomorphic function \(H_+-Cz^{s\beta}H\) has angular boundary limit zero on that positive-measure set. The [Luzin–Privalov angular uniqueness theorem](https://www.numdam.org/articles/10.24033/asens.763/) in this piecewise smooth Jordan sector makes it identically zero. Thus the meromorphic quotient \(R=H_+/H\) solves \(zR'=s\beta R\) there and, by the meromorphic identity theorem, throughout \(0<|z|<1\). At zero both determinants are meromorphic, so comparing the first nonzero Laurent term of \(R\) forces its integer order to be \(s\beta\), impossible. This proves the fiber claim. If the cozero measure is finite, Fubini gives finite fiber cardinality almost everywhere and hence \(f=0\).

## 2. A logarithmic-coefficient dichotomy for multivariate polynomials

For \(P\in\mathbb C[X_1,\ldots,X_d]\) with \(P(0)=1\), put \(c_P(k)=[X^k]\log P\) in its formal Taylor expansion. Either \(P\) is a product of univariate polynomials in monomials \(X^v\) with \(0\ne v\in\mathbb Z_{\ge0}^d\), or there are linearly independent \(v_*,u_*\in\mathbb Z^d\), with \(v_*\in\mathbb Z_{\ge0}^d\setminus\{0\}\), such that
\[
          c_P(mv_*+nu_*)\ne0\qquad(n\ge n_0,\ m\ge M_n). \tag{3}
\]
Here every index on the right is automatically a nonnegative multi-index. We prove this using the classical [Skolem–Mahler–Lech theorem](https://doi.org/10.1007/BF02590997) only in its usual nondegenerate form: if the distinct nonzero bases in a nonzero polynomial-exponential sequence have no root-of-unity ratios, that sequence has only finitely many zeros. This follows from the theorem's description of the zeros as finitely many arithmetic progressions and exceptions, since restriction to an arithmetic progression preserves distinct bases and polynomial-exponential independence.

Start with \(Q=P\). For nonconstant \(Q\), choose an extreme ray of the pointed rational cone generated by its nonzero exponents, with primitive lattice generator \(v\). There is an integer linear functional \(h\) zero on \(v\) and strictly positive on the other exponents off this ray. Complete \(v\) to an integer lattice basis and use coordinates \((m,u)\) in this basis, or Laurent variables \((z,Y)\), so the original monomial with that index is \(z^mY^u\). We use the same \(h\) for the induced functional on the transverse quotient lattice \(\mathbb Z^{d-1}\). Write
\[
       Q=A(z)+\sum_{u\in F} A_u(z)Y^u,\qquad
       A(0)=1,\quad A\ne1,\quad h(u)>0\ (u\in F).
       \tag{4}
\]
The \(A_u\) are finite Laurent polynomials, \(A\) an ordinary polynomial. If \(A\) divides every \(A_u\) in the Laurent polynomial ring, remove the factor \(A(X^v)\) from \(Q\) and repeat. The resulting \(Q\) is an ordinary polynomial with constant coefficient 1: Laurent divisibility implies ordinary divisibility because \(A(X^v)\) has constant term 1 and is relatively prime to every coordinate monomial. The degree strictly falls. If the process reaches a constant, we have the first case of the dichotomy.

Otherwise fix the nondivisible instance of (4). Some rational function \(R_u=A_u/A\) has a pole at a nonzero root \(z_j\) of \(A\), since a rational function with no such poles is Laurent polynomial (the only other possible finite pole is at zero). Index the distinct nonzero roots of \(A\) by \(j\), and let \(d_j(u)\) denote the pole order of \(R_u\) there, allowing zero and negative values for a nonzero regular value and a zero respectively. Ignore identically zero coefficients in \(F\). Set
\[
     \sigma=\max_{j,u}\frac{d_j(u)}{h(u)}>0.
\]
Among the transverse \(u\) achieving \(\sigma\) for at least one \(j\), choose an extreme ray of their cone and its primitive generator \(u_0\). This cone is pointed, since \(h>0\) on all these \(u\). In the grade \(h\) expansion put
\[
     T_N(z)=[Y^{Nu_0}]\log(1+\textstyle\sum_{u\in F}R_u(z)Y^u)
             \quad(N\ge1).
\]
It is a rational function, because a given grade entails only finitely many terms. Its Laurent expansion at zero gives the corresponding transverse row of the original Taylor \(\log Q\): the \(Y^0\) term is \(\log A\); each nonzero grade permits finitely many products of transverse monomials, and their coefficients are expanded at zero using \(A(0)=1\), with a finite lower bound on the \(z\) exponents at that grade. This makes the changes of monomial coordinates and logarithm compatible.

At \(z_j\) use parameter \(w_j=1-z/z_j\). The pole order of \(T_N\) is at most \(D_N=\sigma N h(u_0)\). For integers \(N\) with \(D_N\) integral, its coefficient at \(w_j^{-D_N}\) is
\[
       [t^N]\log B_j(t),\qquad
       B_j(t)=1+\sum_{\substack{r\ge1,\ ru_0\in F\\d_j(ru_0)=\sigma r h(u_0)}}
                                  C_{j,r}t^r,
       \tag{5}
\]
where \(C_{j,r}\ne0\) is the leading polar coefficient of \(R_{ru_0}\) in \(w_j\). Indeed reaching that pole requires every factor to attain the maximal slope; extremality forces every such transverse index in the sum \(Nu_0\) to lie on the selected ray. The logarithm's coefficients then multiply exactly as in (5). At least one \(B_j\) is nonconstant by choice of the ray. When \(B_j(t)=\prod_k(1-\theta_{jk}t)\), its coefficient in (5) is \(-N^{-1}\sum_k\theta_{jk}^N\), with every nonzero reciprocal root repeated by its multiplicity.

Take \(L\ge1\) divisible by the orders of all root-of-unity ratios between roots \(z_j\) of \(A\), so that \(z_i^{-L}=z_j^{-L}\) exactly for each such ratio class. Fix one class \(\mathcal C\) containing a nonconstant \(B_j\). Take \(K\ge1\) divisible by the denominator of \(\sigma h(u_0)\) and by the orders of all root-of-unity ratios in the multiset of reciprocal roots \(\theta_{jk}\) for \(j\in\mathcal C\). The sum
\[
        \sum_{j\in\mathcal C}\sum_k\theta_{jk}^{Kn}
\]
is nonzero for all sufficiently large \(n\) by Skolem–Mahler–Lech: equal powered bases combine with positive integer multiplicities, and different powered bases have no root-of-unity ratios. Thus for every sufficiently large \(n\), the sum over this class of the highest Laurent coefficients of \(T_{Kn}\) is nonzero.

Fix such an \(n\). Partial fractions express \([z^m]T_{Kn}\) for sufficiently large \(m\) as a sum of \(z_j^{-m}\) times polynomials in \(m\). A term \(a(1-z/z_j)^{-D}\) contributes \(a z_j^{-m}\binom{m+D-1}{D-1}\); the polynomial and the pole at zero affect only finitely many indices. On the subsequence \(m=L\ell\), group the equal \(z_j^{-L}\) bases. The polynomial for \(\mathcal C\) has degree \(D_{Kn}-1\) with nonzero top coefficient by the preceding sum (other polar orders are smaller). The sequence is nonzero and nondegenerate, so a second application of Skolem–Mahler–Lech gives \([z^{L\ell}]T_{Kn}\ne0\) for all sufficiently large \(\ell\), with threshold allowed to depend on \(n\).

The removed factors each contribute to \(\log P-\log Q\) only on one monomial ray. For fixed \(n>0\), each such ray meets the row of transverse index \(Kn u_0\) at at most one point: a ray with zero transverse projection never meets it, and otherwise the projection fixes its integer parameter. They therefore do not change the eventual conclusion. Undoing the integer basis change gives (3) with \(v_*=Lv\) and \(u_*\) equal to \(K\) times the chosen integer lift of \(u_0\) in the chosen complement. Independence follows from nonzero transverse projection. This proves the dichotomy.

## 3. Application to the full unit-mass Fourier-quasicrystal class on the line

By [Olevskii–Ulanovskii, Theorem 1](https://arxiv.org/pdf/2009.12810#page=1) and [Alon–Cohen–Vinzant, Theorem 1.1 and Corollary 1.4](https://arxiv.org/html/2303.03201v3#S1), a unit-mass Fourier quasicrystal on the line is precisely the simple real zero divisor of \(P(e^{2\pi i\omega_1 x},\ldots,e^{2\pi i\omega_d x})\) with \(P\) Lee–Yang and the \(\omega_i>0\) rationally independent. The harmless nonvanishing exponential prefactor in the representation does not affect its zeros; normalize \(P(0)=1\).

For such a \(P\), [Kurasov–Sarnak's trace formula, (27)–(29)](https://arxiv.org/pdf/2004.05678#page=6) shows that for every \(0\ne k\in\mathbb Z_{\ge0}^d\) with \(c_P(k)\ne0\), both \(\pm\langle\omega,k\rangle\) belong to the Fourier support of the zero counting measure. Indeed (up to the common Fourier normalization/sign) the atom is a nonzero factor \(-\langle\omega,k\rangle\) times \(c_P(k)\); there is no collision within positive frequencies by rational independence, and the support is symmetric because the counting measure is real. If the polynomial is not a product of the monomial univariates in §2, (3) therefore gives the rows of (1), with \(a=\langle\omega,v_*\rangle>0,\ b=\langle\omega,u_*\rangle\) and \(b/a\) irrational by independence of the integer vectors. All row frequencies can be taken positive by increasing each \(M_n\).

If \(f+\Lambda\) is any constant-level tiling, [Kolountzakis–Lev, Theorem 2.1](https://arxiv.org/pdf/2009.09410#page=6) gives \(\widehat f=0\) at every nonzero point of that Fourier support, for general \(L^1\) \(f\) and bounded-density \(\Lambda\). Thus §1 rules out finite-measure cozero set for every such nonzero \(f\). In particular, the theorem covers the nonlinear lasso polynomial of Kurasov–Sarnak §3 and not merely that example.

In the other case \(P=\prod_j A_j(X^{v_j})\). Each zero of \(A_j\) is nonzero and must be on the unit circle: otherwise its pullback by \(e^{2\pi i\langle\omega,v_j\rangle x}\) would be a nonreal zero of the entire exponential polynomial. Each zero on the unit circle pulls back to a complete arithmetic progression. All such progressions are disjoint because the original divisor has mass one at every zero. Conversely any such disjoint union admits a compactly supported tiling function: take \(f=1_{[0,a_1)}*\cdots*1_{[0,a_N)}\), where \(a_j\) are the progression steps. Its sum over the \(j\)-th progression is the product of the other steps, by periodizing the \(j\)-th interval before taking the remaining convolutions. The sums over the finitely many progressions then give a positive constant. This proves the equivalence.

For the locally finite extension in the opening paragraph, it suffices that the distributional Fourier support be locally finite, even without assuming it a measure. Cut off smoothly around an isolated point of that support; the localized distribution is a finite combination of derivatives of a Dirac mass. Its inverse transform is bounded because it is a Schwartz convolution of the translation-bounded \(\delta_\Lambda\). A polynomial times a pure exponential can be bounded only if the polynomial is constant, so this localization is a single Dirac mass. Now apply the cited crystalline-to-Fourier-quasicrystal result. No part of §§1–3 for Fourier quasicrystals relies on the 2026 preprints.
