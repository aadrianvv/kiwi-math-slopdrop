# Hearing all side lengths and face impedances of a rectangular box

Independently checked research draft, 17 December 2026. **Exact scope:** within the class of rectangular boxes, with a constant real Robin coefficient or Dirichlet condition on each face, the Laplace spectrum determines the box and all face labels up to an isometry. The coefficients, their signs, the assignment to faces, and the Dirichlet faces need not be known. No assumption of distinct lengths, distinct coefficients, or arithmetic independence of coefficient squares. This does not resolve the general Robin drum inverse problem, nor distinguish boxes from all non-boxes.

**Theorem.** For \(d\geq 1\) and \(L_i>0\), let \(B=\prod_{i=1}^d(0,L_i)\). Independently on the two faces perpendicular to axis \(i\), impose Dirichlet or \(\partial_\nu u+a u=0\) with any \(a\in\mathbb R\). A zero coefficient is Neumann. The spectrum of the self-adjoint \(-\Delta\), including multiplicities and any nonpositive eigenvalues, determines \(d\) and the multiset of pairs
\[
  \big\{(L_i,\{a_i,b_i\}):1\le i\le d\big\},
\]
where the formal label \(D\) designates Dirichlet, and \(\{a_i,b_i\}\) is an unordered multiset. The multiset gives the assertion up to permuting axes and reflecting each axis.

## 1. Exact analytic germs of the heat coefficients

Write \(H_{L,a,b}\) for the interval operator with the two indicated endpoints, and \(Z_{L,a,b}(t)=\operatorname{Tr}e^{-tH_{L,a,b}}\). Negative finite Robin coefficients cause no difficulty: the form \(\int |f'|^2+a|f(0)|^2+b|f(L)|^2\), with Dirichlet traces set to zero and those endpoint terms omitted, is closed and bounded below by the interval trace inequality. In fact for some \(C\) it bounds \(\frac12\int |f'|^2-C\int|f|^2\), so min–max with the Neumann interval gives \(\lambda_j\ge c j^2-C'\) with \(j\ge0\). Eigenfunction tensors on the box satisfy its boundary conditions and form a complete orthonormal basis; their eigenvalues are sums. Thus \(Z_B(t)=\prod_i Z_{L_i,a_i,b_i}(t)\).

Put \(s=\sqrt t\), \(\ell=L/(2\sqrt\pi)\), and let
\[
 U_z(s)=e^{z^2s^2}\operatorname{erfc}(zs)\quad(z\in\mathbb R),\qquad U_D=0.
\]
Then \(U_0=1\), and the interval trace has expansion with exponentially small error
\[
 sZ_{L,a,b}(s^2)=F_{\ell,a,b}(s)+O(e^{-c/s^2}),\qquad
 F_{\ell,a,b}(s)=\ell+\frac{s}{2}(U_a(s)+U_b(s)-1).
 \tag{1}
\]
Here \(c>0\) can depend on the interval and endpoint labels. The right side \(F\) is entire in the complex variable \(s\).

For completeness, let \(g_t(x)=(4\pi t)^{-1/2}e^{-x^2/(4t)}\). On the half-line with \(-u'(0)+a u(0)=0\), the kernel is
\[
 g_t(x-y)+g_t(x+y)-2a\int_0^\infty e^{-a v}g_t(x+y+v)\,dv.       \tag{2}
\]
Indeed each term solves the heat equation, the initial kernel away from the boundary is the free delta kernel, differentiation and integration by parts in \(v\) give the specified boundary relation, and Gaussian decay and uniqueness of the semibounded semigroup identify the solution. For any fixed real \(a\), (2) and its first spatial derivative have Gaussian bounds, of the form \(C t^{-M}e^{-(x-y)^2/(Ct)}\) for \(0<t\le1\), also for its reflected and correction terms with \(x+y\) instead of \(x-y\). For the integral terms these follow by completing a square to absorb \(e^{|a|v}\). At a Dirichlet endpoint the kernel is \(g_t(x-y)-g_t(x+y)\). For a half-line subtract the free diagonal \(g_t(0)\) and integrate in \(x\ge0\). The Dirichlet endpoint gives \(-1/4\). For finite \(a\), the reflected term gives \(1/4\), and the correction term gives
\[
 -a\int_0^\infty g_t(y)\int_0^y e^{-av}\,dv\,dy
 =-\tfrac12+\int_0^\infty e^{-ay}g_t(y)\,dy
 =-\tfrac12+\tfrac12 U_a(s).
\]
This holds at \(a=0\) by continuity (both sides for the correction are zero). Thus each endpoint contributes \(U_a(s)/2-1/4\), including \(D\).

To localize these formulas, cover \([0,L]\) by two endpoint collars and an interior set; choose a smooth partition \(\psi_j(y)\) subordinate to the cover, with the respective endpoint member equal to 1 near that endpoint. Choose cutoffs \(\chi_j(x)\) equal to 1 on a fixed relative neighborhood of the support of \(\psi_j\), vanishing near any endpoint not included in the chart. They are constant near any endpoint in the chart. Use the approximate interval kernel \(\widetilde K(t,x,y)=\sum_j\chi_j(x)K_j(t,x,y)\psi_j(y)\), where the \(K_j\) are the two local half-line kernels and the free kernel (using reflected coordinate at \(L\)). It has the correct boundary conditions and tends strongly to the identity as \(t\downarrow0\). The residual \(E(t)=(\partial_t+H)\widetilde K(t)\) contains only first and second derivatives of \(\chi_j(x)\) multiplied by the kernels or their first derivatives and by \(\psi_j(y)\). Its support lies where \(|x-y|\) has a fixed positive lower bound, so \(\|E(t)\|_{\rm HS}=O(e^{-c/t})\) by the Gaussian estimates, after decreasing \(c\). Duhamel gives
\[
 e^{-tH}-\widetilde K(t)=-\int_0^t e^{-(t-u)H} E(u)\,du.
\]
The right side is \(O(e^{-c'/t})\) in trace norm, since the product of two Hilbert–Schmidt operators is trace class and \(\|e^{-vH}\|_{\rm HS}\le C v^{-1/4}\) for \(0<v\le1\) by the eigenvalue lower bound. Each cutoff kernel factors at time $t/2$ into two Hilbert–Schmidt maps by the local semigroup property; Fubini gives its trace as its integrated diagonal. because \(\chi_j\psi_j=\psi_j\), the free diagonals sum to \(L/\sqrt{4\pi t}\). The endpoint corrections coincide with the complete half-line integrals above up to \(O(e^{-c'/t})\) since the two endpoint partition members are 1 near their respective endpoints and all other contributions are exponentially small away from those points. This proves (1).

In particular \(Z_B(t)\sim t^{-d/2}\prod_i \ell_i\), determining the dimension. Equality of spectra for two boxes now implies equality of the product of the entire germs \(\prod_i F_{\ell_i,a_i,b_i}\), since their difference is flat at \(s=0^+\).

## 2. Differential-algebra independence

Take the finite list of all distinct positive absolute values \(a>0\) occurring as nonzero finite labels in either box. The subgroup of \((\mathbb R,+)\) generated by their squares is a finitely generated free abelian group. Let \(q_1,\ldots,q_r\) be a basis, and let \(\gamma_a\in\mathbb Z^r\) be the vector for \(a^2\). Write \(X_j(s)=e^{q_j s^2}\), \(X^{\gamma_a}(s)=e^{a^2s^2}\). These \(X_j\) are algebraically independent over \(\mathbb C(s)\): in a putative finite sum of rational multiples of their monomials, the distinct real quadratic exponents separate by letting real \(s\to+\infty\) and taking the greatest exponent, since a nonzero rational coefficient cannot decay exponentially.

We prove the \(U_a\) (positive \(a\) only) algebraically independent over \(K=\mathbb C(s)(X_1,\ldots,X_r)\). Equivalently, prove this for \(I_a(s)=\int_0^s e^{-a^2w^2}\,dw\), since \(U_a=X^{\gamma_a}(1-2a I_a/\sqrt\pi)\). First no nonzero constant combination of the \(I_a'=X^{-\gamma_a}\) is a derivative in \(K\). To see this embed the rational field into the iterated formal Laurent series field \(\mathbb C(s)((X_1))\cdots((X_r))\). Differentiation extends there coefficientwise via \(D(r_\nu X^\nu)=(r_\nu'+2s(q\cdot\nu)r_\nu)X^\nu\); it is compatible with the derivation of the rational subfield. Looking at coefficient \(-\gamma_a\) in \(D R=\sum_a c_a X^{-\gamma_a}\) would give a rational function \(r\in\mathbb C(s)\) with \(r'-2a^2sr=c_a\). Any finite pole of \(r\) is impossible by its highest pole in \(r'\); if \(r\) is a nonzero polynomial its multiplied term has degree \(\deg r+1>0\) and dominates \(r'\). Thus \(c_a=0\) for every \(a\).

Now if there is a polynomial relation \(P(I)=0\) over \(K\), select one with smallest leading monomial in a graded lexicographic monomial order, normalized to leading coefficient 1. Its total degree \(m>0\). The polynomial derivation acting on coefficients as \(D\) and sending the independent indeterminate \(Y_a\) to \(X^{-\gamma_a}\) gives a second relation \(DP(I)=0\) with strictly smaller leading monomial unless \(DP=0\) identically as a polynomial. Therefore \(DP=0\). The degree-\(m\) coefficients of \(P\) are constants (the constants of \(K\), embedded in meromorphic functions, are \(\mathbb C\)). Some degree-\((m-1)\) coefficient in \(DP=0\) therefore says that a rational-field coefficient has derivative a nonzero constant combination of the \(X^{-\gamma_a}\): choose a nonzero coefficient in a partial derivative of the positive-degree top homogeneous part, and use that distinct \(X^{-\gamma_a}\) are linearly independent. This contradicts the preceding paragraph. No independence of the real \(a^2\) themselves is being assumed.

## 3. Factorization and all endpoint types

We can now interpret the product equality as an identity in the UFD
\[
 {\cal A}=\mathbb C[s,X_1^{\pm1},\ldots,X_r^{\pm1},Y_a:a>0],
 \qquad Y_a=U_a.
\]
Use \(U_{-a}=2X^{\gamma_a}-Y_a\). For an interval let \(n_0\) be its count of Neumann endpoints, \(n_{\pm a}\) the counts bearing the corresponding nonzero labels, \(m_a=n_a-n_{-a}\), and \(\ell>0\) as above. Its factor is
\[
 F=\ell+\frac{s}{2}\left(n_0-1+\sum_{a>0}m_aY_a+
                  2\sum_{a>0} n_{-a}X^{\gamma_a}\right).      \tag{3}
\]
Any leftover endpoint count (out of 2) is its number of Dirichlet labels.

* If some \(m_a\ne0\), (3) is irreducible: it is linear in the \(Y_a\) over the fraction field of \(\mathbb C[s,X^{\pm1}]\) and its content is a unit, because every nonzero \(Y_a\)-coefficient is a nonzero multiple of \(s\) while the constant part reduces to \(\ell\ne0\) modulo \(s\). Its associate class determines the whole interval. Indeed any unit is \(C X^\eta\) for \(C\in\mathbb C^\times\), \(\eta\in\mathbb Z^r\). Comparison of a nonzero \(Y_a\)-coefficient of two associates forces \(\eta=0\). Evaluating at \(s=0\) implies \(C>0\). Comparison in (3) then gives \(n_{\pm a}=C n'_{\pm a}\) and \(n_0-1=C(n'_0-1)\). The total number of nonzero labels is 1 or 2 on each side. If these totals differ, exchange the two factors if necessary, so the first has 2 nonzero labels and the second 1. Then \(C=2\), \(n_0=0\), and \(n'_0\in\{0,1\}\); the equality for \(n_0-1\) is impossible. Thus \(C=1\) and all labels and \(\ell\) agree.

* If no \(m_a\ne0\) but some nonzero labels occur, there is just the pair \(\{a,-a\}\) with \(a>0\), giving
\[
   \ell-\tfrac12s+sX^{\gamma_a}.       \tag{4}
\]
This too is irreducible. Over \(\mathbb C(s)\), a unimodular monomial coordinate change takes \(\gamma_a\) to \(g e_1\) for \(g\ge1\). After dividing by \(s\), the result is \(X_1^g-(1/2-\ell/s)\). This is Eisenstein at \(s=2\ell\) over the local discrete valuation ring of \(\mathbb C(X_2,\ldots,X_r)(s)\); the constant term has exactly a simple zero there, and the other nonleading coefficients vanish. Irreducibility stays true in the Laurent ring since the polynomial is not divisible by \(X_1\), and descends to \({\cal A}\) by primitivity of (4) (coefficients \(s\) and \(\ell-s/2\)). Two such factors are associates only for the same \(a\) and \(\ell\): the supports \(\{0,\gamma_a\}\) are ordered by the real weights \(q\cdot\nu\) with the weight at \(\gamma_a\) positive, so translating the supports identifies the two least-weight monomials and forces translation zero. Then the \(\gamma_a\) and coefficients agree.

* If there are no nonzero finite labels, the endpoint pair is NN, DD, or DN, with ordinary factor respectively \(\ell+s/2\), \(\ell-s/2\), or \(\ell\). The first two are irreducible and their associate classes distinguish the labels and length by slope and positive constant term. The DN factor is a unit and is the only one not recovered individually from the heat germ. The three nonunit kinds above cannot be associates to one another: the first kind has a \(Y_a\) in its support, the second has two distinct exponential monomials, and ordinary linear factors have one.

Unique factorization in \({\cal A}\) therefore identifies, with multiplicities, every interval except the DN intervals, and their number is identified by dimension subtraction. This proof includes the case where the list of nonzero Robin labels is empty.

## 4. Recovering the DN intervals

Cancel the now-identical non-DN interval heat factors in the exact identity \(Z_B(t)=Z_{B'}(t)\); the traces are positive. For a DN interval direct sine/cosine separation gives eigenvalues \(\pi^2(n+1/2)^2/L^2\), \(n\ge0\). Poisson summation of the doubled half-integer lattice gives the exact formula
\[
 Z_{L,D,0}(t)=\frac{L}{2\sqrt{\pi t}}
 \left(1+2\sum_{k\ge1}(-1)^k e^{-k^2 L^2/t}\right).
\]
In each remaining product divide out the known count of \(1/(2\sqrt{\pi t})\) factors and the product of the lengths, the latter recoverable from the leading limit. If this list is nonempty, its normalized product is \(1-2m_0 e^{-L_0^2/t}+o(e^{-L_0^2/t})\), where \(L_0\) is the smallest remaining length and \(m_0\) its multiplicity. Indeed every other length has a strictly larger squared exponent, as does each cross term and each nonfirst Fourier mode. Both \(L_0\) and \(m_0\) are thus determined. Cancel its factors and repeat. This completes the proof.

## Relation to prior work

* R. S. Laugesen, [The Robin Laplacian: spectral conjectures, rectangular theorems](https://arxiv.org/abs/1905.07658), Theorem 3.12 (proof in §7), treats hearing a rectangle with a single common nonzero Robin parameter fixed in advance via two eigenvalues. The present assertion compares arbitrary independent and unknown coefficients/Dirichlet labels on all faces, and arbitrary dimension; it uses the full spectrum and makes no two-frequency claim.
* J. D. Bondurant and S. A. Fulling, [The Dirichlet-to-Robin Transform](https://arxiv.org/abs/math-ph/0408054), §3, derive the standard half-line kernel and Robin heat coefficients. H. P. W. Gottlieb, [Eigenvalues of the Laplacian with Neumann boundary conditions](https://doi.org/10.1017/S0334270000004525), 1985, computes heat coefficients and Poisson residuals for some purely Dirichlet/Neumann rectangular configurations. Those forward formulas are not claimed new.
* E. M. E. Zayed, [On hearing the shape of a bounded domain with Robin boundary conditions](https://doi.org/10.1093/imamat/64.1.95), studies finitely many heat invariants for smoothly bounded planar or 3D domains; the problem, class, and geometric invariants differ. The recent primary [heat kernel on curvilinear polygonal domains](https://doi.org/10.1007/s40316-024-00237-4) gives corner-detection results, including selected mixed boundary conditions, not assignment of independently unknown Robin face data to box axes.
* Targeted searches under unknown Robin impedance, inverse spectral reconstruction of rectangles/boxes, mixed Dirichlet–Neumann–Robin boxes, heat trace factorization, and current Kiwi/Cinna catalogs did not find the full inverse theorem. This is a priority screen, not proof of absence. The distinctive new step is the exact erfc-factor recovery even when squares of the unknown Robin labels are rationally dependent, and the handling of the otherwise invisible DN axes.
