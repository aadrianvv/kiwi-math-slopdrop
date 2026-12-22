# Summably near-lattice translates cannot give a bounded-coefficient coordinate system

Independently checked research draft, 17 December 2026. A restricted negative result on **old near-integer translation families**, not an answer to the unrestricted existence problem. The latter was answered positively for \(2\le p<\infty\) by Freeman–Liehr–Taylor in October 2026. The result below gives a restriction on allowable translation parameters that does not require decay, continuity, or nonvanishing of the generators.

**Theorem.** Let \(1\le p\le2\) and \(d\ge1\). Fix finitely many \(g_i\in L^p(\mathbb R^d)\) and countable indexed collections \(\Lambda_i\subset\mathbb R^d\), where \(1\le i\le r\). Assume that for each \(i\) there are \(v_i\in\mathbb R^d\setminus\{0\}\), a finite nonempty set \(A_i\subset\mathbb R/\mathbb Z\), and \(q_i\in(0,\infty)\) such that
\[
  \sum_{\lambda\in\Lambda_i}\delta_i(\lambda)^{q_i}<\infty,\qquad
  \delta_i(\lambda)=\operatorname{dist}(\langle\lambda,v_i\rangle\bmod 1,A_i).
  \tag{1}
\]
For \(M<\infty\), let \(B_M\) be the \(L^p\)-closure of all finite sums of the indexed translates \(T_\lambda g_i\), with coefficient modulus at each index at most \(M\). Then each \(B_M\) is nowhere dense. In particular \(\bigcup_{M=1}^\infty B_M\) is meagre, and no ordering of the translates can give even a Schauder frame for \(L^p(\mathbb R^d)\). Distinct colors can have incommensurable directions. There is no separation assumption; repetitions, if any, are counted with their indexed multiplicity in (1). The theorem also holds over the real scalar field.

For example, for \(d=1\), every sequence \(\lambda_n=n+O((1+|n|)^{-\varepsilon})\) with any \(\varepsilon>0\) is excluded, even though exponentially small nonzero perturbations of the integers can span \(L^2(\mathbb R)\) with a single generator. Geometry of supports of the generators and their Fourier transforms plays no role.

## 1. Enough alias cells

Take integers \(k_i\ge q_i\) with \(k_i\ge1\). Let \(\Gamma=\sum_i\mathbb Z v_i\), an abstract finitely generated free abelian group of rank \(R\ge1\). With a \(\mathbb Z\)-basis \(\omega_j\), its finite box
\[
 S_N=\Big\{\sum_{j=1}^R n_j\omega_j:0\le n_j<N\Big\}
\]
has \(N^R\) distinct members. For each \(i\), let \(\mathcal C_i\) be the cosets modulo \(\mathbb Z v_i\) meeting \(S_N\). Then \(\#\mathcal C_i=O_i(N^{R-1})\). Indeed, each such coset contains a point \(s\in S_N\) with \(s-v_i\notin S_N\), by taking the smallest occupied coordinate on the \(v_i\)-line. In the chosen \(\mathbb Z\)-basis the set of such points is contained in the union of boundary slabs of fixed widths given by the absolute integer coordinates of \(v_i\).

Choose \(N\) large enough that
\[
 \sum_i \#\mathcal C_i\, |A_i|\,k_i<|S_N|,
\]
and abbreviate \(S=S_N\). Fix an open bounded ball \(\Omega\) sufficiently small that the cells \(\Omega+s\), \(s\in S\), are disjoint. Since \(S\) is finite, this is possible even if \(\Gamma\) is dense. For the real version choose the ball center and shrink it also so that all cells are disjoint from the reflections of all the cells; exclude only finitely many center points.

The Fourier transforms \(G_i=\widehat{g_i}\) are functions in \(L^{p'}\), with \(p'=\infty\) allowed, by Hausdorff–Young. Choose a measurable \(E\subset\Omega\) of positive measure on which the finitely many \(G_i(x+s)\) are all bounded by some constant. This is possible by increasing the bound, since all are finite almost everywhere.

For each \(i,C\in\mathcal C_i\) choose a representative \(s_C\in S\cap C\). Write \(s=s_C+j_{i,C}(s)v_i\) for \(s\in S\cap C\), with \(j_{i,C}(s)\in\mathbb Z\). At each \(x\in E\) impose on the row \((b_s(x))_{s\in S}\) the homogeneous equations
\[
 \sum_{s\in S\cap C} b_s(x)\,G_i(x+s)\,
      e^{-2\pi i a j_{i,C}(s)}\,j_{i,C}(s)^\ell=0
 \quad(i,\ C\in\mathcal C_i,\ a\in A_i,\ 0\le\ell<k_i).
 \tag{2}
\]
These have fewer equations than unknowns, so select a measurable row of Euclidean norm one. For example take the orthogonal projection \(P(x)\) onto the kernel of the displayed coefficient matrix (entries measurable by taking the limit of \((I+nM^*M)^{-1}\)). Choose the first standard coordinate vector with \(P(x)e_s\ne0\) and normalize its projection. The choice of representative for a residue \(a\bmod1\) does not matter.

## 2. A noncompact observation map with summable images

Define
\[
  (OF)(x)=\sum_{s\in S} b_s(x)\widehat F(x+s),\qquad x\in E,
  \tag{3}
\]
as an operator \(L^p(\mathbb R^d)\to L^2(E)\). This is bounded: the coefficients have modulus at most one, and Hausdorff–Young and \(p'\ge2\) bound each restricted Fourier transform in \(L^2(E)\).

For a generator \(i\) and a translation \(\lambda\), write \(\langle\lambda,v_i\rangle=m+a+\eta\) with \(m\in\mathbb Z\), \(a\in A_i\), \(|\eta|=\delta_i(\lambda)\). In (3) for \(T_\lambda g_i\), a coset contribution factors out \(e^{-2\pi i\langle\lambda,x+s_C\rangle}\). The remaining phase on \(s=s_C+j v_i\) is \(e^{-2\pi i a j} e^{-2\pi i\eta j}\). Subtract the Taylor polynomial of the last exponential of degrees \(0,\ldots,k_i-1\); (2) makes it vanish on that coset. The remainder is bounded by \((2\pi|j|)^{k_i}|\eta|^{k_i}/k_i!\). Since this only uses finitely many \(j\), with \(G_i(x+s)\) bounded on \(E\), we have
\[
 \|O(T_\lambda g_i)\|_{L^2(E)}\le C_i\,\delta_i(\lambda)^{k_i},
 \qquad
 \sum_{i,\lambda}\|O(T_\lambda g_i)\|_{L^2(E)}<\infty.
 \tag{4}
\]
The last statement follows from (1), since \(k_i\ge q_i\) and \(0\le\delta_i(\lambda)\le1/2\).

However, (3) is not compact. Some \(b_{s_*}\) is nonzero on a set of positive measure, since the finite row has unit norm. Choose a Schwartz \(F\) with \(\widehat F\in C_c^\infty(\Omega+s_*)\) nonzero on a positive-measure subset of this set after translation. This is possible by exhausting the open cell by compact sub-balls. Thus \(OF=h\ne0\), and only the single cell \(s_*\) contributes. For the real version choose \(\widehat F\) with an additional conjugate reflected bump on \(-(\Omega+s_*)\), which contributes to no other observation cell. For any fixed \(u\ne0\), the translations \(T_{mu}F\), \(m=1,2,\ldots\), have fixed \(L^p\) norm and are observed as
\[
 O(T_{mu}F)(x)=e^{-2\pi im\langle u,x+s_*\rangle}h(x).
\]
Their observed norms are equal and nonzero; their inner products tend to zero when the pairwise index differences grow, by the Riemann–Lebesgue lemma for \(|h|^2\mathbf1_E\). Thus the observed sequence has no convergent subsequence. This argument uses a single cell, so no common annihilator for the possibly incommensurable directions is required.

## 3. Generic failure and the frame consequence

For each \(M\), the images of finite coefficient-bounded sums are relatively compact by (4): for any finite truncation, the initial part lies in a bounded finite-dimensional set, and the remaining norm is uniformly at most \(M\) times the corresponding tail in (4). Let \(C_M\) be their compact closure in \(L^2(E)\). By continuity \(B_M\subset O^{-1}(C_M)\). The latter is closed with empty interior because otherwise \(O\) maps a whole translated ball, hence the unit ball after translation and rescaling, into a relatively compact set. This would contradict noncompactness of \(O\). The meagreness statement follows.

For a Schauder frame \(F=\lim_{n\to\infty}\sum_{j=1}^n\phi_j(F)x_j\) with bounded coefficient functionals, the partial sum operators \(P_n\) have uniformly bounded norm by the uniform boundedness theorem. Then \(\|\phi_n\|\|x_n\|=\|P_n-P_{n-1}\|\le2\sup_j\|P_j\|\). If the \(x_n\) are translates of finitely many nonzero \(g_i\), their norms have a positive lower bound, so the coefficients of each \(F\) are bounded in modulus uniformly in \(n\). Zero generator terms can simply be dropped. Thus every \(F\) would belong to \(\bigcup_M B_M\), impossible by Baire. This argument does not require unique expansion. The larger nowhere-density result makes no assumptions on how coefficients or order are chosen.

## Relation to the old problem and prior results

* T. E. Olson and R. A. Zalik, *Nonexistence of a Riesz basis of translates* (1992), asked whether Schauder bases of translates are possible; see the primary exposition and source [C. Heil, Density of Gabor Schauder bases](https://heil.math.gatech.edu/papers/schauder.pdf), introduction. Heil's Theorem 5.1 excludes generators in \(L^1\cap L^2\), or a lower frame bound, for arbitrary parameters. The present theorem takes arbitrary generators and a restriction on the parameters that the earlier theorem did not impose.
* A. Olevskii, [Completeness in \(L^2(\mathbb R)\) of almost integer translates](https://doi.org/10.1016/S0764-4442(97)87873-1) (1997), proves completeness for a suitable generator for nonzero perturbations \(n+o(1)\). A. Olevskii and A. Ulanovskii, [Discrete Translates in Function Spaces](https://arxiv.org/abs/1612.00811), give Schwartz generators with simultaneous completeness in all \(L^p\), \(p>1\), for exponentially small nonzero perturbations. Completeness asserts approximation with unrestricted coefficients, consistent with the nowhere-density of all fixed coefficient bounds. The known obstruction to completeness for an exact one-dimensional lattice, credited to Atzmon–Olevskii in the next reference, is different and does not apply to nonzero summable errors.
* D. Freeman, L. Liehr and M. A. Taylor, [Structured coordinate systems in \(L^p(\mathbb R)\)](https://arxiv.org/html/2610.18709v2), Theorems 1.3–1.4, give positive Schauder basis constructions for \(p\ge2\), and for \(p>2\) allow the frequencies to come from **any unbounded set**, including an exact lattice. Thus the restriction \(p\le2\) in the theorem is substantive and cannot be removed. Their discussion in §1.6 distinguishes exact lattices and complete near-lattice systems. It does not give the present negative near-lattice statement.
* N. Lev and A. Tselishchev, [Schauder frames of discrete translates in \(L^p(\mathbb R)\)](https://arxiv.org/abs/2402.09915), construct **conditional frames** with \(|\lambda_n|=n+o(1)\) for \(p>(1+\sqrt5)/2\). They do not assert \(\ell^q\)-summable errors; the present theorem requires that stronger hypothesis and is consistent with those constructions. Their earlier [no unconditional frames of translates](https://arxiv.org/abs/2312.01757) theorem for \(1\le p\le2\) applies to unrestricted parameters but a stricter notion of convergence.
* Targeted searches for almost-integer or lattice perturbations with summable errors, Olson–Zalik restrictions, and observation by Fourier alias differences did not locate the stated bounded-coefficient or multiple-generator theorem. This is a screened novelty assessment, not an assertion of exhaustive prior-art absence.
