# Into-isometries from quartic norm spheres to Hilbert-valued L⁴ are linear

Research manuscript, 18 December 2026. No surjectivity and no dimension hypotheses.

**Theorem.** Let \(X\) be a real normed space such that \(P(x)=\|x\|^4\) is a continuous homogeneous quartic polynomial, and let \(\mathcal H\) be a real or complex Hilbert space. Every isometric embedding
\[
 f:S_X\longrightarrow S_{L^4(\nu;\mathcal H)}
\]
is the restriction of a unique real-linear isometric embedding of the whole \(X\). No assumption that \(X\) is itself a whole \(L^4\) space, or even a given subspace of one, is needed. In particular this applies to arbitrary real linear subspaces of \(L^4\), including non-Hilbert finite-dimensional ones. If \(X\) is complex with a quartic norm-power on its real underlying space, the conclusion is real-linear, not necessarily complex-linear.

**Exact scope and prior.** [Javier Cabello Sánchez, *A reflection on Tingley's problem and some applications*, arXiv:1810.02461, Conjecture 4.13](https://arxiv.org/pdf/1810.02461#page=20), asks whether strict convexity of the target is equivalent to linear extendability of every sphere isometric embedding into it. Our result is a positive sector of the into direction, under the stated restrictions on both source and target; it does not assume a surjective sphere map. [Xiuzhong Yang, *On extension of isometries between unit spheres of \(L_p(\mu)\) and \(L_p(\nu,H)\)*, J. Math. Anal. Appl. 323 (2006)](https://doi.org/10.1016/j.jmaa.2005.11.013), proves extension for **whole scalar \(L^p(\mu)\)** sources, \(1<p\ne2\), into Hilbert-valued \(L^p\). We recover its \(p=4\) sector and strengthen the source geometry, not the range of exponents. The distinction is genuine even in finite dimension: the norm \((\sum_i x_i^4+(\sum_i x_i)^4)^{1/4}\) for \(d\ge2\) is a subspace norm of \(\ell_4^{d+1}\) but not linearly isometric to \(\ell_4^d\), since its quartic catalecticant has rank \(d+1\) (the \(d\) diagonal square monomials and the additional squared linear form are independent), whereas that of a whole scalar \(d\)-dimensional \(L^4\) has rank \(d\). Our theorem is not a claim to solve the surjective Tingley problem, for which [OpenAI's September 2026 preprint](https://github.com/openai/math/tree/main/preprints/A-positive-solution-to-Tingleys-problem-September-23-2026) gives a general affirmative result. Targeted prior searches did not locate the arbitrary quartic-source into result proved here.

## 1. Quartic chords identify a quadratic map in scalar L²

First take a real scalar \(L^4(\nu)\) target. It is strictly convex: if unit vectors \(a,b\) have \(\|a-b\|=2\), then \(b=-a\). Since \(f\) is an isometry on the sphere, \(f(-x)=-f(x)\). Its radial extension \(F(0)=0,\ F(x)=\|x\|f(x/\|x\|)\) is odd, positively homogeneous, norm-preserving, and 3-Lipschitz on the whole space. For example if \(r=\|x\|\ge s=\|y\|>0\), subtract \(s f(x/r)\) and use
\[
 \|F(x)-F(y)\|\le r-s+s\|x/r-y/s\|
       \le2(r-s)+\|x-y\|\le3\|x-y\|.
\]
The case \(y=0\) is immediate.

Let \(B\) be the real symmetric four-linear polarization of \(P\). If \(a,b\) are unit vectors, both chords with the plus and minus signs are preserved, by oddness, and
\[
 P(a+b)+P(a-b)-2P(a)-2P(b)=12 B(a,a,b,b).
\]
Expanding the same even combination in the scalar \(L^4\) target gives \(12\int F(a)^2 F(b)^2\,d\nu\). Separate homogeneity therefore gives, for **all** \(x,y\in X\),
\[
 \langle F(x)^2,F(y)^2\rangle_{L^2(\nu)}=B(x,x,y,y). \tag{1}
\]
This is separate homogeneity of the *biquadratic coefficient*, not an assumption that the original unequal-norm chords are preserved.

Restrict to any finite-dimensional real subspace \(E\subseteq X\). Equation (1) implies that \(x\otimes x\mapsto F(x)^2\) extends to a linear map from \(\operatorname{Sym}^2 E\) into \(L^2(\nu)\). Indeed, the pure squares span the symmetric tensor space, and whenever \(\sum_i a_i x_i\otimes x_i=0\), the squared \(L^2\)-norm of \(\sum_i a_iF(x_i)^2\) is zero by (1) and the four-linear expression. Thus \(F(x)^2\) is a homogeneous quadratic \(L^2\)-valued polynomial on \(E\).

Choose a basis of \(E\), fix representatives of its finitely many coefficient functions, and denote the corresponding real pointwise form by \(q_\omega(x)\). On a single conull set,
\[
 q_\omega(x)=F(x)(\omega)^2,\qquad F(-x)(\omega)=-F(x)(\omega)
       \quad\text{for every }x\text{ with rational basis coordinates}.
\]
Here the representatives of the countably many \(F(x)\)'s may be chosen independently, then the equality exceptions removed simultaneously. The polynomial \(q_\omega\) is positive semidefinite on \(E\) by density of those rational points. We do not assume pointwise continuity of \(x\mapsto F(x)(\omega)\).

## 2. A mesh argument fixes the signs

Fix any segment with rational endpoints \(x,y\in E\), and partition it into \(m\) equal rational steps \(x_0=x,x_m=y\). Fix \(\eta>0\). If \(q_\omega\ge\eta\) on this segment and \(F(x)(\omega),F(y)(\omega)\) have opposite signs, then some consecutive mesh values have opposite signs and their difference has magnitude at least \(2\sqrt\eta\). By the union bound, Markov's inequality and the 3-Lipschitz estimate, the measure of this event is at most
\[
 (2\sqrt{\eta})^{-4}
   \sum_{j=1}^{m}\|F(x_j)-F(x_{j-1})\|_{L^4}^{4}
 \ \le\ \frac{3^4\|x-y\|^4}{16\eta^2m^3}.
\]
The event is independent of \(m\), so it has measure zero. The minimum of \(q_\omega\) along the compact segment is measurable by taking an infimum over rational parameters. Passing through a countable sequence \(\eta\downarrow0\) and then the countably many rational endpoint segments gives a single conull set on which:
\[
 \text{if }q_\omega>0\text{ on a rational-endpoint segment, the endpoint signs agree.} \tag{2}
\]

Fix \(\omega\) in this conull set. If the real PSD form \(q_\omega\) has rank at least two, represent it as \(\|A_\omega x\|_2^2\) and choose rational \(x,y\) whose images under \(A_\omega\) are linearly independent (an open nonempty condition). The segments \([x,y]\) and \([y,-x]\) both avoid the kernel. By (2) the signs at \(x\) and \(-x\) must agree, contradicting oddness and \(q_\omega(x)>0\). Thus the rank is at most one. In the rank-one case \(q_\omega=\ell_\omega^2\) for a real linear functional. Any two rational points with \(\ell_\omega>0\) are joined by a kernel-avoiding segment and have the same sign; oddness gives the opposite sign on the negative half-space, with zero value on the kernel. Hence on all rational points \(F(x)(\omega)\) is one of \(\ell_\omega(x)\) and \(-\ell_\omega(x)\), with a single choice for this \(\omega\). Rank zero is identically zero. No measurability of a choice of functional or sign is needed: this proves the linear identity with the previously chosen representatives on the countable rational span. Continuity then implies linearity of \(F\) on \(E\) in \(L^4\).

Since \(E\) was arbitrary, \(F\) is real-linear on \(X\) and norm-preserving. The sphere determines the positive radial extension, so uniqueness is automatic.

## 3. Hilbert-valued targets by Gaussianization

For a real Hilbert space \(\mathcal H\), take independent standard real Gaussian coordinates \(G_i\) indexed by an orthonormal basis \(e_i\), on a probability space. The map
\[
 J h=3^{-1/4}\sum_i\langle h,e_i\rangle\,G_i
\]
is a linear isometry into real scalar \(L^4\), since a centered real Gaussian with variance \(\|h\|^2\) has fourth moment \(3\|h\|^4\). The sum converges in \(L^4\) along the countably many nonzero coordinates of any \(h\). On a sigma-finite base \(\nu\), composing pointwise with \(J\) and using the product measure embeds \(L^4(\nu;\mathcal H)\) linearly and isometrically into scalar real \(L^4\); this follows first for simple functions from the fourth-moment identity, then by completion.

For arbitrary \(\nu\), apply this locally on each finite-dimensional subspace \(E\) of the source. Its metric sphere and hence its image are separable. Each of a countable dense family of image functions is supported, up to null sets, on a sigma-finite subset (use the superlevel sets of its norm). Their union is sigma-finite, and every other image function is zero outside by \(L^4\)-norm continuity. Thus the scalar theorem applies on \(E\) after the faithful Gaussian embedding. It gives linearity there, and hence globally. For a complex Hilbert target use its real Hilbert structure. \(\square\)
