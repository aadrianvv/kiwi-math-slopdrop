# Inward approximation of positive definite functions is exactly spectral synthesis

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. Throughout, "vanishes outside an open set" includes vanishing on its boundary, but does not require the closed support to be contained in the open set.

**Theorem.** Let \(\Omega\subset\mathbb R^d\) be bounded, open, centrally symmetric, and contain \(0\). Write \(A=A(\mathbb R^d)=\mathcal F^{-1}L^1(\mathbb R^d)\), with norm \(\|u\|_A=\|\widehat u\|_1\), and set
\[
 I_\Omega=\{u\in A:u=0\text{ on }\Omega^c\},\qquad
 J_\Omega=\overline{\{u\in A:\operatorname{supp}u\Subset\Omega\}}^{\,A}.
\]
For an individual continuous positive definite \(f\) vanishing on \(\Omega^c\), the following are equivalent:
1. \(f\) is uniformly approximable by continuous positive definite functions with compact support in \(\Omega\).
2. The same approximation is possible in \(A\)-norm, even with smooth approximants.
3. \(f\in J_\Omega\).

Consequently every such \(f\) is approximable if and only if \(I_\Omega=J_\Omega\), that is, if and only if \(\Omega^c\) is a set of spectral synthesis. In particular every bounded open centrally symmetric set with the local continuous epigraph property has the approximation property. In \(d\ge3\) there are bounded **connected** open centrally symmetric sets with piecewise smooth boundary, having internal curved slits, for which it fails even for a smooth real radial positive definite function. A counterexample on the full spherical slit \(\Omega=B(0,R)\setminus r\mathbb S^{d-1}\), \(0<r<R\), is especially simple.

This is an answer by exact criterion to [Mavroudis 2013, §1.2](https://link.springer.com/article/10.1007/s13373-013-0039-x). It gives an affirmative answer to [Kolountzakis, *Orthogonal Fourier Analysis on Domains*, Question 3](https://eigen-space.org/ps/fuglede-phone.pdf#page=29) for the usual one-sided interpretation of piecewise smooth domains with the local continuous epigraph property; it gives a negative answer when the phrase includes curved slits. No assertion identifying the numerical Turán constant of a convex body or stating a gap between the two remaining extremal constants of a slit is made.

## 1. A fixed-support positive correction

We give the Euclidean quantitative form of the positive Fourier majorant used in [Lev 2022, §3.5](https://arxiv.org/pdf/2007.09930#page=7) and in [Broucke–Révész, Lemma 3.2](https://arxiv.org/html/2612.03944v2#S3.Thmlemma2). Its role here is to repair an approximation while the size of the correction tends to zero and **its support stays in a fixed small ball**, independently of the varying distance of the approximants to the boundary.

For every fixed compact \(K\subset\mathbb R^d\) and every \(a>0\), there is \(C=C(K,a)\) such that, if \(u\in A\) has support in \(K\), there is a continuous positive definite \(b\) supported in \(B(0,a)\) with
\[
                    \widehat b\ge|\widehat u|,
        \qquad      \|b\|_A=b(0)\le C\|u\|_A.                  \tag{1}
\]
If \(u\) is smooth, \(b\) may be chosen smooth. To prove this, choose \(\chi\in C_c^\infty\) equal to 1 on a neighborhood of \(K\); then \(U=\widehat u=U*\widehat\chi\). For \(Q_k=k+[-1/2,1/2]^d\), \(k\in\mathbb Z^d\), let \(m_k=\sup_{Q_k}|U|\). We have
\[
 \sum_km_k\le\int |U(\eta)|\sum_k\sup_{\xi\in Q_k}
                    |\widehat\chi(\xi-\eta)|\,d\eta
          \le C_K\|U\|_1.                                   \tag{2}
\]
The inner sum is uniformly bounded in \(\eta\) by Schwartz decay and integer translation of the unit boxes.

Choose a real smooth nonnegative bump \(\psi\) supported in a sufficiently small origin-centered ball so that \(\varphi=\psi*\widetilde\psi\) is supported in \(B(0,a)\) and \(\widehat\varphi\ge c>0\) on \(Q_0\), where \(\widetilde\psi(x)=\overline{\psi(-x)}\). For instance, each phase \(2\pi x\cdot\xi\) for \(x\in\operatorname{supp}\psi,\ \xi\in Q_0\) can be kept in \((-\pi/4,\pi/4)\), giving a positive lower bound for \(\operatorname{Re}\widehat\psi\). Put
\[
 b(x)=c^{-1}\varphi(x)\sum_k m_k e^{2\pi i k\cdot x}.
\]
The absolutely convergent sum has Fourier density \(c^{-1}\sum_k m_k\widehat\varphi(\xi-k)\), which is integrable, nonnegative, and dominates \(m_k\) on \(Q_k\). This proves (1); if \(u\) is smooth and compactly supported then the \(m_k\) decay faster than every power, giving smooth \(b\). If \(u\) is real and even then \(m_{-k}=m_k\), so this repair can be taken real and even as well.

## 2. Approximation and its converse

A continuous compactly supported positive definite \(f\) belongs to \(A\): by Bochner its Fourier transform is a finite positive measure, and compact physical support makes that distribution the continuous density \(\widehat f\), so \(\widehat f\in L^1\) and \(\int\widehat f=f(0)\).

Uniform convergence \(f_j\to f\) for positive definite functions all supported in \(\overline\Omega\) implies \(A\)-norm convergence. Indeed \(f_j\to f\) first in physical \(L^1\), hence \(\widehat f_j\to\widehat f\) uniformly. These densities are nonnegative and their total masses \(f_j(0)\) converge to \(f(0)\). Scheffé's lemma, or integrating
\(\min(\widehat f_j,\widehat f)\to\widehat f\) by dominated convergence, gives \(\|\widehat f_j-\widehat f\|_1\to0\). Thus (1) of the theorem implies (3).

Conversely, take \(f\in J_\Omega\) positive definite and \(h_j\in A\) supported compactly in \(\Omega\) with \(h_j\to f\) in \(A\). Replace \(h_j\) by its Hermitian part \((h_j+\widetilde h_j)/2\); \(\widehat h_j\) is now real. If desired, convolve each \(h_j\) with a smooth compact approximate identity of radius below its own support margin, making it smooth without changing the limit in \(A\). Apply (1) to \(h_j-f\), with \(K=\overline\Omega\) and \(B(0,a)\Subset\Omega\), to obtain \(b_j\to0\) in \(A\). Then \(g_j=h_j+b_j\) has compact support in \(\Omega\) and \(\widehat g_j\ge\widehat f\ge0\). It approximates \(f\) in \(A\). For smooth approximants **without** assuming smooth \(f\), convolve each resulting positive definite \(g_j\) with a smooth compact positive definite approximate identity of a still smaller radius; this preserves positivity and inner support, with arbitrarily small extra \(A\)-norm error. Such identities are obtained by dilating nonzero convolutions \(\psi*\widetilde\psi\) with \(\psi\ge0\) and normalizing their integrals. This proves (3) implies (2), and \(\|\cdot\|_\infty\le\|\cdot\|_A\) proves the remaining implication.

For the universal criterion, suppose all positive definite \(f\in I_\Omega\) are approximable. For any Hermitian \(u\in I_\Omega\), choose \(b\) as in (1) supported compactly in \(\Omega\). Then \(u+b\) is positive definite in \(I_\Omega\), so \(u+b\in J_\Omega\) and hence \(u\in J_\Omega\). Every element of \(I_\Omega\) is a complex linear combination of Hermitian elements of \(I_\Omega\) by central symmetry, yielding \(I_\Omega=J_\Omega\). The reverse implication is immediate. The equality is the defining Fourier-algebra criterion for spectral synthesis of \(\Omega^c\): approximants whose supports avoid a neighborhood of \(\Omega^c\) have compact inner support since \(\Omega\) is bounded.

If \(f\ne0\) and the desired approximants are normalized by \(g_j(0)=f(0)\), rescale by \(f(0)/g_j(0)\), which tends to 1. The conclusion and characterization are unchanged.

## 3. Geometry, including a smooth slit counterexample

**The one-sided positive result.** The synthesis input for continuous graph neighborhoods is already present in [Kolountzakis–Lev–Matolcsi, Lemma 4.4](https://eigen-space.org/ps/td.pdf#page=10), where they explicitly note that their approximants need not be positive definite. The reason is local: in a graph chart where \(\Omega\) sits strictly above a continuous graph, any compactly contained portion of the chart's intersection with \(\bar\Omega\) moves into \(\Omega\) under a small positive shift in the vertical direction. Cover \(\bar\Omega\) by finitely many such neighborhoods and interior neighborhoods, take a subordinate smooth partition of unity, multiply \(u\in I_\Omega\) by the partition functions, and translate each boundary piece inward. Translation is strongly continuous in \(A\) (on the Fourier side it multiplies by a phase tending pointwise to 1), and smooth compact multipliers act boundedly on \(A\) by convolution. These inner-supported sums converge to \(u\) in \(A\). The theorem above adds positivity. In particular no convexity, smoothness beyond continuous graphs, or star-shapedness is required; any fixed finite union of separated such components also works.

**The counterexample.** Fix \(d\ge3\) and \(0<r<R\). Let \(E\) be either the full sphere \(r\mathbb S^{d-1}\), or the union of two disjoint antipodal closed spherical caps of opening angle less than \(\pi/2\) on it. Put \(\Omega=B(0,R)\setminus E\). In the caps case \(\Omega\) is connected: the inner ball and outer annular region connect across any open patch of the sphere outside the caps, and other remaining sphere points also connect radially to the inner ball. The boundary consists of smooth spherical pieces with circular or spherical edges, but the slit has \(\Omega\) locally on both sides.

Pick a nonnegative smooth even function \(\rho\) on the unit sphere, not identically zero, supported in the interiors of the caps in the second case; use \(\rho=1\) for the full sphere. Define the Schwartz-type surface pseudomeasure
\[
  S(u)=\int_{\mathbb S^{d-1}}\rho(\theta)\,\theta\cdot\nabla u(r\theta)\,d\sigma(\theta)
\]
for smooth \(u\). Its Fourier transform is bounded. For completeness, write \(\xi=|\xi|e\) and \(\theta=te+\sqrt{1-t^2}\,\eta\) with \(\eta\in e^\perp\cap\mathbb S^{d-1}\). Up to constant factors \(\widehat S(\xi)\) is \(|\xi|\) times the one-variable Fourier integral with phase \(2\pi r|\xi|t\) and amplitude
\[
 t(1-t^2)^{(d-3)/2}
    \int_{\mathbb S^{d-2}\cap e^\perp}\rho(te+\sqrt{1-t^2}\eta)\,d\sigma(\eta),
 \qquad -1<t<1.
\]
The amplitude has uniformly bounded total variation in \(e\): differentiating the average costs \(O((1-t^2)^{-1/2})\); the weight and its derivative are integrable, including the case \(d=3\) where the weight is constant. Integration by parts (including the endpoint terms) gives the needed \(O(|\xi|^{-1})\) oscillatory integral. Thus \(S\) extends continuously to \(A\) by Fourier pairing. It annihilates \(J_\Omega\): for a compact inner-supported \(A\)-function first approximate it in \(A\) by convolution with small smooth kernels preserving positive distance from \(E\). Their normal derivatives at \(E\) are zero.

Now take a real radial smooth test \(u(x)=(|x|-r)\zeta(|x|)\), where \(\zeta\) is supported in a small interval around \(r\) inside \((0,R)\), and \(\zeta(r)=1\). It vanishes on \(\Omega^c\) but \(S(u)=\int\rho>0\). Add the positive definite correction in (1), supported in a ball smaller than \(r\). Since \(u\) is smooth, take the correction smooth and radially average it over rotations to obtain a smooth radial \(b\): \(u+b\) remains positive definite by averaging, since \(u\) is radial, and \(b\) keeps its small origin support. Then \(f=u+b\) is a smooth radial positive definite function in \(I_\Omega\) with \(S(f)>0\). Hence \(f\notin J_\Omega\), and it has no uniform positive definite inward approximation. This is the classical Schwartz nonsynthesis mechanism for spheres, here converted into a positive definite function and usable on connected slit domains.

For a **full** round slit, the corresponding affirmative statement holds in \(d=1,2\): finite sets in dimension one and circles in the plane are sets of spectral synthesis (the latter is [Herz, *Spectral synthesis for the circle*, Ann. Math. 68 (1958), 709–712](https://www.jstor.org/stable/i307301)). To apply these results first cut away the outer boundary by the local translation argument above, choosing boundary patches disjoint from the slit. Now the function has compact support in the outer ball and still vanishes on the inner sphere. Synthesize the inner sphere and multiply those approximants by a fixed smooth cutoff supported inside the outer ball and identically 1 on the function's support. This gives inward synthesis for both boundaries, and the theorem applies.

## 4. The inner Turán closure constant, for all LCA groups

Here is a separate short consequence of the **quantitative** majorant already established by Broucke–Révész's proof of Lemma 3.2, not a claim that the majorant is new. Use their real even symmetrized Wiener amalgam space \(X\), their cone \(P=\{f:\widehat f\ge0\}\), and their notation \(Q_{0,\Omega}=\overline{\{f\in X:\operatorname{supp}f\subseteq\Omega\}}^{\,X}\). For every symmetric open neighborhood \(\Omega\) of zero in any LCA group,
\[
 Q_{0,\Omega}\cap P
       =\overline{\{f\in P:\operatorname{supp}f\subseteq\Omega\}}^{\,X}.
                                                               \tag{3}
\]
Indeed, if \(h_j\to f\in Q_{0,\Omega}\cap P\) with \(\operatorname{supp}h_j\subseteq\Omega\), apply Broucke–Révész's construction to \(f-h_j\) with fixed \(V+V\Subset\Omega\). Their estimate (3.2) and the fixed modulation norm of their window give \(\|q_j\|_{SW}\le C_V\|f-h_j\|_{SW}\), with \(\operatorname{supp}q_j\subseteq V+V\) and \(\widehat q_j\ge \widehat f-\widehat h_j\). Hence \(h_j+q_j\to f\), still with support contained in \(\Omega\), and \(\widehat{h_j+q_j}\ge\widehat f\ge0\). The other inclusion follows by closedness. With normalization at zero and continuity of integration in \(SW\), (3) gives
\[
                 \mathcal T_{00}(\Omega)=\mathcal T_0(\Omega)
\]
in [their §4 notation](https://arxiv.org/html/2612.03944v2#S4), where possible strictness was left open. It gives **no** equality or strictness assertion for the remaining comparison \(\mathcal T_0(\Omega)\) versus \(\mathcal T(\Omega)\) in their Problem 4.6, even for the spherical slit.

## 5. Priority check and exact added scope

Mavroudis's 2013 results give inward approximation for strictly star-shaped domains, finite unions of intervals, and radial functions on a ball and separated annuli; the latter separation is strict, so it does not include the full spherical slit. His one-dimensional proof already repairs positivity after a cutoff, by a different small-scale procedure. The local translation argument for ordinary \(A\)-norm approximation is explicitly credited to Kolountzakis–Lev–Matolcsi (and their Matei–Meyer–Ortega-Cerdà precursor). Lev 2022 §3.5 already uses a small-support positive Fourier majorant in one dimension, and his nonsynthesis tiling example together with the argument noted in Kolountzakis–Lev–Matolcsi after Lemma 4.6 implies failure of arbitrary-domain inward positive approximation on an irregular one-dimensional domain. Thus no claim is made that the unrestricted yes/no obstruction or the Fourier majorant are new in isolation. Broucke–Révész give the general LCA quantitative majorant and discuss synthesis versus Turán duality, including the classic sphere as a nonsynthesis set. The added claims here are the exact function-wise and domain-wise approximation criterion, strong positive approximation on continuous-graph domains, explicit smooth positive definite examples on a full sphere or connected slit domain, and the precise inner-closure equality (3) including \(\mathcal T_{00}=\mathcal T_0\). Targeted follow-up and corpus searches did not locate these exact statements. They should not be advertised as a solution of the classical convex-body Turán conjecture.
