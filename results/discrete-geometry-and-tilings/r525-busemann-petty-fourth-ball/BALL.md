# Ball-target section counterexamples in dimensions five and six

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r525.md). This is not peer review or formal verification.

Research manuscript. [Proof and literature review](../../../review/reports/r525.md).

## 1. Results

Write \(B^n\) for the Euclidean unit ball. All planes below are linear. Averages on spheres and Grassmannians are probability averages.

**Theorem 1.** Fix \(n\in\{5,6\}\) and \(4\le k<n\). There are origin-symmetric analytic convex bodies of revolution \(K\subset\mathbb R^n\), with strictly positive curvature and radial functions arbitrarily close to one in \(C^{k-2,\alpha}\) for any fixed \(0<\alpha<1\), such that
\[
     |K|_n>|B^n|_n,\qquad
     |K\cap E|_j<|B^n\cap E|_j
                   \quad (k\le j<n,\ E\in G_{n,j}).
 \tag{1}
\]
In particular, taking \(k=4\) gives simultaneous strict inequalities in every section dimension from four to \(n-1\), with the **larger sections belonging to a ball**.

**Theorem 2.** For each \(n\in\{5,6\}\) and every continuous positive nonincreasing radial density \(g(|x|)\) there are origin-symmetric convex bodies \(K',L'\), with \(L'\) a ball, such that
\[
 \int_{tK'\cap E} g(|x|)\,dx_j <
 \int_{tL'\cap E} g(|x|)\,dx_j
 \quad (4\le j<n,\ E\in G_{n,j},\ t>0),
 \qquad
 \int_{K'} g(|x|)\,dx_n >
 \int_{L'} g(|x|)\,dx_n .
 \tag{2}
\]
Here \(dx_j\) is ordinary \(j\)-dimensional volume on \(E\). For \(g(r)=e^{-r^2/2}\) one can prescribe **any** ball \(L'=RB^n\) with \(0<R<1\). The theorem does not assert all prescribed radii. For general \(g\), the proof chooses the radius sufficiently small after \(K\) and \(g\) are fixed.

### Context and scope

- The Gaussian hyperplane case gives negative answers to the two remaining dimensions of [Milman's dilation question, recorded by Zvavitch](https://www.math.kent.edu/~zvavitch/zvavitch_sections_translations_dilates.pdf#page=2). [Zvavitch (2008), Theorem 1](https://www.math.kent.edu/~zvavitch/zvavitch_sections_translations_dilates.pdf#page=4) already settled \(n\ge7\), and his [earlier Gaussian section theorem](https://www.math.kent.edu/~zvavitch/gaussianBP.pdf) gives the affirmative result through dimension four from the comparison at \(t=1\). [Lafi–Zvavitch, Question 3 and Theorems 3–4](https://arxiv.org/html/2403.15682#S4) already give general nonconstant log-concave counterexamples from dimension five and rotationally invariant examples from seven. [Their Oberwolfach report, p. 3335, first open problem](https://publikationen.bibliothek.kit.edu/1000185268/167410491#page=35) specifically leaves the rotation-invariant strictly decreasing log-concave case open in dimensions five and six, suggesting the larger-section ball target for the underlying volume comparison. The transfer from that volume example to small-scale radial comparison is not the new input. This does not address the second, nonradial open problem on that page.
- [Busemann–Petty (1956), Problem 4, p. 90](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=3) asks for the minimizer of the maximum central hyperplane-section volume at fixed volume. Scaling in (1) excludes the ball even as a local minimizer in the \(C^2\) topology in dimensions five and six. It does not determine the minimizer. [Zhang, Theorem 5 and Corollary 6, p. 541](https://arxiv.org/pdf/math/9903205#page=7) treats the positive low-dimensional comparison and cites earlier negative examples for the ball minimax in dimensions at least seven.
- [Papadimitrakis (1992), §1](https://fourier.math.uoc.gr/~papadim/Busemann-Petty.pdf) obtains the ordinary negative comparison in dimensions five and six with a nonball target. [Giannopoulos](https://doi.org/10.1112/S002557930001295X) and [Bourgain](https://archives.ihes.fr/document/M_90_13.pdf) already supply larger-section ball examples for hyperplanes in dimensions at least seven. [Bourgain–Zhang, Theorem 1.3](https://library.slmath.org/books/Book34/files/bourzhang.pdf#page=4) already gives simultaneous reversal in all section dimensions at least four with two bodies of revolution, without the ball target. [Zvavitch (2026), Theorem 1.1 and §3](https://arxiv.org/html/2608.29505v1#S3) simultaneously reverses section and projection comparisons with two bodies of revolution, not a ball target. This manuscript does not claim failure in section dimensions two or three; compare [Lin–Liu–Xiong, Theorem 1.1](https://arxiv.org/html/2608.05621v2#S1) for the affirmative volume comparison there. The comparison with the ball on the **smaller**-section side is also a different question.

## 2. A profile with one-signed spherical averages

For an integer \(k\ge4\) put
\[
 F(z)=\operatorname{Re}(1+iz)^{-k}.
\]
For \(k=4\) this is simply \((1-6z^2+z^4)/(1+z^2)^4\). The key identity, for \(U\) uniform on \(S^{k-1}\), is
\[
     \mathbb E F(sU_1)=(1+s^2)^{-(k+1)/2}.
 \tag{3}
\]
Indeed for \(|s|<1\) expand in powers and use
\(\mathbb E U_1^{2j}=(1/2)_j/(k/2)_j\), where \((a)_j\) denotes rising factorial. The coefficient of \((-s^2)^j\) is
\[
 \frac{(k)_{2j}}{(2j)!}\frac{(1/2)_j}{(k/2)_j}
       =\frac{((k+1)/2)_j}{j!}.
\]
Both sides are real analytic on the real line (the integrand extends holomorphically locally by averaging the two signs of \(i\)), proving (3).

For \(0<\theta<1/2\), let \(f(u)=F(u_n/\theta)\) on \(S^{n-1}\). Its mean on the unit sphere of a \(k\)-plane \(E\) is, by (3),
\[
        (1+|P_E e_n|^2/\theta^2)^{-(k+1)/2}>0.
 \tag{4}
\]
Averaging over \(k\)-planes inside any fixed larger plane shows strict positivity for all higher-dimensional spherical averages as well.

On the full sphere one has
\[
        0<\mathbb E f\le C_{n,k}\theta^k,
           \qquad \mathbb E f^2\ge c_{n,k}\theta .
 \tag{5}
\]
For the first, average (4) over \(G_{n,k}\). The squared projection has the beta distribution of parameters \(k/2,(n-k)/2\), by uniform spherical coordinates. On \([1/2,1]\) the integrand is \(O(\theta^{k+1})\); on \([0,1/2]\) substitute \(x=\theta^2 y\) and use integrability of \(y^{k/2-1}(1+y)^{-(k+1)/2}\) on the positive half-line. For the second, \(F(0)=1\) and the band \(|u_n|\le c\theta\) has probability comparable to \(\theta\).

## 3. Convexity and volume reversal

Set \(a=\theta^{k-1}\log(1/\theta)\) and define the radial function by
\[
                  \rho(u)^{n-1}=1-a f(u).
 \tag{6}
\]
This function is positive, even and analytic. Since all fixed derivatives of \(F\) are bounded on the line, \(\|f\|_{C^{k-2,\alpha}}=O(\theta^{-(k-2+\alpha)})\) by the chain rule and interpolation of consecutive derivative bounds. Thus \(\rho\to1\) in this norm, in particular in \(C^2\). The body is convex with positive curvature for small \(\theta\): the homogeneous gauge \(|x|/\rho(x/|x|)\) has Hessian positive on \(x^\perp\) by \(C^2\) closeness on the unit sphere, and zero radial row by homogeneity, giving convexity on lines avoiding zero and hence everywhere by continuity. The positive tangent Hessian gives positive second fundamental form. The dependence on \(u_n\) gives revolution symmetry.

For \(k\le j\le n-1\), the ratio of a \(j\)-section volume to that of the ball is the spherical average in its plane of \((1-af)^{j/(n-1)}\). This is strictly less than one by concavity and (4). But for \(p=n/(n-1)>1\) the ratio of full volumes satisfies
\[
 \mathbb E (1-af)^p
      \ \ge\ 1-pa\,\mathbb E f + c_n a^2\,\mathbb E f^2
      \ \ge\ 1-C'_{n,k}a\theta^k+c'_{n,k}a^2\theta >1 .
\]
The first inequality uses \(|af|\le1/2\) for small \(\theta\), and the last uses \(a\theta/\theta^k=\log(1/\theta)\to\infty\). This proves Theorem 1.

## 4. Radial measures and all dilation factors

Take \(k=4\), \(K\) as above, \(K'=RK\), \(L'=RB^n\). For every \(t>0\) and all indicated sections, the set \(tK'\cap E\) has strictly less volume than the centered ball \(tL'\cap E\) in its plane. Its integral under any positive nonincreasing radial weight is therefore strictly smaller: compare the two set differences using the boundary weight \(g(tR)\). For the full measures,
\[
 R^{-n}\left(\int_{RK}g(|x|)\,dx_n-\int_{RB^n}g(|x|)\,dx_n\right)
          \longrightarrow g(0)(|K|_n-|B^n|_n)>0
                     \qquad(R\downarrow0).
\]
This proves (2) for all sufficiently small \(R\) with \(K\) fixed.

For the extra Gaussian statement fix \(0<R<1\) first. In polar coordinates the full Gaussian mass, up to a common positive factor, is the spherical average of \(H(1-af)\), where
\[
 H(v)=\int_0^{R v^{1/(n-1)}} e^{-r^2/2}r^{n-1}\,dr.
\]
Here \(H'(v)=R^n v^{1/(n-1)}e^{-R^2 v^{2/(n-1)}/2}/(n-1)\), so \(H''(1)=H'(1)(1-R^2)/(n-1)>0\). The same two-term estimate as in §3 gives strict reversal for sufficiently small \(\theta\). Gaussian normalization constants in each dimension do not affect the comparisons.
