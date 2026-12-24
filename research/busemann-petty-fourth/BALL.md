# A Euclidean ball in the Busemann–Petty comparison and a negative answer to Milman's Gaussian dilation question

Research draft. Proposed proof, pending independent review.

## 1. Results

Write \(B^n\) for the Euclidean unit ball. All planes below are linear. Averages on spheres and Grassmannians are probability averages.

**Theorem 1.** Fix \(4\le k<n\). There are origin-symmetric analytic convex bodies of revolution \(K\subset\mathbb R^n\), with strictly positive curvature and radial functions arbitrarily close to one in \(C^{k-2,\alpha}\) for any fixed \(0<\alpha<1\), such that
\[
     |K|_n>|B^n|_n,\qquad
     |K\cap E|_j<|B^n\cap E|_j
                   \quad (k\le j<n,\ E\in G_{n,j}).
 \tag{1}
\]
In particular, taking \(k=4\) gives simultaneous strict inequalities in every section dimension from four to \(n-1\), with the **larger sections belonging to a ball**.

**Theorem 2.** For every \(n\ge5\) and every continuous positive nonincreasing radial density \(g(|x|)\) there are origin-symmetric convex bodies \(K',L'\), with \(L'\) a ball, such that
\[
 \int_{tK'\cap E} g(|x|)\,dx_j <
 \int_{tL'\cap E} g(|x|)\,dx_j
 \quad (4\le j<n,\ E\in G_{n,j},\ t>0),
 \qquad
 \int_{K'} g(|x|)\,dx_n >
 \int_{L'} g(|x|)\,dx_n .
 \tag{2}
\]
Here \(dx_j\) is ordinary \(j\)-dimensional volume on \(E\). For \(g(r)=e^{-r^2/2}\) one can prescribe **any** ball \(L'=RB^n\) with \(0<R<1\).

Thus the Gaussian all-dilates hyperplane question of V. Milman has a negative answer also in dimensions **five and six**. With the known results this completes its dimension split (positive through four, negative from five). It also gives the negative answer for every strictly decreasing, rotationally invariant log-concave density in the same dimensions, not just for a specially selected log-concave measure.

### Context and scope

* [Busemann–Petty (1956), Problem 4, p. 90](https://journals.msp.org/mscand/article/download/2869/2868/2900) asks which body minimizes the maximum central hyperplane-section volume at fixed volume. By scaling, (1) excludes balls even as local minimizers in every \(n\ge5\) in the \(C^2\) topology. The corresponding positive result through dimension four follows from section comparison; see [Zhang, Theorem 5 and Corollary 6, p. 541](https://arxiv.org/pdf/math/9903205#page=7), also for the earlier cube and cylinder examples. We do not determine the unrestricted minimizer.
* [Bourgain](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/BOURGAIN/1990-1995/M_90_13/M_90_13_web.pdf) obtained near-ball counterexamples for \(n\ge7\). [Papadimitrakis, §1](https://fourier.math.uoc.gr/~papadim/Busemann-Petty.pdf) uses a nonball comparison target for the ordinary problem in dimensions five and six. [Bourgain–Zhang, pp. 66–67, Theorem 1.3](https://library.slmath.org/books/Book34/files/bourzhang.pdf#page=3) already state simultaneous negative comparison in section dimensions \(4,\ldots,n-1\) using two bodies of revolution. Here the comparison target is exactly the Euclidean ball and both bodies can be taken arbitrarily close to it. We make no negative claim for section dimensions two or three; see the [2026 Lin–Liu–Xiong preprint](https://arxiv.org/abs/2608.05621v2) on those affirmative cases and its discussion of the history of the negative comparison.
* [Zvavitch, §2, Theorem 1](https://www.math.kent.edu/~zvavitch/zvavitch_sections_translations_dilates.pdf#page=4) proves the Gaussian dilation counterexample from dimension seven and gives the transfer from a ball-target example. [Lafi–Zvavitch, pp. 2–3, Question 3 and discussion](https://arxiv.org/pdf/2403.15682#page=2) distinguish Gaussian and rotationally invariant log-concave densities from more general log-concave counterexamples already valid from dimension five. See also [Oberwolfach Report 58/2024, p. 3335, first open problem](https://publikationen.bibliothek.kit.edu/1000185268/167410491#page=35), explicitly suggesting a ball target. The new input here is the volume construction, not the general transfer principle. The affirmative result when the body with the **smaller** sections is the ball is a different statement.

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
