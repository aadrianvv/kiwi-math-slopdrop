# Global circle minimization beyond p=4 in degree one

Research proof, 17 December 2026. The compactness and variable-exponent argument have been independently checked.

For \(p>1\), let
\[
E_p(u)=\iint_{\mathbb T^2}\frac{|u(z)-u(w)|^p}{|z-w|^2}\,|dz|\,|dw|
\]
with normalized arclength. The degree on the critical circle-valued class \(W^{1/p,p}\) is the standard extension of winding number through VMO.

**Theorem.** There exists \(\delta>0\) such that, for every \(4<p<4+\delta\), all degree-one minimizers of \(E_p\) exist and are exactly the disk automorphisms, with \(E_p\) equal to \(E_p(z)\). Degree minus one follows by conjugation. This is a genuine right-neighborhood of \(p=4\), not a claim for all \(4<p\le8\) or for degrees \(|d|\ge2\).

More explicitly the value is \(E_p(z)=2^{p-2}\Gamma((p-1)/2)/(\sqrt\pi\,\Gamma(p/2))\) under normalized arclength, by the elementary beta integral. In unnormalized arclength multiply it by \(4\pi^2\).

The exact global problem is Brezis' [Favorite Open Problems §5.4](https://ems.press/content/serial-article-files/40170), also in the Brezis–Mironescu [2021 book](https://doi.org/10.1007/978-1-0716-1512-6). Martino–Mazowiecka–Schikorra [arXiv:2606.15713](https://arxiv.org/abs/2606.15713), Theorem 1.3, state the all-degree global result through \(p=4\), and their [companion](https://arxiv.org/abs/2606.15644) gives identity instability for \(p>8\). The p=4 benchmark is also verified directly in §4 below to avoid any ambiguity between the inclusive theorem statement and the printed strict text in their abstract/later regularity proof. The new input is the elementary no-splitting argument in degree one using mean-zero Möbius normalization and the multiplicative Brezis–Lieb identity, combined with the uniform local gap from the local-threshold manuscript. Some exponent gain is obtained, not an explicit large \(\delta\). Targeted searches did not locate an earlier right-neighborhood classification.

## 1. The fixed-exponent compactness argument

We first prove the following directly, in a form useful even for nonminimizing maps. Let \(u_n:\mathbb T\to\mathbb T\) be degree one, of mean zero, and suppose \(E_4(u_n)\to E_4(z)\). Then after a subsequence \(u_n\) converges strongly in \(W^{1/4,4}\) to a rotation of \(z\).

By the bounded energy and compact embedding (or the fractional translation criterion) one can extract a subsequence with \(u_n\to u\) a.e. and in \(L^4\), where \(u\) is unimodular of mean zero and has finite \(E_4\). In particular \(E_4(u)>0\). Put \(v_n=\bar u\,u_n\). On the measure space \(\mathbb T^2\) with measure \(|z-w|^{-2}|dz||dw|\), the ordinary Brezis–Lieb lemma for the increments of \(u_n\) yields
\[
E_4(u_n)=E_4(u)+E_4(u_n-u)+o(1).
\]
Here the kernel measure, though infinite, is sigma-finite off the diagonal and the increments form the required bounded \(L^4\) sequence. The exact pointwise decomposition
\[
 (u_n-u)(z)-(u_n-u)(w)
   =u(z)\big(v_n(z)-v_n(w)\big)+(v_n(w)-1)(u(z)-u(w))
\]
shows that \(E_4(u_n-u)=E_4(v_n)+o(1)\). Indeed the second term converges to zero in the weighted \(L^4\) norm by dominated convergence against the fixed \(E_4(u)\) integrand, and the first term has the same norm as the increment of \(v_n\). Therefore
\[
 E_4(u_n)=E_4(u)+E_4(v_n)+o(1).                         \tag{1}
\]
Products of bounded critical Sobolev maps stay in the space and degrees add. For completeness, approximate the two factors strongly by smooth circle-valued maps, the standard density in this critical class (see Brezis–Mironescu Chapters 10 and 12; also the density used in §4 of [arXiv:2606.15713](https://arxiv.org/pdf/2606.15713)). Along an a.e. subsequence the products converge strongly as well: expand increments of the product into bounded coefficients times factor increments, apply boundedness to increments of the differences and dominated convergence to coefficient differences multiplying a fixed increment. Degree is continuous in the critical Sobolev norm by the embedding into BMO and the Brezis–Nirenberg VMO degree. The product identity for winding numbers passes to the limit. In particular \(\deg v_n=1-\deg u\).

The p=4 bound gives \(E_4(v_n)\ge |1-\deg u|E_4(z)\). Since \(E_4(u)>0\), (1) forces \(\deg u=1\). The same bound on \(u\) forces equality and \(E_4(v_n)\to0\), hence strong convergence by (1). The p=4 equality classification makes \(u\) a disk automorphism. Its circle mean is its value at \(0\), so mean zero reduces it to a rotation.

## 2. A uniformly regular, normalized sequence of supercritical minimizers

Mazowiecka–Schikorra [arXiv:2308.14620](https://arxiv.org/abs/2308.14620), Corollary 1.5, gives attainment of the degree-one class for \(s=1/p\) in a neighborhood of \(1/4\). Indeed, at \(s=1/4\), the p=4 bound and the identity show that degree one is a least-energy nonzero homotopy class. Let \(u_n\) be any degree-one minimizers with \(p_n>4,\ p_n\to4\). Each is continuous by the usual local regularity (e.g. critical \(t=s\) in [Mazowiecka–Schikorra, arXiv:2006.07138](https://arxiv.org/abs/2006.07138), Theorem 3.1; the local smallness condition always holds after shrinking for an individual finite-energy map). The harmonic extension of \(u_n\) has a zero in the disk, for otherwise it extends the boundary winding map continuously into the punctured plane. Precompose by a disk automorphism sending 0 to a zero of that extension. This preserves energy and degree, and conformal naturality of harmonic extension gives exactly mean zero. We continue to write \(u_n\) for these normalized minimizers.

The upper bound \(E_{p_n}(u_n)\le E_{p_n}(z)\) is uniform. Theorem 4.1 in [arXiv:2308.14620](https://arxiv.org/pdf/2308.14620) gives uniformly bounded seminorm in \(W^{\Theta s_n,1/(\Theta s_n)}\), where \(s_n=1/p_n\) stays in a fixed compact subinterval of \((0,1)\) near \(1/4\), and \(\Theta>1\) is independent of \(n\). Choose \(s_*>1/4\) below \(\Theta s_n\) for all large \(n\), and \(q_*=1/s_*<4\). Then \(E_{q_*}(u_n)\) is uniformly bounded: at the critical scaling the kernel is the same \(|z-w|^{-2}\), and for \(|u_n(z)-u_n(w)|\le2\) one may increase the exponent \(1/(\Theta s_n)\) to \(q_*\) with uniformly bounded loss. For \(a\in[0,2]\) and \(p\) sufficiently near 4,
\[
 |a^{p}-a^4|\le C|p-4|a^{q_*}
\]
by bounding \(a^{t-q_*}|\log a|\) uniformly for \(t\) near 4. This yields \(E_4(u_n)-E_{p_n}(u_n)=o(1)\), and comparison to \(z\) and the p=4 lower bound give \(E_4(u_n)\to E_4(z)\). This step is also the fixed-output version of [arXiv:2308.14620](https://arxiv.org/pdf/2308.14620), Proposition 2.5. By §1, after a subsequence \(u_n\to u(z)=e^{i\theta}z\) strongly in \(W^{1/4,4}\).

Upgrade to uniform convergence using the epsilon-regularity of minimizers uniformly for \(s_n\) in a compact interval near \(1/4\), as stated and used in [arXiv:2606.15644](https://arxiv.org/pdf/2606.15644), Theorem 4.3, with its fixed ball radius and bounded-total-energy inputs. Each \(u_n\) is a global minimizer in its homotopy class, so is locally minimizing for homotopy-preserving comparisons supported on an arc; small phase variations in particular preserve degree. This is the homotopy-local hypothesis in the underlying regularity result. The input smallness on every fixed-radius arc follows directly from the strong convergence: \(u\) is a fixed smooth map, \(|\Delta(u_n-u)|\le4\), and
\[
\iint_{\mathbb T^2}\frac{|\Delta(u_n-u)|^{p_n}}{|z-w|^2}
\le 4^{p_n-4} E_4(u_n-u)\longrightarrow0.
\]
Use the triangle inequality for the local seminorm; the \(W^{s_n,p_n}\) seminorm of the fixed smooth limit tends uniformly in the center and in this compact exponent range to zero as the arc radius shrinks. The normalized sequence is then equi-Hölder by Theorem 4.3, and its \(L^4\) convergence identifies the uniform limit. One minor typographical issue in the preprint's statement is that it writes the output constant also in the total-energy hypothesis while introducing a separate unused bounded-energy parameter; the proof of its Theorem 4.1 explicitly applies it with any fixed total-energy bound followed by the corresponding uniform output constant. The cited Theorem 3.1 in [arXiv:2006.07138](https://arxiv.org/pdf/2006.07138) is the underlying small-arc regularity.

## 3. Finish with the uniform quadratic near p=4

The local-threshold proof provides a degree-one \(L^\infty\)-local strict inequality uniformly for \(p\) in a sufficiently small compact interval about 4. Here are the uniformity details independently. The phase Hessian at \(z\) (normalized as in that manuscript) is
\[
\iint \frac{F_p''(t-s)}{2-2\cos(t-s)}(h(t)-h(s))^2\,\frac{dt\,ds}{(2\pi)^2},
\qquad F_p(t)=(2-2\cos t)^{p/2}.
\]
It vanishes on \(1,\cos t,\sin t\), while at \(p=4\) its value is \(8\sum_{|n|\ge2}|\widehat h(n)|^2\): indeed \(F_4''/g=4+8\cos t\), so all these modes give the same coefficient. The kernels \(F_p''/g\) converge in \(L^1\) to \(F_4''/g\) as \(p\to4\) by dominated convergence for \(p\) in a compact interval inside \((3,\infty)\). Therefore the \(L^2\) gap off these three directions is uniform. The one-sided nonlinear Hessian loss estimate from the local-threshold proof is uniform there as well: with a uniformly \(\epsilon\)-small phase perturbation, the kernel loss is bounded by \(C\rho^{p-4}\) for angular distance \(\rho\le\epsilon\) and by \(C\epsilon\rho^{p-5}\) for \(\rho\ge\epsilon\); their \(L^1\) norms tend uniformly to zero. This uses only the positivity of \(F_p''\) near zero and the local derivative bounds there. Modulate by a nearby disk automorphism and target rotation to make the real phase orthogonal to the three tangent modes, and use Taylor's formula with integral remainder. Passing from smooth phases to merely bounded finite-energy phases by mollification gives the same squared \(L^2\) gap. This proves the claimed uniform local inequality with equality only at nearby degree-one Blaschke products.

If the globalization theorem failed arbitrarily close above p=4, existence in §2 would supply \(p_n\downarrow4\) and non-Blaschke minimizers. Normalize them as in §2; they are uniformly close to a rotation of \(z\). By the uniform local inequality they must be automorphisms, contradiction. Conversely automorphisms have the same energy as \(z\) by conformal invariance. This proves the theorem.

## 4. Independent algebraic verification of the inclusive p=4 benchmark

This section is optional if the inclusive statement of Theorem 1.3 in [arXiv:2606.15713](https://arxiv.org/abs/2606.15713) is taken as given. It also avoids ever assuming a critical p=4 minimizer belongs to \(H^{1/2}\).

For smooth unimodular \(u\) of nonnegative degree \(d\), use \(E_4(u)=4E_2(u)-E_2(u^2)=2d+2(4D(u)-D(u^2))\), where \(D(u)=\sum_{n<0}|n||\widehat u(n)|^2\). The first equality is the elementary scalar chord identity, and \(E_2(u)=d+2D(u)\) is the degree Fourier formula. Let \(U=M_u\) be the unitary multiplication operator on bilateral \(L^2\), split by the Hardy projection \(P\) and its complement \(Q\), with blocks
\[
 U=\begin{pmatrix}A&B\\ T&C\end{pmatrix}.
\]
Here \(D(u)=\|T\|_{\mathrm{HS}}^2\) by summing negative matrix diagonals, and \(D(u^2)=\|CT+TA\|_{\mathrm{HS}}^2\). Unitarity gives \(\|CT\|_{\mathrm{HS}}^2=\|T\|_{\mathrm{HS}}^2-\|BT\|_{\mathrm{HS}}^2\) and \(\|TA\|_{\mathrm{HS}}^2=\|T\|_{\mathrm{HS}}^2-\|TB\|_{\mathrm{HS}}^2\). Consequently
\[
 4D(u)-D(u^2)=\|CT-TA\|_{\mathrm{HS}}^2
                 +2\|BT\|_{\mathrm{HS}}^2+2\|TB\|_{\mathrm{HS}}^2\ge0.       \tag{2}
\]
This passes as a lower bound to rough maps by smooth density and degree stability, with the negative-degree case obtained by conjugation.

For equality, smooth circle maps converging strongly in \(W^{1/4,4}\) to \(u\) have (2) tending to zero. Along an a.e. subsequence their multiplication operators converge strongly, uniformly bounded, hence every finite block product does too. Therefore \(CT=TA\) and \(BT=0\) for the blocks of \(u\), whether or not its \(T\) is Hilbert–Schmidt. In particular \(BC^jT=BTA^j=0\) for every \(j\ge0\), so \(C\) is isometric on each vector in the range of \(C^jT\) by unitarity. A block induction gives
\[
 U^m P=\binom {A^m}{m C^{m-1}T}.
\]
Indeed the upper term acquires the zero \(m BC^{m-1}T\) and the lower term uses \(TA^m=C^mT\). The lower term has norm \(m\|T\|\) while \(U^m P\) has norm 1, hence \(T=0\). This forces \(u\) to have no negative Fourier coefficients (apply \(T\) to 1). A p=4 equality map is a degree-class minimizer and hence continuous by [arXiv:2006.07138](https://arxiv.org/abs/2006.07138), Theorem 3.1, applied with small arcs. It is consequently the boundary of an analytic map continuous on the closed disk with unimodular boundary. Its zeros are finite counting multiplicities, and dividing them out by the corresponding finite Blaschke product leaves a zero-free analytic function of modulus one on the boundary, constant by maximum modulus on it and its reciprocal. Thus it is a finite Blaschke product. The p=4 minimum value is \(2|d|\), which these products attain by the elementary energy identity and analytic Fourier support.
