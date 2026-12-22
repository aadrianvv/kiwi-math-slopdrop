# Bownik–Londner Open Problem 1: nowhere dense is too strong, empty interior is not

Fix any irrational \(\alpha\) and any interval \(I=[a,b)\) on \(\mathbb T=\mathbb R/\mathbb Z\) with \(0<|I|<1\), and put \(\Lambda_I=\{n\in\mathbb Z:n\alpha\in I\pmod1\}\). For every \(\varepsilon>0\) there is a Borel \(S\subset\mathbb T\) of measure \(>1-\varepsilon\) such that **both** \(S\) and its complement have positive measure in every nonempty open arc, yet \(E(\Lambda_I)=\{e^{2\pi i n x}:n\in\Lambda_I\}\) is a Riesz sequence in \(L^2(S)\). On the other hand, this same frequency set cannot be a Riesz sequence on a positive-measure \(S\) whose essential closed support is nowhere dense.

**Original and prior.** [Bownik–Londner, *On syndetic Riesz sequences*, Open Problem 1, printed p. 14](https://pages.uoregon.edu/mbownik/preprints/syndetic.pdf#page=15) (preprint 2018, journal 2019) ask whether one can take a set \(S\) with empty interior for the specified simple quasicrystal. No essential-interior convention is stated there. The stronger positive claim above rules out a null-set artifact: no representative of \(S\) modulo null sets contains an interval. Their Lemma 4.4 credits model-set sampling/interpolation duality for finite multiband windows; Theorem 4.5 covers open \(S\). Neither applies directly to these \(S\), which contain no open set modulo null sets. The proof uses an averaged version of that duality, with all measurable \(S\), uniform bounds, and an exact recovery of the original half-open window. The separate genuinely nowhere-dense interpretation is negative, not a second answer to count.

## 1. Exact rotation duality

Use probability Lebesgue measure on \(\mathbb T\). Let \(C_S\) denote the projection on \(\ell^2(\mathbb Z)\) conjugate by Fourier series to multiplication by \(1_S\), with matrix entries \(\widehat{1_S}(n-m)\). Write \(P_s\) for the coordinate projection onto \(\Lambda_s=\{n:s+n\alpha\in I\}\). A lower Riesz bound \(c>0\) for \(E(\Lambda_s)\) on \(S\) is exactly \(P_s C_S P_s\ge cP_s\); the upper bound one is automatic.

If this holds at \(s=0\), it holds with the same bound at \(s=k\alpha\) by integer index shifts, and hence at every \(s\) for which \(s+n\alpha\) never hits either endpoint, by density of the rotation and stabilization of every finite collection of coordinates. These \(s\) have full measure. Conversely, if it holds a.e. \(s\), then for each finitely supported vector supported on \(\Lambda_0\) take good phases \(s\to0\) from the positive side. All its accepted coordinates stay accepted by the half-open convention, including a possible point at the left endpoint. Thus the same inequality holds at \(s=0\).

On \(L^2(\mathbb T_s;\ell^2(\mathbb Z_n))\) this gives a single inequality \(PQP\ge cP\), where \(P\) acts by \(P_s\) and \(Q\) by \(C_S\). Make the measure-preserving change \(r=s+n\alpha\), and Fourier transform in \(n\) with series \(\sum_n f(r,n)e^{2\pi i nt}\). Under these changes \(P\) becomes multiplication by \(1_I(r)\). For a trigonometric-polynomial multiplier \(h\) in place of \(1_S\), \(Q\) becomes
\[
  F(r,t)\longmapsto
     \sum_k\widehat h(k)e^{2\pi i k t}F(r-k\alpha,t).
\]
Fourier transform in \(r\), using coefficients with \(e^{-2\pi i jr}\). Then \(P\) is the fixed projection onto the Fourier coefficient vectors of \(L^2(I)\) and \(Q\) multiplies coordinate \(j\) by \(h(t-j\alpha)\). The same is true for \(h=1_S\) by taking Fejér means, bounded by one and convergent a.e., so the multiplication operators and their conjugates converge strongly.

Consequently the original lower Riesz bound \(c\) is equivalent to the following uniform reciprocal frame bound for a.e. \(t\):
\[
 \sum_{\{j:\ t-j\alpha\in S\}}|\widehat f(j)|^2
       \ \ge c\|f\|_{L^2(I)}^2
       \qquad(f\in L^2(I)).
 \tag{1}
\]
To pass from the direct-integral inequality to a common full-measure set of \(t\), test sections equal to a fixed vector on a measurable set and zero elsewhere, first for a countable dense set of vectors in \(L^2(I)\), then by continuity. Conversely integrate (1) on sections. Frequencies are integers, so Parseval supplies the upper frame bound one.

## 2. Positive example with no interval even modulo null sets

Take a smooth nonnegative \(w\) on the circle such that \(w\ge1_I\) and \(\int w<1\); a smooth majorant supported on a slightly enlarged proper arc suffices. Choose \(N\ge1\) so large that
\[
   \theta:=\widehat w(0)+\sum_{|k|>N}|\widehat w(k)|<1.
   \tag{2}
\]
Any frequency set \(H\subset\mathbb Z\) with distinct gaps greater than \(N\) has Bessel bound \(\theta\) on \(L^2(I)\). In fact for a finite sum of exponentials on \(H\), bound its \(L^2(I)\) norm squared by the integral of the squared sum against \(w\), and apply the absolute row-sum bound (2) to the Gram matrix. By taking the adjoint, \(\sum_{j\in H}|\widehat f(j)|^2\le\theta\|f\|_2^2\) for all \(f\in L^2(I)\).

Enumerate a countable base of nonempty open arcs \(J_1,J_2,\ldots\). Inside \(J_i\), choose a compact nowhere-dense set \(K_i\) of positive measure less than \(\varepsilon 2^{-i-1}\), disjoint from every \(K_\ell+k\alpha\) for \(\ell<i,\ |k|\le N\). This is possible in a small open subarc because a finite union of those compact sets is nowhere dense. Choose the subarc short enough to be disjoint from its own translates by \(k\alpha\) for \(1\le |k|\le N\), using irrationality and the finite set of shifts. With \(F=\bigcup_iK_i\) we get
\[
     F\cap(F+k\alpha)=\varnothing\quad(1\le |k|\le N),\qquad 0<|F|<\varepsilon.
\]
Also \(F\) has positive measure in every open arc. Set \(S=\mathbb T\setminus F\). The translate \(F+\alpha\) is contained in \(S\), so \(S\) has the same positive-measure-in-every-arc property.

For every phase \(t\), the missing frequencies \(H_t=\{j:t-j\alpha\in F\}\) have gaps greater than \(N\). By Parseval and (2) the retained frequencies in (1) therefore have lower frame bound \(1-\theta>0\), uniform even in all \(t\). Exact duality gives a lower Riesz bound \(1-\theta\) for the specific unshifted frequency set in the problem.

## 3. Negative for nowhere-dense essential support

If \(S\) is contained modulo null sets in a closed nowhere-dense \(E\), replace \(S\) by a representative inside \(E\), which leaves the Riesz question unchanged. For any \(R\), there is an open nonempty set of phases \(t\) outside the finite union \(\bigcup_{|j|\le R}(E+j\alpha)\). Pick a phase there from the full-measure set for (1). Its reciprocal cut contains no frequency with \(|j|\le R\). For any fixed nonzero \(f\in L^2(I)\), the left side in (1) is then bounded by the Fourier-square tail \(\sum_{|j|>R}|\widehat f(j)|^2\), which tends to zero. This contradicts the uniform lower bound. The obstruction concerns essential closed support, not merely absence of intervals modulo null sets.