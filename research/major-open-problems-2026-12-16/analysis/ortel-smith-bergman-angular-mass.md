# The Ortel–Smith angular mass conjecture for the Bergman space

## 1. The statement

Write \(A^1=\{f\in\operatorname{Hol}(\mathbb D):\int_{\mathbb D}|f|\,dA<\infty\}\), with ordinary area measure, and let \(\Sigma_\epsilon=\{w\ne0:|\arg w|<\epsilon\}\), with principal arguments. For every \(\epsilon>0\) there is \(c_\epsilon>0\) such that
\[
 \int_{f^{-1}(\Sigma_\epsilon)}|f|\,dA\ \ge\
 c_\epsilon\int_{\mathbb D}|f|\,dA
 \qquad(f\in A^1,\ f(0)=0).
 \tag{1}
\]
For nonzero \(f\), the strict form in the source follows by using a smaller constant. In fact \(\int |f|\le C_\epsilon (|f(0)|+\int_{f^{-1}(\Sigma_\epsilon)}|f|)\) without the zero normalization.

[Ortel–Smith, *The Argument of an Extremal Dilatation*, Proc. AMS 104 (1988), printed p. 499, after Corollary 2](https://math.hawaii.edu/~wayne/mathpapers/arg_dilat.pdf#page=3) conjectured that the restriction on the angular range of an extremal dilatation in their Theorem 1 could be relaxed to every proper angular sector. [Marshall–Smith, *The angular distribution of mass by Bergman functions*, Rev. Mat. Iberoam. 15 (1999), Theorem 1.1 and printed pp. 94–96](https://ems.press/content/serial-article-files/37950?nt=1#page=2) establish (1) for univalent \(f\), explain the original large-sector results of Ortel–Smith and Huang, and prove the equivalence of the full (1) with the 1988 conjecture. Thus the latter also follows, with the same extremal-dilatation setup and the same analytic exceptional form as in their equivalence. [Smith's problem in Oberwolfach Report 36/2005, printed p. 2084](https://ems.press/content/serial-article-files/46010?nt=1#page=42) presents exactly (1) for all \(A^1\), and [Pérez-González–Ramos Fernández (2009), printed p. 234](https://doi.org/10.1017/S1446788708000517) explicitly restates removal of univalence as open. Targeted subsequent literature and repository searches located no full result.

For the proof it suffices to fix \(0<\epsilon<\pi/2\). Choose
\[
 \frac12 < p < \frac{\pi}{2(\pi-\epsilon)},\qquad q=1/p\in(1,2).
\]

## 2. A bounded-overlap local estimate

For integer \(K\ge4\) regard the following rectangles as subsets of the complex \(x+iy\) plane:
\[
 Q_K=(1/(2K),4)\times(-5/2,5/2),\quad
 B_K=[1/K,2/K]\times[-1/2,1/2],\quad
 P=[1,2]\times[-1/2,1/2].
\]
For a holomorphic function \(F\) on \(Q_K\), all masses in this section use ordinary \(dx\,dy\). We first show that, if \(F\) omits \(\Sigma_\epsilon\) throughout \(Q_K\), then
\[
 \int_P |F|\ \ge\ b_\epsilon K^{\,2-q}\int_{B_K}|F|,
 \tag{2}
\]
with \(b_\epsilon>0\) independent of \(K,F\). The identically zero case is trivial. Otherwise \(F\) has no zeros by the open mapping theorem (with nonzero constants evident). Since \(|\arg(-F)|\le\pi-\epsilon\), the principal power gives a positive harmonic function
\[
 u=\operatorname{Re}((-F)^p),\qquad
 \cos(p(\pi-\epsilon))\,|F|^p\le u\le |F|^p .
\]

Split \([-1/2,1/2]\) into \(K\) intervals \(J_i\) of length \(1/K\), with centers \(y_i\), and put \(x_0=3/(2K)\), \(u_i=u(x_0+iy_i)\). Uniform Harnack on the disk of radius \(9/(10K)\) about each center shows \(u\asymp u_i\) throughout \([1/K,2/K]\times J_i\), whose points are within \(\sqrt2/(2K)\) of that center. The disks lie in \(Q_K\). In particular
\[
 \int_{B_K}|F|\ \le C_\epsilon K^{-2}\sum_{i=1}^K u_i^q .
 \tag{3}
\]
For every \(w\in P\), the harmonic measure in \((x_0,3)\times(-2,2)\) on its left side has a density bounded below by a universal positive constant for \(y'\in[-1/2,1/2]\), uniformly in \(K\). For a direct proof, use independent Brownian coordinates. The first coordinate, started in \([1,2]\), has uniformly positive probability to hit \(x_0\) before 3 at a time in \([1,2]\): its increment can stay in a tube of radius \(1/4\) about the path that is zero up to time 1 and decreases linearly to \(-3\) at time 2. There is positive probability for this fixed tube event. For each \(t\in[1,2]\) and each start and end in \([-1/2,1/2]\), the transition density of the second coordinate killed outside \((-2,2)\) is bounded below: condition the usual Gaussian transition density on a Brownian bridge, and retain bridges whose standard rescaled fluctuation has supremum less than 1. The straight interpolation plus this fluctuation stays in \((-2,2)\), since \(1/2+\sqrt2<2\). Independence gives the asserted harmonic-measure lower bound. The rectangle closure is compact in \(Q_K\), so harmonic representation applies to \(u\), and all other sides can be discarded by positivity. Combined with Harnack along the left-side \(J_i\), it gives
\[
 u(w)\ge b K^{-1}\sum_{i=1}^K u_i,\qquad w\in P.
\]
Because \(|F|\ge u^q\) and \((\sum_i u_i)^q\ge\sum_i u_i^q\), integration over \(P\) and (3) prove (2).

For every fixed \(K,L<\infty\) there is \(\eta=\eta(\epsilon,K,L)>0\) for which
\[
 \begin{gathered}
 \int_{Q_K}|F|\le L\int_{B_K}|F|,\qquad
 \int_{Q_K\cap F^{-1}(\Sigma_\epsilon)}|F|
       \le \eta\int_{B_K}|F|\\[-1mm]
 \Longrightarrow\quad
 \int_P|F|\ge\tfrac12 b_\epsilon K^{\,2-q}\int_{B_K}|F|.
 \end{gathered}
 \tag{4}
\]
Indeed, if false, divide each counterexample by its positive bottom mass, which preserves the angular sector. This gives bottom mass 1, total \(Q_K\) mass at most \(L\), sector mass tending to zero, and \(\int_P|F|<\tfrac12 b_\epsilon K^{2-q}\). The submean inequality yields local boundedness on \(Q_K\) and Montel gives a locally uniformly convergent subsequence. Both \(B_K\) and \(P\) are compactly contained in \(Q_K\), so their masses converge. If the limit had a value in the open sector, an entire sufficiently small closed disk about that point would remain in the sector, and have a uniform positive modulus, for large sequence indices. This contradicts the sector mass tending to zero. The nonzero limit therefore satisfies (2), another contradiction. No estimate uniform in growing \(K\) or \(L\) is needed for \(\eta\).

## 3. Sum over boundary rows

Use cylindrical coordinates \(z=e^{-(x+iy)}\), \(x>0\), \(y\in\mathbb R/2\pi\mathbb Z\). Put \(g(x+iy)=f(e^{-(x+iy)})\). Then \(g\) is holomorphic and periodic, and \(dA(z)=e^{-2x}dx\,dy\). Choose \(h_n=2\pi\,2^{-n}\), \(n\ge n_0\), with \(a=h_{n_0}\) and \(4a\le1\). At each \(n\), divide the \(y\)-circle into intervals \(I\) of length \(h_n\), centers \(y_I\). Translate and dilate the three boxes of §2 by the map \(w\mapsto h_n w+iy_I\). Their top, bottom and enlarged masses will refer to \(g\) on these boxes using \(dx\,dy\); write \(M_P,M_B,M_Q\) for the masses and \(M_\Sigma\) for the enlarged sector mass. The local function \(w\mapsto g(h_n w+iy_I)\) is holomorphic on \(Q_K\). Positivity and (4), with the common scale factor \(h_n^2\), give in all cases
\[
 M_B\ \le\ L^{-1}M_Q+\eta^{-1}M_\Sigma
                  +2b_\epsilon^{-1}K^{-(2-q)}M_P .
 \tag{5}
\]
Indeed, if one of the hypotheses in (4) fails, its corresponding term already bounds \(M_B\); if both hold, use the top term.

Ignoring boundaries of area zero, all top boxes partition the cylindrical region \(0<x<2a\), and all bottom boxes partition \(0<x<2a/K\). Every enlarged box is inside \(0<x<4a\). A point lies in at most six enlarged boxes at each depth level, since their angular spans have length \(5h_n\) and centers are \(h_n\)-spaced modulo \(2\pi\). An enlarged box can contain it only if \(x/4<h_n<2Kx\), allowing at most \(2+\lceil\log_2(8K)\rceil\) levels. Thus the overlap is at most \(D_K=6(2+\lceil\log_2(8K)\rceil)\), including across the periodic seam. In the whole strip \(0<x<4a\), cylinder integrals are bounded above by \(e^2\) times the corresponding disk area integrals. The same comparison applies to the sector preimage because it tracks the value of \(g\), not the argument of the domain coordinate. The disk area on the bottom strip is bounded above by its cylindrical mass.

First choose \(K\) large enough that \(2e^2 b_\epsilon^{-1}K^{-(2-q)}\le1/4\), then choose \(L\) large enough that \(e^2D_K/L\le1/4\), and finally use the fixed \(\eta\) supplied by (4). Summing (5) proves
\[
 \int_{|z|>e^{-2a/K}} |f|\,dA
 \ \le\ \tfrac12\int_{\mathbb D}|f|\,dA
       +C_\epsilon\int_{f^{-1}(\Sigma_\epsilon)}|f|\,dA .
 \tag{6}
\]

If the claimed stronger inequality in §1 were false, there would be \(\|f_j\|_1=1\) with \(|f_j(0)|\to0\) and sector mass tending to zero. The submean inequality and Montel yield a locally uniform limit along a subsequence. As in (4), it omits the open sector. Its value at the origin is zero, so the open mapping theorem makes the limit identically zero. Its absolute mass on the fixed compact disk \(|z|\le e^{-2a/K}\) therefore tends to zero, whereas (6) forces that mass to have lower limit at least \(1/2\). This proves the stronger inequality and (1).