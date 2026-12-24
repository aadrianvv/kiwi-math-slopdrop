# Korenblum domination: the complete mixed-norm exponent diagram

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. In particular this treats both missing regions \(1\le q<p\) and \(0<p<1\le q\) of the standard mixed-norm problem.

Let \(\nu\ne0\) be a finite positive Borel measure on \([0,1)\) with no atom at 0. For \(0<p,q<\infty\) and \(f\) holomorphic on the disk, put
\[
 M_p(r,f)=\left(\int_{-\pi}^{\pi}|f(re^{it})|^p\frac{dt}{2\pi}\right)^{1/p},
 \qquad \|f\|_{p,q;\nu}^q=\int M_p(r,f)^q\,d\nu(r).
\]
Say that domination holds at radius \(c\in(0,1)\) if \(|f|\le|g|\) throughout \(c\le|z|<1\) implies \(\|f\|_{p,q;\nu}\le\|g\|_{p,q;\nu}\) for all holomorphic \(f,g\) of finite norm.

**Theorem.** Domination holds at some positive radius if and only if either
\[
 p\ge1,\quad q\ge1,\qquad\text{or}\qquad
 \nu([0,r))=0\text{ for some }r>0 .
\]
In the first case one radius works simultaneously for all \(p,q\ge1\) for a fixed \(\nu\). In the second case any radius up to the hole works trivially. When domination fails, polynomial pairs suffice at every radius. In particular, for the standard mixed-norm space
\[
 \|f\|_{H^{p,q,\alpha}}^q
   =\int_0^1 M_p(r,f)^q\,2qr(1-r^2)^{\alpha q-1}\,dr,\quad \alpha>0,
\]
it holds precisely for \(p,q\ge1\). The standard measure has no hole. The [origin-atom companion](korenblum-mixed-norm-origin-atoms.md) handles the case excluded here; no \(q=\infty\) assertion is needed.

**Prior.** [Karapetrović, Korenblum maximum principle in mixed norm spaces, Arch. Math. 118 (2022), 497–507](https://doi.org/10.1007/s00013-022-01723-3) proves domination for \(1\le p\le q<\infty\) and failure for \(0<q<1\), as stated in the published abstract and summarized in [Vukotić's 2025 seminar slides, “More general spaces”](https://matematicas.uam.es/~dragan.vukotic/respub/2025-02-seminar-UAM.pdf#page=24). [Efraimidis–Llinares–Vukotić (2024/25)](https://doi.org/10.1007/s40315-024-00543-6) treat arbitrary integrable radial weights on the diagonal \(p=q\), proving positive domination when \(p=q\ge1\), and failure for \(p=q<1\) under \(\liminf w>0\). The qualitative completion on the diagonal follows also from our separate short fixed-radius/large-degree argument. The present new regions are \(1\le q<p\) and \(0<p<1\le q\); its positive argument is a norm-level use of the classical Hayman–Hinkkanen/Schuster annular ratio method, and its negative argument in \(0<p<1\le q\) uses a shifted high-power zero and uses the perturbation phase only as an averaging device. No claim about the exact classical \(A^2\) radius is made.

## 1. The positive quadrant, uniformly in both exponents

Choose a compact interval \(I=[a,b]\subset(0,1)\) with \(\nu(I)>0\). Let \(c<a/2\) (to be decreased). If \(|f|\le|g|\) throughout the exterior annulus and \(g\not\equiv0\), the quotient \(\omega=f/g\) is holomorphic with \(|\omega|\le1\) there, with removable singularities at zeros of \(g\) by the domination. Constant quotients and \(g\equiv0\) are immediate, so assume \(|\omega|<1\) everywhere in that annulus.

There is a fixed \(\kappa<1\), depending only on \(I\), such that any two values of \(\omega\) on the same circle \(|z|=\rho\), \(\rho\in I\), have pseudohyperbolic distance \(\le\kappa\). Indeed the fixed annulus \(a/2<|z|<(1+b)/2\) lies in the domain. Connect the two circle points by a circular arc of length \(\le2\pi b\); partition it into a fixed bounded number of jumps each at most half of a fixed disk radius contained in the annulus about every point on these circles. Schwarz–Pick in each such disk bounds the hyperbolic distance of the images of each jump by a universal constant, and the hyperbolic triangle inequality gives the assertion.

Fix \(\rho\in I\), a point \(\zeta\) on that circle, \(\gamma=\omega(\zeta)\), and \(\delta=1-|\gamma|>0\). Writing every value \(w=\omega(z)\) on the circle as \(w=(\gamma+u)/(1+\overline\gamma u)\) with \(|u|\le\kappa\), the disk automorphism formulas give
\[
 |w-\gamma|\le C_1\delta,\qquad 1-|w|\ge c_1\delta \tag{1}
\]
for constants \(C_1\ge1\) and \(0<c_1\le1\) depending only on \(I\). For example use \(|w-\gamma|=|u|(1-|\gamma|^2)/|1+\overline\gamma u|\) and \(1-|w|^2=(1-|\gamma|^2)(1-|u|^2)/|1+\overline\gamma u|^2\). Put \(A=M_p(\rho,g)\). For any \(p\ge1\), (1) gives
\[
 M_p(\rho,f)\le(1-c_1\delta)A,\qquad
 M_p(\rho,f-\gamma g)\le C_1\delta A.
 \tag{2}
\]
Circular means of a holomorphic function are nondecreasing, by subharmonicity of \(|f|^p\). By the triangle inequality for the angular \(L^p\) norm, for \(r<c\)
\[
 x=M_p(r,f)\le A,\quad y=M_p(r,g)\le A,\quad x-y\le M_p(r,f-\gamma g)\le C_1\delta A . \tag{3}
\]
For \(q\ge1\), the maximum possible positive value of \(x^q-y^q\) under (3) is at most \(A^qF_q(\min(1,C_1\delta))\), where \(F_q(t)=1-(1-t)^q\). In fact \(x^q-y^q\) increases with interval length \(x-y\), and its largest value for a fixed length occurs at \(x=A\) by convexity of \(x^q\). By concavity of \(F_q\) on \([0,1]\) and \(F_q(0)=0\),
\[
 (x^q-y^q)_+ \le (C_1/c_1)\,A^q F_q(c_1\delta)
 \le (C_1/c_1)\bigl[M_p(\rho,g)^q-M_p(\rho,f)^q\bigr]. \tag{4}
\]
All constants are independent of \(p,q,f,g,c\). Integrate (4) in \(r<c\) and \(\rho\in I\). Since \(\nu\{0\}=0\), choose \(c<a/2\) with \((C_1/c_1)\nu([0,c))\le\nu(I)\). The total positive interior deficit is then bounded by the exterior benefit on \(I\), while exterior benefit is nonnegative everywhere outside radius \(c\). This proves domination with that one radius for all \(p,q\ge1\).

## 2. A subunit radial exponent

Assume there is no hole, and fix any \(0<c<1\). If \(0<q<1\), choose fixed \(0<\varepsilon<c\) with \(\varepsilon^{1-q}<c\) and put \(g_n=z^n\), \(f_n=(z^n+\varepsilon^n)/(1+(\varepsilon/c)^n)\), as in the known monomial counterexample. Domination on the annulus holds by the triangle inequality. For every angular exponent \(p>0\),
\[
 M_p(r,z^n+\varepsilon^n)\ge\max(r^n,\varepsilon^n)
\]
by submean at 0, also after swapping the coefficients under the circular average. Thus the gain before exterior normalization, in the \(q\)-th power of the mixed norm, is at least \(\nu([0,\varepsilon/2])\varepsilon^{nq}(1-2^{-nq})\). The normalization costs at most \(q(\varepsilon/c)^n\nu([0,1))\), by concavity of \(t^q\) and \(\int r^{nq}\,d\nu\le\nu([0,1))\). The gain is eventually larger since \(c\varepsilon^{q-1}>1\).

## 3. A subunit angular exponent despite a Banach radial exponent

Suppose \(0<p<1\le q<\infty\) and there is no hole. Fix \(0<c<1\). Because \(\nu\) has no atom at 0 and no hole, choose a positive radius \(a<c\) in its support. Fix \(0<\varepsilon<\min(a/2,c-a)\) so small that
\[
 \varepsilon^{1-p}<\frac{(c-a)a^{q-p}}{(1+a)^q}. \tag{5}
\]
Set \(g_n(z)=(z-a)^n\), \(u_{n,\theta}(z)=g_n(z)+\varepsilon^n e^{i\theta}\), and \(\lambda_n=(\varepsilon/(c-a))^n\). The polynomial \(f_{n,\theta}=u_{n,\theta}/(1+\lambda_n)\) is dominated by \(g_n\) on \(|z|\ge c\) for every phase \(\theta\), because \(|z-a|\ge c-a\).

Let \(\mathbb E_\theta\) be normalized uniform phase average. Submean at 0 of an affine polynomial inside the absolute value, also after swapping the coefficients under that phase average, gives for every \(z\)
\[
 \mathbb E_\theta |u_{n,\theta}(z)|^p\ge
 \max(|g_n(z)|^p,\varepsilon^{np}). \tag{6}
\]
On each circle with \(r\in J=(a-\varepsilon/4,a+\varepsilon/4)\), a common angular sector about the positive real axis, of fixed positive angular fraction \(\eta\), satisfies \(|re^{it}-a|\le\varepsilon/2\). Use \(|r-a|+r|e^{it}-1|\) to choose the sector. Write \(A_n(r)=M_p(r,g_n)^p\). By (6), for every such \(r\) the angular \(p\)-means to the \(p\)-th power gain on average at least \(D_n=\eta\varepsilon^{np}(1-2^{-np})\) over \(A_n(r)\), and at every other radius they gain at least zero. Also \(A_n(r)\ge\tfrac12 a^{np}\) everywhere, by the angles \(\cos t\le0\), where \(|re^{it}-a|\ge a\).

Now \(q/p>1\), so Jensen in the perturbation phase and the convex tangent bound yield, for \(r\in J\),
\[
 \mathbb E_\theta\,M_p(r,u_{n,\theta})^q - M_p(r,g_n)^q
 \ge (A_n(r)+D_n)^{q/p}-A_n(r)^{q/p}
 \ge (q/p) A_n(r)^{q/p-1}D_n
 \ge C\varepsilon^{np}a^{n(q-p)}.
\]
Outside \(J\), Jensen and (6) still make the difference nonnegative. The constant \(C>0\) is independent of \(n\); \(\nu(J)>0\) since \(a\) is in the support. The total average gain is thus at least \(C\nu(J)\varepsilon^{np}a^{n(q-p)}\). Meanwhile
\[
 ((1+\lambda_n)^q-1)\|g_n\|_{p,q;\nu}^q
 \le C_q\nu([0,1))\,(\varepsilon/(c-a))^n(1+a)^{nq}.
\]
By (5) the gain has strictly larger exponential base, so for large degree some phase \(\theta\) has \(\|u_{n,\theta}\|_{p,q;\nu}^q>(1+\lambda_n)^q\|g_n\|_{p,q;\nu}^q\). The dominated polynomial \(f_{n,\theta}\) violates the mixed-norm conclusion. This completes the remaining quadrant.