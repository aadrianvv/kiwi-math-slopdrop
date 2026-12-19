# Positive-zero uniqueness for the cubic-oscillator pentagon equation

Draft, 19 December 2026. Put \(\alpha=2\pi/5\) and \(\omega=e^{i\alpha}\). Every nonconstant entire function with all zeros in \((0,\infty)\) satisfying the Sibuya–Cameron equation
\[
 f(z)+f(\omega z) f(\omega^{-1}z)=1 \tag{1}
\]
is the cubic-oscillator example, up to \(z\mapsto s z\) with \(s>0\). The real-entire property is automatic, all zeros are simple, and no finite-order assumption is needed. In particular \(f'(0)>0\) and normalizing it to one gives exactly one such solution.

**Primary and priority.** [Eremenko's 2017 problem sheet](https://www.math.purdue.edu/~eremenko/dvi/radial.pdf#page=1) asks uniqueness following its discussion of the positive-zero example, but displays a reversed sign. The corrected equation (1) is explicit in [Sibuya 1984, §3](https://www.numdam.org/item/RCP25_1984__34__91_0.pdf#page=9), [Sibuya 1988](https://doi.org/10.1524/anly.1988.8.34.271), and [Eremenko 2020, pp. 2–3 of the author PDF](https://www.math.purdue.edu/~eremenko/dvi/avila4.pdf#page=3), which credits the known cubic-oscillator solution with all zeros positive. If no zero-ray restriction is meant, uniqueness for (1) is false: from any nonconstant entire solution \(f\), \(f(z^m)\) also solves it for positive \(m\equiv\pm1\pmod5\); applied to the cubic example, larger \(m\) change the order. The proof here treats precisely the nonconstant positive-zero class. It does not answer the existence question at other angles or classify unrestricted entire solutions. The leading order \(5/6\) is prior [Bergweiler–Eremenko–Hinkkanen (BEH), Theorems A and 4](https://www.math.purdue.edu/~eremenko/dvi/beh34.pdf#page=4). The comparison of fixed-point zero sequences is the usual order-preserving quantization mechanism of [Avila 2004](https://arxiv.org/abs/math/0306218); we do not need his prescribed quantum-number hypothesis. The new steps are the exact no-skip quantization and regular zero asymptotic for every positive-zero pentagon solution. A focused search found no prior positive-zero classification.

For completeness the sheet's literal equation \(g(\omega z)g(\omega^{-1}z)=g(z)-1\) has **only** the two constants \(e^{\pm i\pi/3}\). Indeed setting \(a_j=g(\omega^j z)\) cyclically gives \(a_{j-1}a_{j+1}=a_j-1\); multiply \(a_2a_4=a_3-1\) by \(a_1\) and substitute \(a_4a_1=a_0-1,\ a_1a_3=a_2-1\) to get \(a_2(a_0-1)=a_2-1-a_1\). Using \(a_0a_2=a_1-1\) gives \(a_2=a_1\) without division. Cycle and solve \(a_1^2=a_1-1\). This correction is not a new uniqueness claim about the cited oscillator.

## 1. Canonical form and the exterior-sector growth

A nonconstant polynomial cannot satisfy (1) by degree, and a transcendental solution with only finitely many zeros would have only finitely many 1-points as well, contrary to Picard. The zeros and 1-points are exactly on the respective rays \(0\) and \(\pm\alpha\), since \(1-f(z)=f(\omega z)f(\omega^{-1}z)\). All three rays are necessary because there are infinitely many zeros. Edrei's theorem (Theorem A in BEH) gives finite order, and BEH Theorem 4 gives \(\rho=\pi/(2\pi-2\alpha)=5/6\) from the largest angle between the rays. Thus
\[
 f(z)=aP(z),\qquad P(z)=\prod_j(1-z/E_j),\qquad E_j>0,\quad\sum_j E_j^{-1}<\infty .
\tag{2}
\]
At this point repeat zeros with multiplicity. From (1) at zero, \(a^2+a=1\), hence \(a\) is real and \(f\) is real entire. On the negative real ray \(f(-t)=1-|f(-\omega t)|^2\le1\); as \(P(-t)>0\) increases without bound, it follows that \(a=-\phi\), where \(\phi=(1+\sqrt5)/2\).

At each fixed radius \(|f(t e^{i\beta})|\) is nondecreasing on \(\beta\in[0,\pi]\) by (2). For \(t>0\), \(x=|f(\omega t)|\) satisfies \(x^2=1-f(t)\) and \(|f(t)|\le x\), so
\[
 \phi^{-1}\le |f(\omega t)|\le\phi. \tag{3}
\]
Consequently \(\log|f|\) is harmonic and bounded below in the exterior sector \(\alpha<\arg z<2\pi-\alpha\), and has bounded continuous traces on both boundary rays. Map the sector onto the right half-plane by \(w=(-z)^\rho\), using \(\arg(-z)=\arg z-\pi\). In the \(w\)-coordinate, the positive harmonic function \(\log|f(z)|+\log\phi\) is a bounded Poisson integral plus \(b\operatorname{Re}w\) for \(b\ge0\). Indeed the half-plane positive harmonic representation gives a boundary measure and the term at infinity; the boundary measure equals the bounded trace times Lebesgue measure, by local continuous extension on every compact finite boundary interval, including at the origin since \(f(0)\ne0\). The Poisson term is bounded. Since \(|f(-t)|\to\infty\), \(b>0\). Interior gradient estimates on a half-plane disk of radius \(\operatorname{Re}w/2\) give its derivative along positive \(w\) as \(O(1/w)\). It follows from (2) that
\[
 \log |f(-t)|=b t^\rho+O(1),\qquad
 \sum_j\frac1{t+E_j}=b\rho t^{\rho-1}+O(t^{-1}).\tag{4}
\]

Here is the short Stieltjes Tauberian step. For \(r\to\infty\) use the positive measures \(\mu_r=r^{-\rho}\sum_j\delta_{E_j/r}\) on \([0,\infty)\). By (4), for every \(x>0\),
\[
 \int\frac{d\mu_r(y)}{x+y}\ \longrightarrow\ b\rho x^{\rho-1}.
\]
The bound at \(x=1\) gives compact-local mass bounds and subsequential vague compactness. For \(K\ge x\), the tail \(y>K\) of the transform at \(x\) is bounded by twice the transform at \(K\); its limsup tends to zero as \(K\to\infty\) because \(\rho<1\). Hence every subsequential limit has the displayed transform. By the beta integral and uniqueness of the Stieltjes transform it is \((b\rho\sin(\pi\rho)/\pi)y^{\rho-1}\,dy\). Uniqueness also follows by writing \((x+y)^{-1}=\int_0^\infty e^{-u(x+y)}\,du\) and applying uniqueness of Laplace transforms twice. As the limiting measure gives no mass to 0 or 1,
\[
 N(r)=\#\{j:E_j\le r\}\sim \frac{b\sin(\pi\rho)}{\pi}r^\rho ,
 \qquad E_j\sim A j^{6/5}\ \text{for some }A>0. \tag{5}
\]

## 2. No skipped phase levels at any zero

Let \(\Theta_j(t)=-\arg P(\omega^j t)\) for \(j=1,2\), continuing the arguments from zero. These functions are strictly increasing for \(t>0\): their logarithmic derivatives are sums, over \(y=t/E_i>0\), of
\[
 K_{j\alpha}(y)=\frac{y\sin(j\alpha)}{1-2y\cos(j\alpha)+y^2}>0 .
\]
The series converge locally uniformly by (2). At each positive zero \(E\), (1) gives \(f(\omega E)=1\) and \(1-f(\omega z)=f(z)f(\omega^2 z)\). The latter is a simple zero at \(E\) on the left because the phase derivative \(\Theta_1'(E)>0\), and \(f(\omega^2 E)\ne0\). Therefore all \(E_i\) are simple. Since \(a<0\), \(\Theta_1(E)\) is a positive odd multiple of \(\pi\).

On an interval between consecutive zeros where \(f(t)<0\), put \(z_t=f(\omega t)\). Then \(|z_t|>1\) and \((1-z_t)/(-z_t)=1-z_t^{-1}\) is in the open right half-plane. The rotated identity \(1-z_t=f(t)f(\omega^2t)\) shows that the continuous argument of this quotient is \(\Theta_1(t)-\Theta_2(t)\) modulo one constant multiple of \(2\pi\). Its variation is at most \(\pi\), including endpoint limits. The same applies on \((0,E_1)\), since \(f(0)<0\). Now \(K_{2\alpha}(y)\le2c K_\alpha(y)\) for \(c=\cos\alpha=(\sqrt5-1)/4<1/3\), because the denominator at \(2\alpha\) is larger. Thus on each such interval \(\Delta\Theta_1\le\pi/(1-2c)<3\pi\). In particular \(\Theta_1(E_1)=\pi\), and negative gaps between zeros give increments exactly \(2\pi\).

On a gap with \(f(t)>0\), \(|z_t|<1\), so \(1-z_t\) is in the open right half-plane. Here its argument is \(-\Theta_2(t)\) plus a constant (use \(f(t)>0\)), giving \(\Delta\Theta_2\le\pi\). To control \(\Theta_1\), use the pointwise strict inequality
\[
 K_\alpha(y)<4K_{2\alpha}(y)+
 \sin\alpha\,\frac{y(y-c)}{1-2cy+y^2},\qquad y>0. \tag{6}
\]
To verify it, put \(D_1=1-2cy+y^2\), \(D_2=1-2\cos(2\alpha)y+y^2\). After multiplying by positive denominators and dividing by \(y\sin\alpha\), it reduces to
\[
 8cD_1+(y-c-1)D_2
   =y^3+9cy^2+(6c-9/2)y+7c-1>0.
\]
Use \(\cos(2\alpha)=-c-1/2\), \(4c^2+2c=1\): the quadratic has positive leading coefficient and discriminant \(90c-135/4<0\). The last summand in (6) is \(\sin\alpha\) times the derivative of \(\log|1-\omega t/E_i|\) in \(\log t\). Sum over the zeros and integrate over the gap. This extra derivative integrates to zero because \(|f(\omega E_i)|=1\) at both endpoints. Consequently \(\Delta\Theta_1<4\Delta\Theta_2\le4\pi\). Again the increment is a positive multiple of \(2\pi\), so it is exactly \(2\pi\). We have proved
\[
 -\arg P(\omega E_k)=(2k-1)\pi,\qquad k\ge1. \tag{7}
\]

## 3. Comparison proves uniqueness

Let \(f,g\) be two positive-zero solutions. By the invariance of (1) under dilation of \(z\), normalize their zero sequences \(E_k,F_k\) so that \(E_k/F_k\to1\), using (5). If \(M=\sup_k E_k/F_k>1\), the supremum is achieved at some finite \(k\). Then \(E_k/E_j\ge F_k/F_j\) for all \(j\), with strict inequality for some \(j\) since the ratios tend to one. Each summand \(-\arg(1-\omega y)\) of the phase in (7) is strictly increasing in \(y\) on the continuous branch from zero. Therefore the \(E\)-phase at \(k\) is strictly larger than the \(F\)-phase, contrary to (7). Comparing the reciprocal ratios gives \(E_k=F_k\) for all \(k\). Their canonical products have the same known constant \(a=-\phi\), proving equality at the chosen scale. The positive derivative at zero follows from (2). The cited IVP/Stokes-multiplier example supplies existence, so this is a full classification of the stated class.