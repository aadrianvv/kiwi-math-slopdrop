# Gaussian smoothing and failure of closure of positive–positive-definite extreme rays

17 December 2026. Research draft, independently proof-checked.

Let \(\mathcal C\) be the cone of real nonnegative continuous positive definite functions on \(\mathbb R\). Its functions are even. Write \(f(x)=(1-|x|)_+\) for the autocorrelation of the indicator of \([-1/2,1/2]\) and \(\gamma(x)=e^{-\pi x^2}\). Then
\[
 F=f*\gamma\text{ spans an extreme ray of }\mathcal C,\qquad
 \gamma F\text{ does not.}
\]
In particular neither products nor convolutions of two extreme generators need be extreme, even when the functions and their Fourier transforms are integrable.

These are exact answers to [Jaming–Matolcsi–Révész, *J. Fourier Anal. Appl.* 15 (2009), §6 Questions 1(a), 1(b), 3](https://arxiv.org/pdf/0801.0941#page=18): their Q3 literally specifies these \(f,\gamma\), and the two answers are respectively yes and no. The same source already proves that \(f\) and \(\gamma\) themselves are extreme (Theorem 3.2 and Proposition 4.1). This is not a resolution of the separate Borisov question about strictly positive non-Gaussian extreme rays with strictly positive Fourier transform: \(F\) has Fourier zeros and \(\gamma F\) is not extreme. A targeted literature search for these exact operations and the authors' questions found no later answer; the proof below combines the earlier real-zero idea of their Theorem 3.2 with a critical Gaussian-growth argument.

## 1. Extremality of the first Gaussian smoothing

Use \(\widehat g(z)=\int_{\mathbb R}g(t)e^{-2\pi i tz}\,dt\) whenever defined. A decomposition of \(F\) is equivalent to choosing \(G\in\mathcal C\) with \(F-G\in\mathcal C\). Then both are integrable, \(0\le G\le F\), \(0\le\widehat G\le\widehat F\) on the real line, and the Gaussian tails of \(F\) imply that \(\widehat G\) is entire. Also
\[
 \widehat F(z)=e^{-\pi z^2}\left(\frac{\sin\pi z}{\pi z}\right)^2.
\]
The zeros of \(\widehat F\) are exactly the nonzero integers, each of multiplicity two. The real-axis domination forces at least the same zero multiplicities in \(\widehat G\). Thus \(H(z)=\widehat G(z)/\widehat F(z)\) extends to an entire function, with \(0\le H(x)\le1\) for real \(x\).

For \(z=x+iy\) with \(|y|\ge1\), the time-side domination gives
\[
 |\widehat G(z)|\le\widehat F(iy)
 =e^{\pi y^2}\left(\frac{\sinh\pi y}{\pi y}\right)^2 .
\]
Using \(|\sin\pi(x+iy)|^2=\sin^2\pi x+\sinh^2\pi y\) in the denominator, we obtain
\[
 |H(x+iy)|\le (1+x^2/y^2)e^{\pi x^2}. \tag{1}
\]
Also \(H\) has global growth \(|H(z)|\le C e^{C|z|^2}\). To see this in \(|y|\le1\), the same numerator bound is uniformly bounded there. Away from disks of radius \(1/4\) about integers, \(|\sin\pi z|\) has a positive uniform lower bound by periodicity on a compact fundamental rectangle, giving \(C(1+|z|^2)e^{\pi x^2}\). Inside the disks use the maximum modulus principle for the entire \(H\); the estimate on their boundaries gives the asserted global Gaussian growth.

The critical order of this growth prevents using the whole quadrant directly. Instead, given \(\varepsilon>0\), choose \(\pi/4<\theta<\pi/2\) so close to \(\pi/2\) that
\(\pi\cos^2\theta\le\varepsilon\sin(2\theta)\). The function \(H(z)e^{i\varepsilon z^2}\) is bounded by 1 on the positive real ray and by a constant independent of \(\varepsilon,\theta\) on the ray at angle \(\theta\): for \(|y|\ge1\) use (1) and \(1+\cot^2\theta\le2\); for \(0\le y<1\) on that ray, \(|z|\le\sqrt2\), and the modulus of the multiplier is at most 1. Phragmén–Lindelöf in the sector of angle \(\theta<\pi/2\) applies since the growth order is at most 2, strictly below the sector cutoff \(\pi/\theta\). Hence the same bound holds throughout this sector. For each fixed \(z\) of argument in \([0,\pi/2)\), one may pick \(\theta>\arg z\) as above for each \(\varepsilon\), and then let \(\varepsilon\downarrow0\). This bounds \(H\) on the closed first quadrant. The symmetries \(H(-z)=H(z)\) and \(H(z)=\overline{H(\bar z)}\) follow from the real even time functions. Thus \(H\) is bounded everywhere and constant. Fourier inversion gives \(G=cF\), proving extremality.

## 2. Failure of extremality after multiplication

Let \(P=\gamma(f*\gamma)\). For \(K(t)=f(t)e^{-\pi t^2/2}\), completing the square gives
\[
 P(x)=\int_{\mathbb R} K(t)e^{-2\pi(x-t/2)^2}\,dt,\qquad
 \widehat P(\xi)=2^{-1/2}e^{-\pi \xi^2/2}\widehat K(\xi/2). \tag{2}
\]
The transform \(\widehat K\) is continuous and strictly positive on the real line: it is the convolution of \(\widehat f\ge0\), not identically zero, with a strictly positive Gaussian. It has a global lower bound
\[
 \widehat K(\eta)\ge \frac{c}{1+\eta^2},\qquad \eta\in\mathbb R.
 \tag{3}
\]
Indeed the second distributional derivative of \(K\) is
\(-2\delta_0+e^{-\pi/2}(\delta_1+\delta_{-1})+r\) with \(r\in L^1\) given by the ordinary second derivative on its two smooth pieces. Thus
\[
 (2\pi\eta)^2\,\widehat K(\eta)
  =2-2e^{-\pi/2}\cos(2\pi\eta)-\widehat r(\eta).
\]
The Riemann–Lebesgue lemma gives a strictly positive lower constant for large \(|\eta|\), while compact intervals are handled by continuity and strict positivity.

Choose a nonzero nonnegative \(\phi\in C_c^\infty((-1/4,1/4))\), and sufficiently scale \(f_0=\phi*\widetilde\phi\) so \(f_0\le f\) (its support is in \((-1/2,1/2)\) and \(f\ge1/2\) there). Then \(P_0=\gamma(f_0*\gamma)\) is nonnegative and positive definite, with \(P_0\le P\). In the analogue of (2), \(K_0=f_0e^{-\pi t^2/2}\) is smooth compactly supported. Its rapidly decaying transform is bounded above by a constant times (3). Thus \(\widehat P_0\le C\widehat P\) everywhere. For sufficiently small \(c_0>0\), both \(c_0P_0\) and \(P-c_0P_0\) lie in \(\mathcal C\), by pointwise nonnegativity on both sides of Fourier transform. They do not give a proportional decomposition, since multiplying by \(1/\gamma\) and taking Fourier transforms would then make \(f_0\) proportional to \(f\), which has larger support. This proves the second assertion.

The extreme inputs \(\gamma,F\) give the product counterexample directly. Fourier transform preserves extremality for these integrable PPD functions with integrable transforms: any positive definite nonnegative summands are dominated by the integrable parent, and hence themselves have integrable nonnegative Fourier transforms by Bochner and integrability. Fourier inversion therefore transfers decompositions in both directions. Thus the extreme generators \(\widehat\gamma=\gamma\) and \(\widehat F=\widehat f\,\gamma\) give the convolution counterexample \(\widehat P\).
