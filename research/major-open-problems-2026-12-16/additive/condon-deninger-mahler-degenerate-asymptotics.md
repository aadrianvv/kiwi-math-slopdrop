# The degenerate Boyd–Lawton expansion for Deninger's polynomial

Let \(P(x,y)=1+x+x^{-1}+y+y^{-1}\), and write \(\Delta_n=m(P(x,x^n))-m(P(x,y))\) for the difference of logarithmic Mahler measures. In [Condon, Asymptotic Expansion of the Difference of Two Mahler Measures, §9.3 and the conclusion of §11](https://arxiv.org/pdf/1111.0241#page=22) (2011 preprint, J. Number Theory 2012), this polynomial lies outside his general root-regularity theorem. He predicted numerically a main term of order \(n^{-3/2}\) with a period-six coefficient and tentatively suggested that subtracting it might leave an error decreasing faster than every power. We prove the main term, a full half-integer expansion, and a nonzero next term disproving the latter suggestion.

Put
\[
 a=\frac{2}{\sqrt3},\quad b=-2\sqrt3,\quad \lambda=-\frac{b}{8a^2}=\frac{3\sqrt3}{16},
 \qquad z_r=e^{i\pi(r+3)/3}.
\]
For every \(J\ge1\) there are period-six coefficients \(c_j(r)\), \(0\le j<J\), such that
\[
 \Delta_n=\sum_{j=0}^{J-1} c_j(n\bmod6)n^{-3/2-j}
         +O_J(n^{-3/2-J}).
 \tag{1}
\]
In the first two terms,
\[
\begin{aligned}
 c_0(r)&=-\sqrt{\frac{2}{\pi a}}\,
     \Re\bigl(e^{i\pi/4}\operatorname{Li}_{3/2}(z_r)\bigr),\\
 c_1(r)&=-\sqrt{\frac{2}{\pi a}}\,
     \Re\left(e^{i\pi/4}i
       \left[\lambda\operatorname{Li}_{5/2}(z_r)
                     -\frac{\operatorname{Li}_{1/2}(z_r)}{2a}\right]\right).
\end{aligned}
 \tag{2}
\]
At \(z_r=1\) interpret \(\operatorname{Li}_s(1)\) in the analytic-part sense as \(\zeta(s)\), including \(s=1/2\). At \(r=3\) this gives
\[
 c_1(3)=\frac{\lambda\zeta(5/2)-\zeta(1/2)/(2a)}{\sqrt{\pi a}}>0 .
 \tag{3}
\]
The strict sign follows from \(\zeta(1/2)<0\), for instance from the alternating eta series. The expansion concerns this exact degenerate example, not arbitrary bivariate torus singularities.

## 1. Change which variable is sliced

Put \(y=e^{i\theta}\), \(s(\theta)=1+2\cos\theta\), \(\theta_0=\pi/3\). The two roots in \(x\) of \(xP(x,e^{i\theta})\) lie on the circle for \(\theta\in[\theta_0,2\pi-\theta_0]\); they are \(e^{\pm i\alpha(\theta)}\) with
\[
 \alpha(\theta)=\arccos(-\tfrac12-\cos\theta).
\]
Outside that arc, they are \(-e^{\pm \beta_0(\theta)}\) with \(\beta_0(\theta)=\operatorname{arcosh}(\tfrac12+\cos\theta)\). For each fixed \(\theta\), the \(n\) points in the fiber \(x^n=e^{i\theta}\) are uniformly spaced, and
\(\prod_{x^n=e^{i\theta}}|x-u|=|e^{i\theta}-u^n|\).
Average the logarithm over the fibers, and subtract the slice's Jensen mean, which is the sum of the logarithms of the moduli of its outside roots. On the circle-root arc this yields the integral of two logarithms of \(|1-e^{i(\pm n\alpha-\theta)}|\) with factor \(1/(2\pi n)\); on the complement it yields two logarithms of \(|1-(-1)^n e^{-n\beta_0}e^{\pm i\theta}|\) with the same factor.

Insert a common Abel factor \(0<\rho<1\) inside these four logarithms and expand. For \(|z|\le1\), \(|1-\rho z|\ge \rho|1-z|\) by squaring both sides; the positive log is bounded by \(\log2\). Thus dominated convergence as \(\rho\uparrow1\) holds for fixed \(n\). The possible zeros in the limiting logarithms have finite order in the analytic arc variable or in a square-root parameter at the endpoints, and there are only finitely many. This follows because the phases and roots on each open piece are analytic, are not identically zeros of that logarithm's argument, and extend analytically in the stated local parameters at the endpoints. The result is
\[
 \Delta_n=-\frac1{\pi n}\sum_{k\ge1}\frac{I_{k,n}}{k},\quad
 I_{k,n}=\int_0^{2\pi} e^{ik\theta}
 \begin{cases}
 \cos(kn\alpha(\theta)),&\theta_0\le\theta\le2\pi-\theta_0,\\
 (-1)^{kn}e^{-kn\beta_0(\theta)},&\text{otherwise}
 \end{cases}d\theta .
 \tag{4}
\]
The symmetry \(\theta\mapsto2\pi-\theta\) replaces \(\cos(k\theta)\) by \(e^{ik\theta}\) in this integral. Equation (4) first holds with Abel summation; the uniform bounds below show it is absolutely convergent for all sufficiently large \(n\).

## 2. The two junctions cancel to every order

Work near \(\theta_0\); the right junction follows by reflection, replacing \(k\theta\) by \(-k\theta\) in the amplitude. Set \(m=kn\), \(\delta=1/n\). Near the junction the circle-root side has coordinate \(u=\pi-\alpha\ge0\), and
\[
 \theta=\beta(u):=\arccos(\cos u-\tfrac12).
\]
This is even and analytic near zero. The evanescent side has coordinate \(v=\beta_0(\theta)\ge0\) and \(\theta=\beta(iv)\), with \(\theta\) decreasing as \(v\) increases. Cut off smoothly near zero in each coordinate, equal to one on a fixed neighborhood of zero. On the real side factor out \((-1)^m\) and split \(\cos(mu)\) into its two half-weight exponentials. The analytic phase of each is \(\Phi_\pm(u)=\pm u+\delta\beta(u)\) with differential amplitude \(\beta'(u)du\). On the outside, use each of the two imaginary contours \(u=\pm iv\); on either contour \(\Phi_\pm(\pm iv)=iv+\delta\beta(iv)\) with matching signs. The outside integral is the negative of this contour integral with differential amplitude \(\beta'(u)du\), because the original integration in \(\theta\) runs toward the junction on that side. Evenness of \(\beta\) makes the two imaginary-contour formulas identical. Its exponential is exactly \(e^{-mv}e^{im\delta\beta(iv)}\).

Here the cancellation refers to all boundary terms, not to deforming a nonanalytic cutoff. To see it rigorously, integrate by parts \(q\) times using the nonstationary phase operator. At \(u=0\) the boundary terms use only the jets of the analytic phase and of the differential amplitude, because the cutoffs are one near zero. They agree for the real ray and its matched imaginary ray, as these are the same holomorphic phase and differential amplitude: explicitly, successive terms are obtained by dividing the amplitude by \(\Phi_\pm'\) and differentiating in \(u\), and a path parametrization's Jacobian cancels in this ratio. The outside carries the opposite sign, so each half of the circle-root expansion cancels its corresponding half of the evanescent expansion. No far cutoff endpoint contributes. Each remainder is \(O_q(m^{-q})\), uniformly in \(\delta=1/n\) sufficiently small: the real phase derivative stays away from zero, the imaginary-path derivative \(i+\delta\,\frac{d}{dv}\beta(iv)\) has modulus at least one, the cutoff/phase derivatives are uniformly bounded on fixed supports, and the outside exponential has modulus at most one. The same proof works with \(-\delta\) at the reflected junction. Therefore both junction neighborhoods together are \(O_q((kn)^{-q})\) for every \(q\).

The part of the evanescent side away from its two junctions is exponentially small in \(kn\). The remainder of the circle-root arc away from the junctions and away from \(\theta=\pi\) is nonstationary for \(\pm\alpha(\theta)+\delta\theta\) with all derivatives uniformly bounded on the cutoffs; it is also \(O_q((kn)^{-q})\) by integration by parts.

## 3. One stationary point and a removable resonant contribution

Write \(u=\theta-\pi\), \(A=\pi/3\), and \(f(u)=\alpha(\pi+u)\), so
\[
 f(u)=A+\tfrac12 a u^2+\tfrac1{24}b u^4+O(u^6).
\]
Indeed \(\cos f(u)=\cos u-\tfrac12\); matching two Taylor coefficients gives \(a,b\) as above. Use a fixed even smooth cutoff \(\chi\) equal to one near \(u=0\), supported in a small interval about zero. The remaining integral in (4) is
\[
 (-1)^k\Re\int \chi(u)e^{im[f(u)+\delta u]}\,du.
\]
There is a unique nearby critical point \(u_\delta\) of \(f(u)+\delta u\), real analytic in \(\delta\), with \(u_\delta=-\delta/a+O(\delta^3)\), and its value is
\[
 \nu(\delta)=f(u_\delta)+\delta u_\delta
              =A-\frac{\delta^2}{2a}+O(\delta^4).
\]
The curvature stays positive. One-dimensional stationary phase, uniformly in small \(\delta\), gives to any order \(q\)
\[
 \int \chi(u)e^{im(f(u)+\delta u)}du
 = \sqrt{\frac{2\pi}{m}}\,e^{i(m\nu(\delta)+\pi/4)}
       \sum_{j=0}^{q-1}\frac{i^j T_j(\delta)}{m^j}
       + O_q(m^{-q-1/2}).
 \tag{5}
\]
Here \(T_j\) are real and real analytic near zero. For example use the local Morse coordinate \(f(u)+\delta u=\nu(\delta)+t^2/2\), and the even Taylor jets of \(\chi(u(t))\,du/dt\), with Gaussian Fresnel moments. The coordinate derivatives are analytic and uniformly bounded in a fixed parameter neighborhood, and the cutoff is one near the critical point; the usual stationary remainder is uniform because the curvature is bounded below and the complementary phase derivative is bounded away from zero. The first coefficients needed below are
\[
 T_0(\delta)=a^{-1/2}+O(\delta^2),\qquad T_1(0)=a^{-1/2}\lambda.
\]
For the second identity at \(\delta=0\), in a coordinate with phase \(A+a t^2/2\) the Jacobian is \(du/dt=1-bt^2/(8a)+O(t^4)\), and the \(t^2\) Gaussian moment contributes the factor \(i/(ma)\). These give the displayed sign and value of \(\lambda\).

Combining (4), (5) and the nonstationary estimates shows absolute convergence in (4), and gives
\[
 \Delta_n=-\sqrt{\frac2\pi}\,n^{-3/2}
  \Re\left(e^{i\pi/4}\sum_{j=0}^{q-1}
    i^j T_j(1/n)n^{-j}
    \operatorname{Li}_{j+3/2}(z_r e^{i\gamma_n})\right)
  +O_q(n^{-q-3/2}),
 \qquad
 \gamma_n=n(\nu(1/n)-A)=-\frac1{2an}+O(n^{-3}).
 \tag{6}
\]
The errors sum uniformly because \(m=kn\) and the additional weight in (4) is \(1/k\). The endpoint remainder order may be chosen as high as needed.

If \(z_r\ne1\), the polylogarithms in (6) are analytic in \(\gamma_n\) near zero. If \(z_r=1\), use [Jonquière's expansion, NIST DLMF 25.12.12](https://dlmf.nist.gov/25.12.E12): for \(s=j+3/2\),
\[
 \operatorname{Li}_s(e^{i\gamma})=
 \Gamma(1-s)(-i\gamma)^{s-1}+\sum_{h\ge0}
       \zeta(s-h)\frac{(i\gamma)^h}{h!}\quad(0<|\gamma|<2\pi).
\]
Since \(\gamma_n<0\) for all sufficiently large \(n\), the singular term multiplied by \(e^{i\pi/4}i^j\) is purely imaginary, its phase being \(e^{i\pi/4}i^j e^{i\pi(j+1/2)/2}=i(-1)^j\) times a real factor. It therefore contributes zero to (6), exactly, leaving only the analytic Taylor series. This is why no intervening integer powers appear in (1) at \(n\equiv3\pmod6\). Expanding (6) proves (1). The constant and linear terms use \(\partial_\gamma\operatorname{Li}_s(ze^{i\gamma})|_{\gamma=0}=i\operatorname{Li}_{s-1}(z)\) on the analytic part; this gives (2) and (3).

**Priority.** The known evaluation of \(m(P)\) in terms of the conductor-15 elliptic curve is distinct and is not re-proved. The prior Condon theorem excludes the \(y\)-root folds of this \(P\); his §9.3 expressly gives only numerical evidence. Searches for the exact Deninger example, Condon §9.3, degenerate Boyd–Lawton asymptotics, and half-integer/second terms found no prior matching expansion. The general Boyd–Lawton rate and the expansion of other specified regular or exact families should be credited separately, e.g. Brunault–Guilloux–Mehrabdollahei–Pengo (2024).