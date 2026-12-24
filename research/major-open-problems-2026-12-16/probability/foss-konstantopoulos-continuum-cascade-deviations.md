# Two different deviation speeds for the continuum cascade height

Research companion, 18 December 2026. Let \(H_t\) denote the diagonal-box height of the \(d\)-dimensional continuum cascade (\(d\ge2\)), with independent Poisson child processes, as in [the tight-height theorem](foss-konstantopoulos-continuum-cascade-height.md). This is further fluctuation information for the same [Foss–Konstantopoulos 2018 §6 Question 1](https://doi.org/10.1007/s10955-018-2080-3) (planar when \(d=2\)), not a separate problem or a limiting distribution claim.

Put \(b(t)=et-\frac{d+2}{2d}\log t\). If \(r_t\to\infty\) and \(r_t=o(t)\), the exact moderate-deviation exponents are
\[
 \begin{split}
 -\log P(H_t\le b(t)-r_t)&\sim \frac{(d/e)^d}{d!}r_t^d,\\
 -\log P(H_t\ge b(t)+r_t)&\sim d r_t .
 \end{split} \tag{1}
\]
For \(0<a<e\), the lower large deviation has speed \(t^d\):
\[
 \lim_{t\to\infty}-t^{-d}\log P(H_t<at)
 =P(\mathrm{Gamma}(d,1)<d\log(e/a)).
 \tag{2}
\]
For \(a>e\), the upper large deviation instead has speed \(t\):
\[
 \lim_{t\to\infty}-t^{-1}\log P(H_t\ge at)=d a\log(a/e).
 \tag{3}
\]

## 1. Root thinning and the lower deviations

Given a root child at \(x\in[0,t]^d\) in physical coordinates, its remaining box has side lengths \(t-x_i\). Conditional on the child configuration, the descendant events in these boxes are independent. As the height law depends only on volume, Poisson thinning gives the exact identity for \(n\ge1\)
\[
 -\log P(H_t<n)=t^d\int_{[0,1]^d}
        P\!\left(H_{t(\prod_i u_i)^{1/d}}\ge n-1\right)\,du .
 \tag{4}
\]
The substitution is \(u_i=1-x_i/t\). Along \(n/t\to a\in(0,e)\), the proved speed \(e\) implies that the integrand tends to the indicator of \((\prod u_i)^{1/d}>a/e\) except on a null set. The volume of this region is the right side of (2), since the negative log of each independent uniform coordinate is exponential of mean one. Rounding \(at\) to the relevant positive integer has no effect.

For the finer lower deviation, retain the first-passage resource notation \(M_m\) and \(y_m=\kappa\log(m+1)\), \(\kappa=(d+2)/2\), from the tight-height theorem. Set \(n=\lfloor b(t)-r_t\rfloor+1\), \(T=et\) and \(A=d(T-n+1)-y_{n-1}=d r_t+O(1)>0\). With the child scaled coordinate vector now \(x\in[0,T]^d\), its success probability is
\[
 P\!\left(M_{n-1}\le y_{n-1}+A+d[R(x)-T]\right),\qquad
 R(x)=\big(\prod_i(T-x_i)\big)^{1/d}.
\]
The negative log sought is the integral of this success probability over the cube with measure \(e^{-d}dx\). By AM–GM, \(d(R(x)-T)\le-s\), \(s=\sum_i x_i\). The upper bound (7) in the height theorem bounds the success probability by one on \(s\le A\), and by \(C(1+s-A)e^{-(s-A)}\) for \(s>A\). Enlarging the cube to the positive orthant and integrating using shell density \(s^{d-1}/(d-1)!\), we get an upper bound \(e^{-d}[A^d/d!+O(A^{d-1})]\) for the negative log. Conversely for fixed \(\eta\in(0,1)\), on the simplex \(s\le(1-\eta)A\) we have uniformly
\[
 d(R(x)-T)=-s+O(A^2/T)
\]
by Taylor expansion of the logarithmic product. Since \(A=o(T)\), the threshold for \(M_{n-1}-y_{n-1}\) is there at least \(\eta A/2\). By the uniform upper-tail bound for \(M_{n-1}-y_{n-1}\) proved by first-generation amplification, the success probability on this simplex tends to one. The lower bound is thus \(e^{-d}(1-o(1))((1-\eta)A)^d/d!\). Send \(\eta\downarrow0\). This proves the first line of (1).

## 2. Fast paths and the upper deviations

For integers \(n\) with \(n/t=\lambda\ge e\), we have the uniform estimate as \(n\to\infty\)
\[
 \log P(H_t\ge n)= d n\log(e t/n)+O_d(\log(n+1)).
 \tag{5}
\]
The upper bound is the expected number \(t^{dn}/(n!)^d\) of admissible paths, evaluated by Stirling. For the lower bound scale coordinates by \(\lambda\) instead of \(e\), so the target box is now \([0,n]^d\). For the same centered longitudinal and lateral variables \(V,D\), the spine identity on length \(j\) is (3) of the height theorem multiplied by \(m^j\), \(m=(e/\lambda)^d\le1\); indeed the scaled child intensity is \(\lambda^{-d}dx\) instead of \(e^{-d}dx\). The tilted walk still has independent rate-one exponential coordinates.

Count \(Z\) paths with \(V_i\ge-2\), \(V_n\in[-2,-1]\), and \(\|D_n\|\le1/(2d)\), so their endpoints satisfy \(V_n+g(D_n)<0\). The gamma local endpoint density and cyclic rotation argument of the height theorem, with \(V_i\ge iV_n/n\ge-2\), give \(E Z\ge c_d m^n(n+1)^{-\kappa}\). For a splitting ancestor at generation \(j<n\) with \(V_j=v\ge-2\), the mean kernel for a successful descendant is at most \(m^{n-j}e^{-1-v}\) by the terminal longitudinal upper bound \(V_n\le-1\). The Poisson factorial moment argument from the height theorem shows the ordered-pair expectation with this split is at most \(C m^{j+2(n-j)}\), since the spine weight from the ancestor times the two descendant weights is a constant times \(e^{-v}\le e^2\). Summing over \(j\), and adding \(E Z\le m^n\), gives \(E Z^2\le C(n+1)m^n\). Paley–Zygmund proves the lower bound in (5), and (3) follows.

To cover all smaller scales in the second line of (1), one needs the following quantitative consequence of the second-moment proof in §4 of the height theorem:
\[
 c_{d,C}e^{-A}\le P(M_n\le y_n-A)\le C_d(1+A)e^{-A},
 \qquad 0\le A\le C\sqrt n,\quad n\text{ large}. \tag{6}
\]
The upper bound is (7) there. For the lower bound use its identical endpoint count with \(y=y_n-A-C_0\), where \(C_0=1+d\) absorbs terminal lateral cost and width. The gamma local density lower stays of order \(n^{-d/2}\), now at arguments \(n+O_C(\sqrt n)\), uniformly by Stirling. The cyclic rotation lower therefore gives \(E Z\ge c e^{-A}\). Write \(a'=y/n\), which can now be negative but tends to zero uniformly in this range. The gamma tilt rate \(r=d/(d+a')\) stays near one; its likelihood bound \(e^{\rho(b-b')}\), \(\rho=1-r\), still holds by \(\log(1+a'/d)\le a'/d\). For each endpoint excess \(b'\in[0,1]\) allow an additional constant \(e^{|\rho|}\). The ancestor likelihood into excess \(b\) and the two descendant bounds still combine with \(e^{-b}\) to give the integrable factor \(e^{-(1-\rho)b}\) times a fixed polynomial. Thus the two second moment bounds of that proof remain valid with this signed \(a'\). The early split sum is at most
\[
 C e^{2y}(n+1)^{-2\kappa}\max\{1,e^{-y/2}\}=O(e^{-A}),
\]
using \(e^{-a'j}\le\max\{1,e^{-y/2}\}\) for \(j\le n/2\). The late split sum is at most \(C e^y(n+1)^{-\kappa}=O(e^{-A})\): its remaining series \(\sum_{m\le n/2}e^{a'm}(m+1)^{-\kappa-3/2}\) is no larger than for \(a'=y_n/n\). The diagonal bound also remains \(O(e^{-A})\), so Paley–Zygmund gives (6).

Now take \(n=\lceil b(t)+r_t\rceil\), and set \(A=y_n-d(et-n)=d r_t+O(1)\). For \(r_t\le\sqrt t\), the height/resource equivalence and (6) give \(-\log P(H_t\ge n)=d r_t+O(\log(1+r_t))\). For \(r_t>\sqrt t\), we have \(n>et\), \(n-et\sim r_t\), and (5) gives the equivalent because \(d n\log(n/(et))\sim d r_t\) and \(\log n=o(r_t)\). This proves the second line of (1) throughout the stated range.
