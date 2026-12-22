# Littlewood polynomials with every prescribed interior zero count in even degree

Research draft, 18 December 2026, independently checked internally; not externally refereed.

**Theorem.** For every positive even \(n\) and every \(1\leq k\leq n-1\), there is a polynomial of degree \(n\) with all coefficients in \(\{-1,1\}\), exactly \(k\) zeros in the open unit disk, and no unit-circle zero. For odd \(n\) the same holds whenever \(4\mid\min(k,n-k)\).

More precisely, for any integers \(m\geq0\) and \(l>m+1\), the coefficient word (constant term first)
\[
     -\,(+\,-\,+)^m\, +\, +\, (-)^l
\tag{1}
\]
has degree \(n=3m+l+2\) and gives \(k=2m+2\) interior zeros and no unit-circle zero whenever \(n\) is even or \(m\) is odd.

**Prior and exact scope.** [Borwein–Choi–Ferguson–Jankauskas, *Canadian Journal of Mathematics* 67 (2015), Problem 1.1, Theorem 2.1 and Corollary 2.2](https://www.sfu.ca/~schoia/paper/littlewood_zeros.pdf#page=2) asked for the full set of interior counts with no boundary zeros and obtained coprimality families, including all counts when \(n+1\) is an odd prime. [Hare–Jankauskas, Math. Comp. 90 (2021), 831–870, arXiv:1910.13994 (2019), §2.2](https://arxiv.org/pdf/1910.13994#page=8) proved the all-odd-count and middle even-count results of Theorem 2.9, using the related but different word \((+-+)^m+(-)^l\) in Theorem 2.10. They found four inadmissible pairs and their reflections in Theorem 2.12, and Conjecture 2.13 gives a proposed classification: only the nontrivial pairs with \(\min(k,n-k)=2\), \(n\geq13\), and \(n\equiv1\bmod6\) are missing. We settle the even-degree part, and a new odd-degree class as above. We do not settle the remaining odd-degree pairs or the conjectured inadmissibility progression. Boyd's entry/exit idea is credited through Hare–Jankauskas Proposition 7.3; the modulus certificate and two-arc winding comparison below are proved directly. Targeted primary, exact problem-name, and repository searches found no predecessor for the stated scope.

## 1. Polynomial and sharp modulus envelope

Put
\[
 C=1+z+z^2,\quad A=-1+z-z^2+2z^3,\quad
 D=2z^2(1-z-z^2-z^3),\qquad \Phi_m=\frac{A+z^{3m}D}{C}.
\]
If \(H_{m,l}\) is the polynomial given by (1), summing its three geometric blocks gives
\[
 (1-z^3)H_{m,l}
 =-(1-z^3)+z(1-z+z^2)(1-z^{3m})
  +z^{3m+1}(1+z)(1-z^3)-z^{3m+3}(1-z^l)C
 =A+z^{3m}D+z^{3m+3+l}C.
\]
In particular \(\Phi_m=(1-z)H_{m,l}-z^{3m+3+l}\) is an ordinary polynomial.

Let \(|z|=1\), \(x=z+z^{-1}\in[-2,2]\), and write
\[
 a=|A|^2=1+2x+3x^2-2x^3,\qquad
 d=|D|^2=16+16x-4x^3,\qquad
 K=15-x-2x^2.
\]
Then \(d-a=(1+x)K\), \(K\ge5\), and \(|C|=|1+x|\). We claim \(K\ge\sqrt a+\sqrt d\), strictly for \(-2<x<2\). For an exact arithmetic check set
\[
 T=K^2-a-d=208-48x-62x^2+10x^3+4x^4,
\]
\[
 T^2-4ad=(4-x^2)Q,\quad
 Q=10800-5040x-3252x^2+1256x^3+364x^4-80x^5-16x^6.
\]
Here are the Bernstein coefficient rows in increasing index order on the two indicated intervals (as written they are scaled by 12 for \(T\), and by 60 for \(Q\)):
\[
\begin{array}{c|r|l}
 & [u,v]&\text{scaled coefficients}\\\hline
 T&[-2,0]&480,1632,2576,2784,2496\\
 T&[0,2]&2496,2208,1424,384,96\\
 Q&[-2,0]&311040,472320,641728,764160,797568,748800,648000\\
 Q&[0,2]&648000,547200,394368,219648,76480,16000,0.
\end{array}
\]
The entries can be checked by expanding \(P(u+(v-u)y)=\sum_j p_jy^j\) and taking coefficient \(b_i=\sum_{j\leq i}p_j\binom{i}{j}/\binom{\deg P}{j}\). Since each basis function \(\binom{\deg P}{i}y^i(1-y)^{\deg P-i}\) is nonnegative and positive for \(0<y<1\), we have \(T>0\), \(Q>0\) for \(-2<x<2\), and \(Q\geq0\) at the endpoints. Squaring now proves the claim. The denominator \(\sqrt a+\sqrt d\) is positive: it could vanish only at \(x=-1\) by \(d-a=(1+x)K\), and there \(a=d=4\).

By the reverse triangle inequality, at \(x\ne-1\),
\[
 |\Phi_m(z)|\ \geq\ \frac{\big||D|-|A|\big|}{|C|}
 =\frac{K}{\sqrt a+\sqrt d}\ \geq\ 1,
\tag{2}
\]
with strictness for \(-2<x<2\). At a primitive cube root \(\zeta\), \(A(\zeta)=-2\zeta^2\), \(D(\zeta)=2\zeta^2\), and, differentiating numerator and denominator once,
\[
 \Phi_m(\zeta)=\frac{(8-6m)+(1-6m)\zeta}{-2-\zeta}.
\]
Its squared modulus is \(\big[(6m)^2-9(6m)+57\big]/3>1\). At the real endpoints, \(\Phi_m(1)=-1\) and \(\Phi_m(-1)=-5+4(-1)^m\). Thus \(\Phi_m\) has no boundary zero and (2) is strict except at \(1\), and also at \(-1\) when \(m\) is even.

## 2. Two-arc winding increments

On the open arc \(-2\pi/3<\theta<2\pi/3\), \(z=e^{i\theta}\), \(d>a\) because \(x>-1\). Therefore the ratio \(R_m=\Phi_{m+1}/\Phi_m\) has the form
\[
 R_m=z^3\,\frac{1+A/(z^{3m+3}D)}{1+A/(z^{3m}D)}.
\]
Each numerator and denominator in the fraction lies in the open right half-plane. The difference of their arguments gives a continuous argument of \(R_m/z^3\) in \((-\pi,\pi)\). On the complementary open arc \(2\pi/3<\theta<4\pi/3\) we have \(d<a\); now
\[
 R_m=\frac{1+z^{3m+3}D/A}{1+z^{3m}D/A},
\]
so the same argument convention gives a continuous argument of \(R_m\) in \((-\pi,\pi)\). At each junction \(\zeta^3=1\), the two correction ratios tend to the same \(R_m(\zeta)\). The latter has positive real part: putting \(b=6m\), the real inner product of \((8-b)+(1-b)\zeta\) and \((8-b-6)+(1-b-6)\zeta\) is \(b^2-3b+30>0\). Hence the principal correction arguments at the junctions agree. Travelling once around the circle, the argument variations of the two corrections cancel. The extra \(3\theta\) on the inner arc increases by \(4\pi\); the winding of \(R_m\) is 2. The argument principle shows \(N(\Phi_{m+1})-N(\Phi_m)=2\), where \(N\) counts the open-disk zeros with multiplicity.

To start, \(\Phi_0=-1+2z-2z^3\). Its real cubic \(z^3-z+1/2\) has just one real zero, which is less than \(-1\): both local extremal values are positive, and the value at \(-1\) is \(1/2\). The conjugate pair has squared modulus the positive number \(1/(2|\rho|)<1\) by the root product, where \(\rho<-1\) is the real zero. Thus \(N(\Phi_0)=2\) and \(N(\Phi_m)=2m+2\) for every \(m\geq0\).

## 3. Long tail and admissible pairs

Set \(N_0=n+1=3m+l+3\) and \(F_\tau(z)=\tau\Phi_m(z)+z^{N_0}\) for real \(\tau\geq1\). Rouché and (2) give \(N(F_\tau)=N(\Phi_m)\) for every \(\tau>1\). The only potential unit root at \(\tau=1\) besides 1 is \(-1\), which is a root exactly when \(m\) and \(N_0\) are both even. This is precisely the excluded case of \(m\) even and \(n\) odd. At \(z=1\), direct differentiation gives \(\Phi_m'(1)=-4m-4\), so \(\partial_z F_1(1)=N_0-4m-4>0\) by \(l>m+1\). The boundary root 1 is simple; its real local branch \(z(\tau)\) satisfies \(z'(1)=1/(N_0-4m-4)>0\) and hence is outside for \(\tau>1\) close to 1. No interior roots are lost as \(\tau\downarrow1\). Finally \(F_1=(1-z)H_{m,l}\); its single boundary zero is canceled. This proves the assertion for (1).

For an even \(k\leq n/2\), take \(m=k/2-1\), \(l=n-3m-2\). Then \(l>m+1\) follows from \(n\geq2k\). If \(n\) is even the parity hypothesis is automatic, and if \(n\) is odd and \(4\mid k\), then \(m\) is odd. The reciprocal polynomial sends \(k\) to \(n-k\). For even \(n\) the remaining odd counts are covered by Hare–Jankauskas Proposition 2.6 (the end counts \(1,n-1\)) and Theorem 2.9 (all others), which includes the small-degree cases as stated. This proves the theorem.