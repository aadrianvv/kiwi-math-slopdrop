# The Steklov spectrum determines a positive quadratic Fourier weight

Research draft, 17 December 2026; independently checked in draft. Let \(\Lambda=|D|\) on \(\mathbb S^1\), \(D=-i\,d/d\theta\), and let \(a>0\) be a real trigonometric polynomial with Fourier degree at most two. Within this class the spectrum of \(a\Lambda\) determines \(a\) up to a conformal change of disk coordinates and reflection. For degree exactly two, only a rotation/reflection is needed. In fact the weighted perimeter \(\int_0^{2\pi}a^{-1}\,d\theta\) and the first three Steklov zeta-invariants suffice.

This is the degree-two instance of the inverse weighted-circle problem stated by [Malkovich–Sharafutdinov](https://arxiv.org/abs/1404.2117) and [Jollivet–Sharafutdinov](https://arxiv.org/abs/1611.05919), not an inverse uniqueness theorem among all smooth weights or all planar domains. In physical domains with a disk conformal parametrization \(\Phi\) the weight is \(a=|\Phi'|^{-1}\) on the boundary. The basic spectral invariants \(Z_j=\operatorname{Tr}((a\Lambda)^{2j}-(aD)^{2j})\) and the weighted perimeter are classical; see the cited primary papers. The new reconstruction below uses the fact that the two Fourier half-lines communicate through a single edge when the bandwidth is two and an order comparison of beta averages for the perimeter. Targeted primary searches did not locate this exact finite-band uniqueness theorem.

## 1. Reconstruction data from three zeta-invariants

For degree two rotate to normalize \(a_2=B>0\), and write
\[
 a(\theta)=A+2\Re(z e^{i\theta})+2B\cos2\theta,\qquad
 x=|z|^2,\qquad y=\Re z^2 .
\]
Here \(A>0\). On the nonzero Fourier modes the traces can be evaluated from the finite truncations of \(L=|D|^{1/2}a|D|^{1/2}\) and \(LJ\), respectively, where \(J=\operatorname{sgn}D\). This follows by multiplying the finite matrices or directly comparing closed walks: the square-root weights around a closed walk produce exactly the product of the \(|D|\) indices, and multiplying by \(J\) gives their signed product. The zero mode gives no term. In the difference of even traces, all walks staying on one half-line cancel. The only edge between signs is \(1\leftrightarrow-1\), of weight \(B\); hence any fixed-order trace difference is already captured by a large enough finite truncation (e.g. truncation exceeding \(4j+1\) for \(Z_j\)).

On the positive half the block \(C\) has diagonal \(nA\), first offdiagonal \(\sqrt{n(n+1)}\,z\) or its conjugate, and second offdiagonal \(\sqrt{n(n+2)}\,B\). The negative block is its conjugate. Let \(M_j=(C^j)_{11}\), \(M_0=1\), and \(m(t)=\sum_{j\ge0}M_jt^j\) as a formal series (or for each finite truncation, a resolvent germ). Schur complements over the rank-one cross edge give the factors \(1-B^2t^2m(t)^2\) for \(I-tL\), and \(1+B^2t^2m(t)m(-t)\) for \(I-tLJ\), after extracting their within-half determinant factors; the two conjugate block resolvents have the same real diagonal moments. Take the even part of the difference of log determinants so that the within-half terms cancel. Setting \(E(t)=\sum_{j\ge1} Z_j t^{2j}/(2j)\), the resulting identity is
\[
 E(t)=-\tfrac12\log(1-4 B^2t^2 q(t)^2),\qquad
 q(t)=\frac{m(t)+m(-t)}{2(1+B^2t^2m(t)m(-t))}.
\]
Indeed the product of the positive-block and negative-block factors in the numerator is
\[
 (1-B^2t^2m(t)^2)(1-B^2t^2m(-t)^2)
 =(1+B^2t^2m(t)m(-t))^2-B^2t^2(m(t)+m(-t))^2 .
\]
All formal coefficients needed here stabilize in the finite truncations. As \(q(0)=1\), the first three \(Z_j\) give \(B^2=Z_1/4\), then the coefficients \(q_2,q_4\) uniquely by expanding (or taking the power-series square root with constant 1). These determine \(M_2=q_2+B^2\) and \(V_0=M_4+B^2A^2=q_4+3B^2M_2-B^4\).

Explicitly,
\[
\begin{split}
M_2&=A^2+2x+3B^2,\\
M_4&=A^4+22A^2x+54A^2 B^2+84AB y+16x^2+130B^2x+54B^4.
\end{split}
\]
For the second formula, \(M_4=\|C^2e_1\|^2\), whose first five coordinate entries (choosing the convention \(C_{n+1,n}=\sqrt{n(n+1)}z\)) are
\[
 M_2,\quad 3\sqrt2(Az+B\bar z),\quad
 \sqrt3(4AB+2z^2),\quad10Bz,\quad 3\sqrt5 B^2 .
\]
Thus the spectral data give \(B\), \(U=A^2+2x\), and
\[
 V=V_0-4U^2-65UB^2-54B^4
  =-6A^4+(3U-10B^2)A^2+84AB y .
\tag{1}
\]

## 2. Along the zeta data, a monotone comparison

Suppose there are two positive symbols with the same \(B,U,V\). If their \(A\)'s already agree, \(x,y\) are determined. Otherwise order the two \(r=A^2\) values as \(r_1<r_2\). On this interval use
\[
 A=\sqrt r,\quad x=(U-r)/2,\quad
 y=\frac{V+6r^2-(3U-10B^2)r}{84B\sqrt r}.
\tag{2}
\]
The endpoints satisfy \(x\ge0, |y|\le x\), and \(x\ge0\) all along the interval. Use the clipped \(\widetilde y(r)=\max(-x,\min(x,y))\) in intermediate formulas; it agrees with \(y\) at the endpoints. No positivity of intermediate trigonometric symbols is required.

On the unclipped portions, \(y'(r)>0\). Here are estimates proving this uniformly using feasibility only at \(r_1\). Write \(w=x/r\), \(b=B/\sqrt r\). The Fejér–Riesz factorization of the positive first symbol as \(|c_0+c_1e^{i\theta}+c_2e^{2i\theta}|^2\) gives
\[
 w(r_1)\le\tfrac12,\quad 0<b(r_1)\le\tfrac12,\qquad
 w(r_1)\le 4b(r_1)(1-2b(r_1))\ \text{if }b(r_1)\ge\tfrac13.
\]
Indeed the coefficient \(z=\overline c_0c_1+\overline c_1c_2\) gives \(x\le2|c_1|^2(|c_0|^2+|c_2|^2)\le A^2/2\). Also \(x\le (A-T)(T+2B)\) with \(T=|c_0|^2+|c_2|^2\ge2B\); when \(B/A\ge1/3\) this quadratic is decreasing for \(T\ge2B\), yielding the last bound. Both \(w\) and \(b\) decrease with \(r\). Thus \(w\le1/2\) throughout, and \(w\le4b(1-2b)\) wherever \(b\ge1/3\), since \(4b(1-2b)\) is decreasing in \(b\) on that range. When \(|y|\le x\), differentiation of (2) gives
\[
 y'\ge \frac{9-6w+10b^2-42bw}{84b}>0.
\]
For \(b\le1/3\) the numerator is at least \(6+10b^2-21b\ge1/9\). For \(1/3\le b\le1/2\) it is at least \(9-24b-110b^2+336b^3\), positive at \(1/3\) and increasing thereafter. Thus either \(|\widetilde y'|\le1/2\), or \(\widetilde y'>1/2\) (a.e.; on the clipped portions its derivative is \(\pm1/2\)). Put \(u^2=(x+\widetilde y)/2,\ v^2=(x-\widetilde y)/2\). In the first case, both \(u^2,v^2\) are nonincreasing to first order. In the second case \(u^2/x\) increases wherever \(x>0\), since
\[
 \frac{d}{dr}\frac{u^2}{x}
 =\frac{\widetilde y'+\widetilde y/(2x)}{2x}>0.
\tag{3}
\]

## 3. Perimeter separates the remaining parameter

At a positive endpoint, averaging the reciprocal over the independent signs of \(\cos\theta,\sin\theta\) gives a sum of nonnegative terms, corresponding to the even powers in the absolutely convergent geometric series. With \(s=\cos^2\theta\), arcsine probability \(d\beta(s)=ds/(\pi\sqrt{s(1-s)})\), and \(C_A(s)=A-2B+4Bs\), its \(n\)-th term after dividing perimeter by \(2\pi\) is
\[
 I_n=4^n\sum_{k=0}^n\binom{2n}{2k} u^{2k}v^{2(n-k)}
       \int_0^1 s^k(1-s)^{n-k} C_A(s)^{-2n-1}\,d\beta(s).
\tag{4}
\]
Endpoint positivity guarantees \(C_A(s)>2(u\sqrt s+v\sqrt{1-s})\) (use absolute \(u,v\), which leaves the sign average unchanged), and compactness justifies the expansion. Along the interpolation \(C_A>0\) everywhere, since \(A(r_1)>2B\) at the first endpoint; formula (4) defines the individual finite terms even if the geometric series is not valid at an intermediate parameter.

Each \(I_n\) is nonincreasing along the interval. It is increasing separately in \(u^2,v^2\), and decreasing in \(A\), by (4); this handles the first case above. For the second, the beta identity converts (4) into
\[
 I_n=\binom{2n}{n}x^n\,\mathbb E[\gamma_K],\qquad
 K\sim\mathrm{Bin}(n,u^2/x),\quad
 \gamma_k=\mathbb E_{\mathrm{Beta}(k+1/2,n-k+1/2)}
                [C_A(S)^{-2n-1}].
\]
The beta laws increase stochastically with \(k\) by monotone likelihood ratio, so \(\gamma_k\) decreases with \(k\) because \(B>0\). Hence increasing the binomial parameter in (3) decreases the average, while \(x\) decreases and \(A\) increases. All functions in (4) are absolutely continuous in \(r\), so the a.e. inequalities prove monotonicity. Continuity handles \(x=0\) at an endpoint. Finally \(I_0=\int C_A^{-1}\,d\beta\) decreases strictly with \(A\). The two positive symbols must therefore have strictly different perimeters, a contradiction. This proves uniqueness of \(A,x,y\); the recovered absolute values of \(\Re z,\Im z\) determine \(z\) up to sign and conjugation, realized by the rotation \(\theta\mapsto\theta+\pi\) and reflection.

For degree at most one, \(Z_1=0\) distinguishes it from exact degree two. A positive \(a=A+2\Re(z e^{i\theta})\) has perimeter \(2\pi/\sqrt{A^2-4|z|^2}\), and is of the form \(\lambda/|\phi'|\) on the circle for a disk automorphism \(\phi\), with \(\lambda=\sqrt{A^2-4|z|^2}\). This follows directly from the derivative of a Möbius map (and \(\phi\) is the identity for \(z=0\)). The covariance \(\Lambda(f\circ\phi)=|\phi'|(\Lambda f)\circ\phi\) follows by taking the normal derivative of the conformally pulled back harmonic extension. Thus perimeter determines the degree-at-most-one weights up to the stated conformal change, as claimed.
