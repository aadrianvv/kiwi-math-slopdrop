# Barnard's centered divided-difference width conjecture is false

**Theorem.** For any fixed \(M>0\) there is a real polynomial \(p\) of degree eight for which
\[
 M W[p] < 1 < \sqrt{100/99},
 \qquad
 W[\delta_{\sqrt{100/99}}p]>W[\delta_1p].
\]
Here \(W[q]\) is the width of the smallest vertical strip containing all complex roots of \(q\), and \(\delta_\lambda p(z)=(p(z+\lambda)-p(z-\lambda))/(2\lambda)\). Since \(W[p']\le W[p]\), this refutes the assertion at \(\lambda>W[p']\) in [Barnard, “Open problems and conjectures in complex analysis,” LNM 1435 (1990), pp. 4–5, Conjecture 5](https://www.math.ttu.edu/~rbarnard/Papers/Open_Problems_Conjectures_Complex_Analysis.pdf#page=5) ([publisher](https://doi.org/10.1007/BFb0087893)). Unlike the example of Barnard–Evans–FitzGerald cited in §2, which violates the unrestricted Conjecture 4 below the proposed cutoff, the violation here is arbitrarily far above the derivative-width and polynomial-width cutoffs in relative terms. It does not dispute the dyadic comparison or the decay at infinity reported there.

## 1. A polynomial perturbation and its first-order widths

Set \(t=3-2\sqrt2\), \(w=3+2\sqrt2\); thus \(w+t=6,\ wt=1\). Let
\[
 R(y)=2y^6+(8-2t)y^4+(10-2t)y^2+\frac{212}{105}-\frac{4t}{15}.
\]
For real \(\epsilon>0\), define the unique antiderivative with \(p_\epsilon(0)=0\) by
\[
 p_\epsilon'(z)=z^7+\epsilon R(-iz).
\]
The coefficients are real because \(R\) is even. All roots of \(p_\epsilon\) tend to zero as \(\epsilon\to0\): on each fixed circle around zero the perturbation tends uniformly to zero and the limiting polynomial is \(z^8/8\). Hence for all sufficiently small \(\epsilon>0\), \(MW[p_\epsilon]<1\).

Let \(D=d/dy\) and \(S_\lambda=\sin(\lambda D)/(\lambda D)\), interpreted by its finite Taylor expansion on polynomials. The difference operator on \(p_\epsilon\) is \(\sinh(\lambda\,d/dz)/(\lambda\,d/dz)\) applied to \(p'_\epsilon\). Under \(z=iy\) the operator becomes \(S_\lambda\), giving
\[
 i^{-7}\delta_\lambda p_\epsilon(iy)=A_\lambda(y)+i\epsilon B_\lambda(y),
 \qquad A_\lambda=S_\lambda(y^7),\quad B_\lambda=S_\lambda R.
\]
Direct expansion yields, writing \(A=A_1,\ B=B_1\),
\[
 A(y)=y^7-7y^5+7y^3-y=y(y^2-1)(y^2-t)(y^2-w),
 \qquad
 B(y)=2y^2(y^2-1)(y^2-t).
\]
Also \(A_\lambda(y)=\lambda^7 A(y/\lambda)\). All seven roots of \(A_\lambda\) are simple and real when \(\lambda>0\). For a root \(x\) of \(A\), expansion of the corresponding root of \(\delta_\lambda p_\epsilon\) about \(i\lambda x\) gives real part
\[
 \epsilon v(\lambda,x)+O_\lambda(\epsilon^2),\qquad
 v(\lambda,x)=\frac{B_\lambda(\lambda x)}{\lambda^6 A'(x)}.
 \tag{1}
\]
Indeed, the first-order correction to the root in the \(y\)-variable is \(-i\epsilon B_\lambda(\lambda x)/A_\lambda'(\lambda x)\), so the \(z\)-variable correction has the displayed positive sign. The seven expansions account for all roots.

Since \(B=2yA/(y^2-w)\), at \(\lambda=1\) the velocities are one at \(x=\pm\sqrt w\) and zero at the other five roots. This follows at \(x=\pm\sqrt w\) by factoring \(A=(y^2-w)C\), so \(A'(x)=2xC(x)=B(x)\). In particular
\[
 W[\delta_1p_\epsilon]=\epsilon+O(\epsilon^2).
 \tag{2}
\]

## 2. A strict, exact increase

Put \(\tau=\lambda^{-2}\). Scaling each monomial in \(R\) shows
\[
 \lambda^{-6}B_\lambda(\lambda x)
 =2 S_1(y^6)(x)+(8-2t)\tau S_1(y^4)(x)
 +(10-2t)\tau^2 S_1(y^2)(x)+\left(\frac{212}{105}-\frac{4t}{15}\right)\tau^3.
 \tag{3}
\]
Let \(\Delta(\tau)=v(\lambda,\sqrt w)-v(\lambda,\sqrt t)\). This cubic satisfies \(\Delta(1)=1\). To evaluate its linear term, differentiate (3) at \(\lambda=1\), using \(S_1(y^4)=y^4-2y^2+1/5\), \(S_1(y^2)=y^2-1/3\). The numerator of the derivative in (1) is
\[
 (-16+4t)Z^2-8Z-\frac{208}{105}-\frac{4t}{15},\qquad Z=x^2.
\]
At \(Z=t,w\), the relations \(Z^2=6Z-1\) and \(Z^3=35Z-6\) reduce the ratio to
\[
 \frac{(24t-104)Z+1472/105-64t/15}{56Z-8}.
\]
Taking the value at \(w\) minus the value at \(t\), the denominators have product \(512\), and the numerator of the difference is \((704/15)(1+t)(w-t)\). Since \((1+t)(w-t)=8(1-t)\), we obtain
\[
 \left.\frac{d}{d\lambda}\Delta(\lambda^{-2})\right|_{\lambda=1}
 = \frac{11}{15}(1-t)>0.
 \tag{4}
\]

For the stated fixed step, write \(\Delta(\tau)=d_6+d_4\tau+d_2\tau^2+d_0\tau^3\), using the terms of (3) in order. The difference operator on a linear numerator \(aZ+b\) over \(56Z-8\), evaluated at \(w,t\), equals \(-(a+7b)(w-t)/64\). Thus \(d_2>0\) from \(S_1(y^2)=Z-1/3\), and
\[
 -2<d_0=-\frac{7(w-t)}{64}\left(\frac{212}{105}-\frac{4t}{15}\right)<0
\]
because \(w-t<6\) and the positive parenthesis is less than three. With \(h=1-\tau\) the exact expansion is
\[
 \Delta(1-h)-1
 =\frac{11(1-t)}{30}h+(d_2+3d_0)h^2-d_0h^3.
\]
Here \(0<t<1/5\). For \(h=1/100\) the right side is strictly greater than \(h/4-6h^2>0\). Consequently (1) at \(\lambda=\sqrt{100/99}\) gives a difference of two real parts at least \(\epsilon\Delta(99/100)+O(\epsilon^2)\). By (2) this is larger than the entire earlier strip width for every sufficiently small \(\epsilon>0\). This proves the theorem.

**Source scope.** The proceedings were held in 1989 and the published chapter is dated 1990; later indexing/upload dates do not change the date of the statement. Barnard's §2 introduces an arbitrary polynomial and a real parameter before defining the width, and Conjecture 5 introduces no coefficient or zero-symmetry restriction. The construction above already has real coefficients. A targeted search by the exact statement, width inequality, and the title and three authors of §2 reference [11] found the original prior counterexample to Conjecture 4 as reported in that chapter, but no resolution of Conjecture 5. No degree-minimality or resolution of Conjecture 6 is asserted.