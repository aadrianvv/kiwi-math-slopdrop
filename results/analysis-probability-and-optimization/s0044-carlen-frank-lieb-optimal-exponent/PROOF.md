# The optimal Carlen–Frank–Lieb exponent for any number of functions

Research draft, 17 December 2026; independently checked in draft; external review pending.

Carlen, Frank and Lieb, *Inequalities that sharpen the triangle inequality for sums of \(N\) functions in \(L^p\)*, Ark. Mat. **58** (2020), 57–69 ([arXiv:1902.04399](https://arxiv.org/abs/1902.04399)), proved a sharpened triangle inequality and asked how far its exponent can be increased, giving a necessary upper bound (3.8). Chen, de Dios Pont, Ivanisvili, Madrid and Wang ([arXiv:2605.05192](https://arxiv.org/abs/2605.05192), Theorems 1.2 and 1.4) reduced the optimal-exponent question to a scalar inequality and proved it for \(N=3,p\ge3\). We prove the exact exponent for every \(N\ge3\) and all real \(2\le p<\infty\). The proof gives a stronger reduction to a single one-small-coordinate family. Its last inequality is certified by one fixed polynomial with nonnegative integer coefficients after a rational change of variables, independent of \(N,p\).

This addresses their \(\Gamma_p\), equations (1.5), (1.7) and (3.8), and does not optimize the exponent for the different averaged-powers quantity \(\widetilde\Gamma_p\) in their Remark 3.2. Since \(\Gamma_p\le\widetilde\Gamma_p\) for \(p\ge2\), the estimate with \(\widetilde\Gamma_p\) holds at the same exponent but need not be optimal there. The separate matrix-coefficient inequality of Carbery, answered in [arXiv:2606.04116](https://arxiv.org/abs/2606.04116), does not provide the bound with this aggregate overlap. No new two-function result is claimed.

## 1. Exact statement

Let \(n\ge3\), \(2\le p<\infty\), \(q=n-1\), and \(s=p-1\). For \(f_1,\ldots,f_n\in L^p(X,\mu)\) not all zero, set
\[
 \Gamma=\frac{n\displaystyle\int
   \left(\binom n2^{-1}\sum_{i<j}|f_if_j|\right)^{p/2}d\mu}
   {\displaystyle\sum_j\|f_j\|_p^p},
 \qquad
 \beta=\frac{\log(q/(q-1))}
  {(p/2-1)\log((q+1)/(q-1))+\log(q/(q-1))}.
\]
Then
\[
 \boxed{\quad \left\|\sum_j f_j\right\|_p^p
 \le (1+q\Gamma^\beta)^s\sum_j\|f_j\|_p^p . \quad} \tag{1}
\]
In this form \(\beta\) is the largest admissible exponent. For \(p>2\), equality holds exactly when, almost everywhere on the union of the supports, the nonzero values have equal magnitudes and a common complex phase, and their number is almost everywhere the same member of \(\{1,n-1,n\}\). At \(p=2\) the estimate is the expansion of the square plus the triangle inequality on the cross terms; it is an identity for nonnegative functions.

## 2. Scalar reduction: only one small coordinate matters

For a nonnegative vector \(u=(u_i)\) with \(\sum u_i=1\), write \(P=\sum u_i^p\), \(Q_2=\sum u_i^2\), \(M=P^{-1/s}\), and
\[
 \gamma = n\left(\frac{1-Q_2}{nq}\right)^{p/2}P^{-1}.
\]
The pointwise inequality to be proved is \(M\le1+q\gamma^\beta\). For \(p=2\) it is an identity. Suppose now \(p>2\).

Hölder, with weights \(1/s\) and \(1-1/s\), gives
\[
 Q_2=\sum_i (u_i^p)^{1/s}u_i^{1-1/s}\le P^{1/s}=1/M.
\]
Consequently \(\gamma\ge ((M-1)/q)^{p/2}(M/n)^{p/2-1}\). The case \(M=1\) is immediate. For \(1<M\le q\) this lower bound suffices: substituting the definition of \(\beta\), the required comparison is
\[
 \frac{\log(q/(M-1))}{\log(n/M)}
 \ \ge\ \frac{\log(q/(q-1))}{\log(n/q)}.
\]
The left side is the average of the strictly decreasing \(x/(x-1)\) on \([M,n]\) under weight \(dx/x\), hence is at least the value with lower endpoint \(q\). For \(M<q\) the comparison is strict; equality at \(M=q\) requires equality in Hölder, hence exactly \(q\) equal positive coordinates.

For a remaining \(M\in(q,n)\), fix \(P\) and maximize \(Q_2\) under \(\sum u_i=1,\sum u_i^p=P\). A maximizer exists by compactness, and all \(n\) coordinates are positive since \(k\le q\) positive coordinates would force \(P\ge k^{1-p}\ge q^{1-p}\). The constraint gradients are independent, since the vector is not constant. The multiplier equation is \(2x=\lambda+\nu p x^{p-1}\) at each coordinate. There must be two distinct values, and subtracting their equations gives \(\nu>0\). The strictly concave function \(2x-\nu p x^{p-1}\) has at most two roots of a given horizontal level, and its derivative is strictly positive at the smaller root. If the smaller value occurred twice, the difference of those two coordinates would be a tangent direction to both constraints, with strictly positive second variation of the Lagrangian, contradicting the necessary condition for a constrained maximum. Thus, up to permutation, the maximizer is
\[
 u=\frac{(1,\ldots,1,t)}{q+t}, \qquad 0<t<1. \tag{2}
\]
For fixed \(M\) the right side \(1+q\gamma^\beta\) only gets smaller when \(Q_2\) increases, so it suffices to prove the inequality on (2). At the remaining \(M=n\) all \(u_i\) are equal and there is equality.

## 3. Monotonicity on the remaining family

On (2) put
\[
 D=q-1+2t,\quad Q=q+t,\quad z=t^s,\quad V=q+tz,\quad
 M=(Q^p/V)^{1/s},\quad
 \gamma=(q+1)^{1-p/2}D^{p/2}/V.
\]
Define \(A(t)=\log((M-1)/q)\) and \(B(t)=\log\gamma\). Both vanish at \(1\), \(B'(t)>0\) on \((0,1)\), and \(A(0)/B(0)=\beta\). Thus it suffices to show \(A'/B'\) increases: then \(A(t)/B(t)\) is the \(B'\)-weighted average of \(A'/B'\) over \([t,1]\), at least the average over \([0,1]\). Multiplying by \(B(t)<0\) gives \(A(t)\le\beta B(t)\), as required. Explicit differentiation gives
\[
 \frac{A'}{B'}=\frac1s\frac{M}{M-1}\frac D Q\frac1{1+r/q},
 \qquad r=\frac{z(1-t)}{1-z}.
\]
The logarithmic derivative of the right side is
\[
 \frac{q+1}{DQ}-\frac{r'}{q+r}
 -\frac{(1+a)q(1-z)}{Q V(M-1)},\qquad a=1/s. \tag{3}
\]
We give two upper bounds for the terms subtracted here.

First, \(r'=(s z(1-t)/(t(1-z))-z)/(1-z)\). If \(\mathcal L(x)=(1-x)/(-\log x)\) then \(\mathcal L(x)/\sqrt x\) is increasing with \(-\log x\), by \(\sinh u/u\). Since \(z\le t\), this implies
\[
 \frac{s z(1-t)}{t(1-z)}=\frac zt\frac{\mathcal L(t)}{\mathcal L(z)}
     \le \sqrt{z/t}=:w.
\]
Hence \(r'/(q+r)\le (w-z)/H\) for \(H=q(1-z)+z(1-t)\).

Second, set \(J=t(1-z)\). Since \(M=Q(1-J/Q)^{-a}\), binomial expansion and the successive coefficient ratios \((a+k)/(k+1)\ge(a+1)/2\) for \(k\ge1\) give
\[
 M-1\ge Q-1+\frac{aJ}{1-(1+a)J/(2Q)}. \tag{4}
\]
By convexity of \(x^s\) we have \(a\le a_0=(1-t)/(1-z)\le1\). The ratio of \(1+a\) to the right side of (4) is increasing for \(0\le a\le a_0\). Indeed, with \(b=J/(2Q)\), \(h=1-(1+a)b\), its derivative has the sign of
\[
 Q-1 + J[-1+(1-a^2)b]/h^2 .
\]
Here \((1+a)J\le t(2-t-z)\le1\) and \(Q\ge2\), giving \(h\ge3/4\); and \(Q-1\ge2t,\ J\le t\), which prove positivity. Replacing \(a\) by \(a_0\) after applying (4) bounds the last term of (3) above by
\[
 \frac{q(2-t-z) B_0}{Q V L_0},\qquad
 B_0=2Q-t(2-t-z),\qquad L_0=(Q-1)B_0+2Q t(1-t).
\]
Thus the logarithmic derivative (3) is at least
\[
 \frac{q+1}{DQ}-\frac{w-z}{H}-\frac{q(2-t-z) B_0}{Q V L_0}. \tag{5}
\]

## 4. A fixed coefficient certificate for (5)

All displayed denominators are positive for \(q\ge2\), \(0<t<1\), \(0<w<1\), \(z=tw^2\). The numerator of (5) over their common denominator \(D Q H V L_0\) is
\[
 \mathscr P=(q+1)H V L_0-(w-z)D Q V L_0-q(2-t-z) B_0 D H. \tag{6}
\]
The following finite identity/positivity check uses only polynomial expansion and binomial coefficients. Put \(q=2+A\), \(t=X/(1+X)\), \(w=Y/(1+Y)\), \(z=tw^2\). Multiply (6) by \((1+X)^8(1+Y)^6\). This produces a polynomial of degree at most \(5\) in \(A\); for each \(A^k,\ 0\le k\le5\), it has exactly the 54 monomials \(X^iY^j\) for \(0\le i\le8,\ 0\le j\le5\), all with positive integer coefficients. The minimum coefficients in the six groups are \(16,56,76,50,16,2\), respectively. For reproducibility:

~~~python
from math import comb
from collections import defaultdict
from sympy import Poly, symbols

t, w, A = symbols("t w A")
q = 2 + A
z = t*w**2
D, Q, V = q - 1 + 2*t, q + t, q + t*z
H = q*(1-z) + z*(1-t)
B0 = 2*Q - t*(2-t-z)
L0 = (Q-1)*B0 + 2*Q*t*(1-t)
P = Poly((q+1)*H*V*L0 - (w-z)*D*Q*V*L0
         - q*(2-t-z)*B0*D*H, t, w, A)
assert tuple(P.degree(x) for x in (t,w,A)) == (8,6,5)

C = defaultdict(int)
for (i,j,k), b in P.terms():
    for r in range(9-i):
        for s in range(7-j):
            C[i+r,j+s,k] += int(b)*comb(8-i,r)*comb(6-j,s)
C = {key:v for key,v in C.items() if v}
assert set(C) == {(i,j,k) for i in range(9)
                  for j in range(6) for k in range(6)}
assert [min(C[i,j,k] for i in range(9) for j in range(6))
        for k in range(6)] == [16,56,76,50,16,2]
~~~

Since \(A,X,Y\ge0\) and the constant coefficient is positive, (5) is strictly positive on the open range. This completes the monotonicity proof. In particular (2) is strict for \(0<t<1\), so the equality cases in the scalar inequality are precisely the vectors having \(1,q,\) or \(n\) equal positive coordinates.

## 5. Lifting to functions, with sharpness

Replace \(f_j\) by \(|f_j|\) and apply the homogeneous scalar inequality pointwise. Write \(J(x)=\sum_j |f_j(x)|^p\), and use the probability measure \(J\,d\mu/\int J\) on its positive set. The local overlap
\[
 \gamma(x)=\frac{n}{J(x)}
 \left(\binom n2^{-1}\sum_{i<j}|f_i(x)f_j(x)|\right)^{p/2}
\]
lies in \([0,1]\) because the average of the pair products is bounded by \(n^{-1}\sum |f_j|^2\le (J/n)^{2/p}\). Its average is \(\Gamma\). The scalar bound is \((\sum |f_j|)^p\le J(1+q\gamma^\beta)^s\).

The map \(x\mapsto(1+q x^\beta)^s\) is concave on \([0,1]\), as in Chen et al., Lemma 2.6. For completeness \(\beta^{-1}=1+\kappa(p-2)\), with \(\kappa=\log((q+1)/(q-1))/(2\log(q/(q-1)))>q/(q+1)\) since
\[
 \log(1+2v)-\frac{2(1+v)}{1+2v}\log(1+v)>0,\quad v=1/(q-1)>0
\]
(the left side vanishes at zero and its derivative is \(2\log(1+v)/(1+2v)^2\)). Thus \(\beta\le(q+1)/(1+qs)\), strictly for \(p>2\). The second derivative has the sign of \(\beta-1+q x^\beta(s\beta-1)\), nonpositive on \([0,1]\), strictly negative on \((0,1]\) if \(p>2\). Jensen now proves (1). Equality for \(p>2\) requires the local scalar equality, equality in the pointwise triangle comparison, and \(\gamma\) almost everywhere constant under this probability measure. The three allowed scalar multiplicities give distinct \(\gamma\) values \(0,(q+1)^{1-p/2}(q-1)^{p/2}/q,1\), proving the stated classification.

Finally use \(q\) copies of one nonzero indicator of finite measure and one identically zero function. This is the endpoint \(t=0\), with \(0<\gamma<1\), and it attains equality exactly at \(\beta\). An increase in the exponent strictly decreases the right-hand side. This recovers the original sharpness test (here in a single-cell form) and proves optimality for every finite \(n,p\) in the stated range.

[Standalone replay of the finite coefficient check](coefficient-certificate.py).
