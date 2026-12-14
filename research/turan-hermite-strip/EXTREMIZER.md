# The exact extremizer for the first Hermite coefficients

**Companion research draft.** Proposed proof, pending independent specialist review. Use the physicists' Hermite coefficients and minimum zero height \(R\) from [the strip problem](PROOF.md).

**Theorem.** For every sufficiently large even \(n\), among complex polynomials of degree at most \(n\) with \(b_0=b_1=1\), there is a unique maximizer of \(R(f)\). It has the form
\[
 f(x)=C\big((x-a)^2+R^2\big)^{n/2},\qquad
 C>0,\quad a=1-R+O(1/n),\quad R=n/4-1/n+O(n^{-2}).
\]
It automatically has \(b_2=1/2\). Thus the extremizer and value are unchanged if we prescribe the third coefficient as well, or if we require real coefficients. The exact parameters can be characterized locally: besides the normalization \(b_0=1\), solve \(b_1=1,\ b_2=1/2\) in this two-parameter family with \(n/(2R)\) close to \(2\) and \((1-a)/R\) close to \(1\).

## 1. Centered coordinates

Write \(E\) for integration against \(\pi^{-1/2}e^{-t^2}\,dt\). For a polynomial with roots \(r_i\) of nonzero imaginary part, repeated with multiplicities, let
\[
 q_i=\frac1{1-r_i},\quad u_i=nq_i,\quad
 g(t)=e^{-2t}\prod_i(1+q_i t),\qquad
 \langle h\rangle=E[hg]/E[g].
\]
One may pad the list with zeros \(q_i=0\) up to length \(n\), discarding these when reconstructing the polynomial. Since \(f(1+t)e^{-(1+t)^2}=f(1)e^{-1}g(t)e^{-t^2}\), the coefficient conditions after scaling to \(b_0=1\) are
\[
 b_1=1\iff\langle t\rangle=0,\qquad
 b_2=1/2\iff \langle t^2\rangle=1/2\quad\text{when }b_1=1.
\]
Indeed \(b_1\) is the normalized first moment of \(x\), and \(b_2\) is half the normalized moment of \(x^2-1/2\). We will only normalize when \(E[g]\ne0\).

For \(\tau>0\), a height at least \(n/(2\tau)\) is equivalent to
\[
 u_i\in D_{s_i}(\tau)=\{u: |u-i s_i\tau|\le\tau\},\qquad s_i\in\{1,-1\}
 \tag{1}
\]
for some choice of signs. Indeed \(|\operatorname{Im}r_i|=n|\operatorname{Im}u_i|/|u_i|^2\) for nonzero \(u_i\).

## 2. A strictly concave maximum with fixed signs

For \(|u_i|\le6\) and large \(n\), the following estimates hold uniformly:
\[
 \begin{split}
 F(u):=2\langle t\rangle&=L+O(n^{-1}),\qquad L=\sum_i q_i-2,\\
 \partial_i F&=1/n+O(n^{-2}),\\
 \partial_i\partial_j F&=
 \begin{cases} O(n^{-3})&i\ne j,\\ O(n^{-2})&i=j.\end{cases}
 \end{split}
 \tag{2}
\]
Here \(\partial_i\) is the complex derivative in \(u_i\). To see this, let \(Z(v)=E[e^{vt}g(t)]\) for \(|v|\le1\). Then
\[
 Z(v)=\exp((v+L)^2/4)+O(n^{-1}),
\]
uniformly bounded away from zero. This also holds with any fixed one or two factors omitted, using the same \(L\), and with a fixed power of \(t\) inserted on both sides (on the right differentiate the leading term in \(v\)). Indeed telescoping the replacement \(1+q_i t\to e^{q_i t}\) costs \(O(n^{-1}|t|^2e^{6|t|})\) in the product, and omissions cost \(O(n^{-1}|t|e^{6|t|})\). The same estimates hold on a slightly larger bounded domain.

Since differentiating the product in \(u_i\) omits its \(i\)-th factor and inserts \(t/n\), we obtain
\[
 \partial_i\log Z=\frac{v+L}{2n}+O(n^{-2}),\qquad
 \partial_i\partial_j\log Z=\frac1{2n^2}+O(n^{-3})\quad(i\ne j).
\]
For the second formula subtract the square of the Gaussian mean from the second moment; the variance is \(1/2\). The diagonal is \(O(n^{-2})\) since \(\partial_i^2 Z=0\). As \(F=2\partial_v\log Z(0)\), Cauchy's estimate in \(v\) proves (2).

Fix signs and \(1\le\tau\le3\). The maximum of \(\operatorname{Re}F\) on the product of disks in (1) is unique. In fact, by (2), increasing the real part of one coordinate at fixed imaginary part strictly increases the objective. Hence every maximizing coordinate is on the right semicircle
\[
 u_i=\tau(i s_i+e^{i\theta_i}),\qquad |\theta_i|\le\pi/2.
\]
The derivative in \(\theta_i\) is \(-(\tau/n)\sin\theta_i+O(n^{-2})\). This excludes the endpoints and forces every maximizing angle to be \(O(1/n)\). On the whole box \(|\theta_i|\le1/4\), the diagonal of the Hessian is \(-(\tau/n)\cos\theta_i+O(n^{-2})\), and its off-diagonal entries are \(O(n^{-3})\). The Hessian is negative definite by strict diagonal dominance. This proves uniqueness.

Take precisely \(n/2\) signs of each type. By permutation symmetry within each type and conjugation exchanging them, the unique maximizer has \(n/2\) copies each of
\[
 u=\tau(i+e^{i\theta})\quad\text{and its conjugate},\qquad |\theta|=O(1/n).
\]
In particular \(F\) is real there. The maximum value is continuous in \(\tau\) by scaling the compact domain, and is \(\tau-2+O(n^{-1})\) by (2). Thus for some \(\tau_*\in[1,3]\) the maximum is zero. The maximizing polynomial, normalized to \(b_0=1\), is a power of a positive real quadratic as in the theorem, with height \(R_*=n/(2\tau_*)\) and \(b_1=1\).

**Translation gives the third coefficient.** Replacing this polynomial by \(f(x+s)\), \(s\) real, preserves its height and its balanced signs. Thus the normalized Gaussian mean of \(x\) has a maximum at \(s=0\). Its derivative there, by the quotient rule and integration by parts, is
\[
 \frac{\int_{\mathbb R}(x-1)f'(x)e^{-x^2}\,dx}
 {\int_{\mathbb R}f(x)e^{-x^2}\,dx}=2\langle t^2\rangle-1.
\]
Consequently \(\langle t^2\rangle=1/2\).

## 3. Locating the balanced optimum

Suppose \(R(f)\ge n/6\) and \(\langle t\rangle=0\), and let \(S_k=\sum_i q_i^k\). By (2), \(L=O(1/n)\); the exponential replacement in its proof gives \(\langle t^2\rangle=1/2+O(n^{-1})\) and \(\langle t^3\rangle=O(n^{-1})\). On the real axis,
\[
 Q(t):=g'(t)/g(t)=L-S_2t+S_3t^2+O(n^{-3}|t|^3).
\]
In fact each nonzero term \(1/(1+t-r_i)\) has remainder \(-q_i^3t^3/(1+t-r_i)\) after the quadratic terms, and the denominator has modulus at least \(n/6\). Products against \(g\) can be integrated in absolute value with any fixed polynomial weight at uniform cost since \(|g(t)|\le e^{8|t|}\). Integration by parts gives \(\langle Q\rangle=2\langle t\rangle=0\), whence
\[
 S_1=2-S_3/2+O(n^{-3}). \tag{3}
\]
When also \(\langle t^2\rangle=1/2\), the identity \(\langle t Q\rangle=2\langle t^2\rangle-1=0\) gives \(S_2=O(n^{-3})\).

Apply this to the balanced optimum. There
\[
 S_2=-(2\tau_*^2/n)\sin\theta(1+\sin\theta),
\]
so \(\theta=O(n^{-2})\). Thus \(S_1=\tau_*+O(n^{-4})\) and \(S_3=-2\tau_*^3/n^2+O(n^{-4})\). Formula (3) yields
\[
 \tau_*=2+8/n^2+O(n^{-3}),\qquad
 R_*=n/4-1/n+O(n^{-2}).
\]
The real center of the pair satisfies \(1-a=R_*\cos\theta/(1+\sin\theta)=R_*+O(n^{-1})\).

## 4. Unbalanced competitors cannot tie

Let \(f\) satisfy \(b_0=b_1=1\) and \(R(f)\ge R_*\), with arbitrary complex coefficients and degree at most \(n\). Put \(h=\tau_*/n\); assign signs as in (1), arbitrarily for padded zeros. Then
\[
 \delta_i=h-\operatorname{Re}q_i\ge0,\qquad
 |q_i-h(1+i s_i)|^2\le 2h\delta_i.
\]
By (3), \(\sum\delta_i=nh-\operatorname{Re}S_1=O(n^{-2})\), so
\(\sum|q_i-h(1+i s_i)|=O(n^{-1})\) by Cauchy–Schwarz. Since \(\operatorname{Re}(1\pm i)^3=-2\), it follows that \(\operatorname{Re}S_3=-2nh^3+O(n^{-3})\). Returning to (3),
\[
 \sum\delta_i=nh-2-nh^3+O(n^{-3})=O(n^{-3}).
\]
No padded zero is possible. Cauchy–Schwarz now gives \(\sum|q_i-h(1+i s_i)|=O(n^{-3/2})\). Also \(\operatorname{Im}S_1=O(n^{-2})\) by (3). Therefore \(h|\sum s_i|=O(n^{-3/2})\), which forces exact balance for large \(n\). The unique maximum proved in §2 now applies because \(\operatorname{Re}F=0\). The polynomial is uniquely determined up to the already fixed normalization.

Finally, to see the stated local characterization, in the repeated-pair family \(\langle t\rangle=0,\ \langle t^2\rangle=1/2\) makes the same translation derivative vanish. At fixed \(\tau\), translation varies \(\theta\) with nonzero speed near zero, so this is stationarity in the common conjugate angle. Strict concavity there forces the balanced maximum, since that maximum lies on this same one-dimensional line of angles. Its value is strictly increasing in \(\tau\in[1,3]\): the disks are nested, and the unique maximizer for the larger parameter lies on their boundaries away from the common tangency \(0\), hence is unavailable at the smaller one. This proves local uniqueness of the parameters.
