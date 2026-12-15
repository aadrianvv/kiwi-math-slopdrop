# Local rigidity for Blumenthal’s maximum-modulus problem at an unramified endpoint

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is a partial answer to [Hayman–Lingham, Problem 2.15 and update, PDF p. 29](https://arxiv.org/pdf/1809.07200#page=29). Let
$$
M_f(r)=\max_{|z|=r}|f(z)|,\qquad f^*(z)=\overline{f(\bar z)} .
$$
The question is whether equality of $M_f,M_g$ for all $r>0$ for entire functions forces equivalence, namely
$$
g(z)=\eta f(\xi z)\quad\text{or}\quad g(z)=\eta f^*(\xi z),\qquad |\eta|=|\xi|=1.
$$
See [Hayman–Tyler–White, *The Blumenthal conjecture*](https://doi.org/10.1090/conm/591/11833), [Csordas–Ortel–Smith, *The maximum modulus function of a polynomial*](https://doi.org/10.1080/17476939008814440), and [the MathOverflow discussion](https://mathoverflow.net/questions/421231/). The earlier articles could not be fully compared here. The Hayman–Lingham update credits Hayman–Tyler–White with the case of polynomials with at most four nonzero terms, and with a local result for entire functions real on the real axis under a nonvanishing constant and linear term hypothesis. Here we impose **no real-coefficient or term-count condition**, but the unramified-end hypothesis below is essential to the argument. A [separate polynomial case](MONODROMY.md) assumes doubly transitive monodromy instead.

**Theorem.** Suppose $f,g$ are nonzero functions of the form polynomial times exponential of a polynomial. If their maximum moduli agree along a sequence of positive radii tending to $0$, and the two lowest consecutive powers $z^m,z^{m+1}$ occur in $f$ (where $m=\operatorname{ord}_0 f$), then they are equivalent.

By Hadamard factorization this class is the class of nonzero finite-order entire functions with finitely many zeros. For polynomials, equality on a sequence tending to infinity also suffices if the leading and subleading coefficients of $f$ are nonzero: equality first identifies the degree $d$ and the leading modulus, then apply the theorem to $z^d f(1/z)$ and $z^d g(1/z)$. Thus the all-radii problem for polynomials of arbitrary degree has an affirmative answer whenever **either** end of the support begins with two adjacent exponents. The same applies after factoring out common monomials and a common power substitution $z\mapsto z^k$ when possible, since this simply changes the radius to $r^k$ and rotations lift. We do not settle the general polynomial or entire-function conjecture.

## From the maximum to a product of inverse branches

The leading asymptotics identify $m$ and the modulus of the leading coefficient. Divide out $z^m$ and normalize both constant terms to $1$; this preserves the equivalence question. Since $M_f(r)=1+|f'(0)|r+O(r^2)$ and likewise for $g$, the two linear coefficients now have the same positive modulus. By independent rotations assume both are $a>0$.

For small $r>0$ the maximizing point for $f$ is uniquely $z_f(r)=r e^{i\theta_f(r)}$, with $\theta_f$ real analytic at $0$ and $\theta_f(0)=0$. Indeed,
$$
r^{-1}\log |f(r e^{i\theta})|=a\cos\theta+O(r)
$$
extends real analytically to $r=0$; compactness puts the maximum near $0$ modulo $2\pi$, and the nondegenerate critical point continues uniquely. Hence $\log M_f(r)$ and $\log M_g(r)$ are real analytic at $0$ from the right, so equality on our sequence gives equality for all sufficiently small positive $r$.

The rational function
$$
P_f(z)=z f'(z)/f(z)
$$
is real at $z_f(r)$ by angular stationarity, and radial differentiation therefore gives
$$
t(r)=r\,\frac{d}{dr}\log M_f(r)=P_f(z_f(r))=P_g(z_g(r))=ar+O(r^2).
$$
Here the motion of the angle contributes zero by stationarity. Write $X(t),Y(t)$ for the local analytic inverses of $P_f,P_g$ at $0$. They are algebraic germs, and both vanish simply. For positive $t$ small their moduli coincide, since both are the corresponding maximizing radius. With the star acting on the Taylor coefficients this is the identity
$$
XX^*=YY^*. \tag{1}
$$

## A subgroup test for the zero branch

Take the simultaneous splitting field $L$ over $\mathbb C(t)$ of the four inverse equations associated to $P_f,P_f^*,P_g,P_g^*$, realized in the Puiseux field at $t=0$ (Newton–Puiseux). The operation of conjugating coefficients and fixing fractional powers of $t$ normalizes $L$ and acts by conjugation on $G=\operatorname{Gal}(L/\mathbb C(t))$. Write $H_U=\{\sigma\in G:\sigma U=U\}$ and $v$ for order in $t$, with $v(t)=1$.

For each $U\in\{X,X^*,Y,Y^*\}$ one has
$$
v(\sigma U)=\mathbf 1_{H_U}(\sigma). \tag{2}
$$
Indeed $P_f(\infty)\ne0$: it is a positive degree if $f$ is polynomial and infinity if the exponential factor is nonconstant. The same holds for the other three rational maps. Thus no inverse branch over $t=0$ can have a pole. One tending to zero must be the unique local inverse there, since the linear term is nonzero. This proves (2), allowing arbitrary ramification at the *other* preimages.

Apply $\sigma$ to (1) and take orders:
$$
\mathbf 1_{H_X}+\mathbf 1_{H_{X^*}}=
\mathbf 1_{H_Y}+\mathbf 1_{H_{Y^*}} .
$$
Conjugation gives equal orders within each pair and summation over $G$ makes all four orders equal. Moreover $H_Y\subseteq H_X\cup H_{X^*}$. A group cannot be the union of two proper subgroups: multiplying one member from each outside the other gives a contradiction. Applying this to the two intersections with $H_Y$ proves
$$
H_Y=H_X\quad\text{or}\quad H_Y=H_{X^*}.
$$

## Rigidity of the resulting coordinate change

Replace $f$ by $f^*$ if needed, so $H_Y=H_X$. By the Galois correspondence and $t=P_f(X)=P_g(Y)$ we have
$$
\mathbb C(X)=\mathbb C(t,X)=\mathbb C(t,Y)=\mathbb C(Y).
$$
Two generators of a rational function field are related by a Möbius transformation (degrees of inverse rational substitutions multiply to one). As both vanish at $0$, write $Y=cX/(1+bX)$; the leading moduli give $|c|=1$. If $b\ne0$, (1) gives
$$
(1+bX)(1+\bar b X^*)=1,\qquad
X^*=-\frac{bX}{\bar b(1+bX)} .
$$
Thus in every case $Y$ is a unimodular multiple of $X$ or $X^*$. Substituting into the inverse equations now yields, for example, $P_g(\gamma z)=P_f(z)$ if $Y=\gamma X$. Integrating the logarithmic derivatives with the normalized constant terms gives $g(\gamma z)=f(z)$, or the analogous reflected identity. Undoing the normalizations proves the theorem.

If the first positive exponent at the normalized origin is $e>1$, the zero branch splits into $e$ local Puiseux determinations. Positive valuation then no longer identifies a single stabilizer. The subgroup step above must not be applied to that situation without a further argument.
