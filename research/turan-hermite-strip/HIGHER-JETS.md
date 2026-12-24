# Fixed Hermite jets: the sharp slope and its logarithmic decay

**Companion research draft.** Proposed proof, pending independent specialist review. Use [the strip problem](PROOF.md) for notation and the historical questions. This is a quantitative refinement for one specified family of coefficient lists.

Let \(R_m(n)\) be the supremum of the minimum absolute imaginary part of a zero among polynomials of degree at most \(n\) whose physicists' Hermite coefficients satisfy \(b_j=1/j!\) for \(0\le j\le m\), with \(m\ge1\). Take either real or complex polynomials.

**Theorem.** For the two closed tangent disks
\[
 K=\{w\in\mathbb C: |\operatorname{Im}w|\ge |w|^2\},
\]
put
\[
 T_m=\max\left\{\int_K\operatorname{Re}w\,d\mu:
 \mu\text{ a conjugation-invariant probability},\
 \int_K w^j\,d\mu=0\ (2\le j\le m)\right\}.
\]
Then
\[
 \lim_{n\to\infty}\frac{R_m(n)}n=\frac{T_m}2,\qquad
 T_m\sim\frac{\pi}{2\log m}\quad(m\to\infty).
 \tag{1}
\]
In particular the iterated limit of \(R_m(n)\log m/n\) is \(\pi/4\), **first** \(n\to\infty\) with \(m\) fixed, **then** \(m\to\infty\). No simultaneous-growth assertion is intended.

The first optimization is finite dimensional: one can use at most \(m+1\) conjugate pairs by the convex hull theorem in \(\mathbb R^m\), applied to \((\operatorname{Re} w^j)_{j=1}^m\). Also \(T_1=T_2=1/2\), witnessed by \((1\pm i)/2\) with equal weights; \(T_3<1/2\) since these are the only points of maximal real part and the third moment then fails. We will obtain positivity for every \(T_m\) already in §1.

## 1. Necessary moments of reciprocal roots

Fix \(m\). Suppose a polynomial of degree \(\le n\) with the stated coefficients has all roots \(r_i\) at heights \(\ge cn\) for a fixed \(c>0\). Write
\[
 w_i=-n/r_i,\qquad f(x)/f(0)=P(x)=\prod_{i=1}^n(1+w_i x/n),
\]
padding \(w_i\) with zeros. Then \(cw_i\in K\). Define the log coefficients
\[
 \lambda_k=\frac{(-1)^{k+1}}{k n^k}\sum_i w_i^k,\quad
 v=(\lambda_1-2,\lambda_2,\ldots,\lambda_m),\qquad
 D_j=B_j-B_0/j!\quad(1\le j\le m),
\]
where \(B_j\) are the Gaussian Hermite coefficient functionals of [§1 of the main proof](PROOF.md). We have \(D_j(P)=0\) and \(D_j(e^{2x})=0\).

Here \(\lambda_k=O_{k,c}(n^{1-k})\), and \(\lambda_1=2+O_c(n^{-1})\) by the exponential replacement in [§3 of the main proof](PROOF.md) with \(8\) replaced by \(1/c\): the first two Gaussian coefficients must be equal. We claim
\[
 \|v\|=O_{m,c}(n^{-m}). \tag{2}
\]
Indeed, under the Gaussian functionals,
\[
 P(x)=e^{2x}\left(1+\sum_{k=1}^m v_k x^k\right)
       +O_{\rm int}\big(\|v\|^2+n^{-m}\big).
\]
The error notation bounds the integral of its absolute value against \(e^{-x^2}\) times any fixed absolute polynomial weight, with constants depending on that weight, \(m,c\). On \(|x|\le n^{1/(2m+2)}\), the log expansion has remainder \(O_{m,c}(n^{-m}|x|^{m+1})\), and the nonconstant correction to \(2x\) is uniformly small, so exponentiation gives the estimate by Taylor's theorem. Outside this interval, use \(|P(x)|\le e^{|x|/c}\) and the Gaussian tail.

The \(m\)-square matrix \(L_{jk}=D_j(x^k e^{2x})\), \(1\le j,k\le m\), is invertible. If \(U=\sum_{k=1}^m v_k x^k\) is in its kernel, subtract \(B_0(e^{2x}U)/B_0(e^{2x})\) from \(U\). The resulting polynomial is orthogonal to every polynomial of degree \(\le m\) against \(e^{-(x-1)^2}dx\), so is zero. Since \(U(0)=0\) we have \(v=0\). Consequently \(\|v\|\ll\|v\|^2+n^{-m}\), proving (2) since \(v=o(1)\).

The empirical moments \(n^{-1}\sum_i w_i^j\) now tend to \(2\) for \(j=1\) and to zero for \(2\le j\le m\). Symmetrizing the empirical measure of \(cw_i\) by conjugation and taking a weak limit gives \(2c\le T_m\). This proves the upper bound in (1), and the construction in [the main proof](PROOF.md) shows \(T_m>0\).

## 2. Converting the moment bound into exact coefficients

Take \(0<c<c'=T_m/2\). Scale a symmetric finitely supported maximizing measure by \(w\mapsto w/c'\). The new measure has first moment \(2\), higher moments through \(m\) zero, and every nonzero atom is **interior** to
\(K_c=\{w:|\operatorname{Im}w|\ge c|w|^2\}\). We can require at least \(m\) distinct upper-half-plane atoms: average several dilates by distinct positive factors sufficiently close to \(1\) and having average \(1\). This preserves all the required moments and the strict inclusions. Denote the resulting measure by \(\nu\).

For each conjugate pair round the mass of each member down to a multiple of \(1/n\), filling leftover mass at zero. For large \(n\) all original nonzero pairs survive. The real moment map of orders \(1,\ldots,m\) is a submersion in the locations of \(m\) of the upper atoms, moving their conjugates with them, at the original masses and locations. Indeed a real linear dependence of its differential would give
\(\sum_{j=1}^m j a_j w^{j-1}=0\)
at all \(m\) selected atoms, since both real and imaginary perturbations are allowed and the masses are positive. All coefficients would vanish. Choose \(m\) real coordinates giving a nonsingular minor. The implicit function theorem with the masses as additional parameters therefore realizes every nearby moment vector continuously, with locations tending to the originals when the masses and targets tend to their original values.

For \(u\) in any fixed bounded ball of \(\mathbb R^m\), prescribe
\[
 \lambda_1=2+n^{-m}u_1,\qquad
 \lambda_k=n^{-m}u_k\quad(2\le k\le m).
\]
Equivalently the required empirical moments are \((-1)^{k+1}k n^{k-1}\lambda_k\), within \(O(1/n)\) of those of \(\nu\), uniformly on the ball. Use the preceding realization with rounded masses to obtain the real polynomial \(P_{n,u}=\prod_i(1+w_i x/n)\) of degree at most \(n\), continuously depending on \(u\). All nonzero \(w_i\) stay in \(K_c\), so its zero heights are at least \(cn\).

Expanding the log by one more term as in §1 yields, uniformly on bounded balls under the same Gaussian integrals,
\[
 n^m(P_{n,u}(x)-e^{2x})\longrightarrow
 e^{2x}\left(\sum_{k=1}^m u_kx^k+
 \frac{(-1)^{m+2}}{m+1}x^{m+1}\int w^{m+1}\,d\nu\right).
\]
Indeed the next log remainder on that central interval is \(O(n^{-m-1}|x|^{m+2})\), and the squared correction integrates to \(O(n^{-2m})\). Thus \(G_n(u)=n^m(D_j(P_{n,u}))_{j=1}^m\) converges uniformly to an affine map with linear part \(L\). On the closed unit ball about its limiting zero, \(u\mapsto u-L^{-1}G_n(u)\) is eventually a continuous self-map. Brouwer's theorem gives a zero of \(G_n\). Finally divide by \(B_0(P_{n,u})=e+o(1)\). This proves the real lower bound, hence the first part of (1) in both fields.

## 3. Upper bound on the moment optimum

Each harmonic moment vector at a point inside either disk is an average of boundary vectors by the Poisson formula. Thus we can use a symmetric maximizing measure on the boundary, taking a finite one by convexity. The nonzero boundary points are \(1/(t\pm i)\), \(t\in\mathbb R\). Combine the masses of each conjugate pair into a measure \(\sigma\) on \(\mathbb R\), of total mass at most \(1\). Set
\[
 V(z)=\int\frac{t-z}{1+(t-z)^2}\,d\sigma(t).
\]
This averages the two kernels \(1/(t\pm i-z)\), so \(V(z)=T_m+O(z^m)\) at zero. In \(|\operatorname{Im}z|<1-\epsilon\), for fixed \(0<\epsilon<1/4\), we have \(|V|\le1/\epsilon\). Mapping this narrower strip to the disk by \(\tanh(\pi z/(4(1-\epsilon)))\) and using Schwarz's lemma with multiplicity \(m\) gives
\[
 |V(s)-T_m|\le (1+1/\epsilon)\,
 \left|\tanh\frac{\pi s}{4(1-\epsilon)}\right|^m
 =o(1/\log m)
\]
uniformly for real \(|s|\le D=(1-2\epsilon)(2/\pi)\log m\). Indeed the distance of the absolute hyperbolic tangent from \(1\) is at least \(m^{-(1-2\epsilon)/(1-\epsilon)}\).

Average over this interval against the probability density \((1-s/D)/(\pi\sqrt{D^2-s^2})\). For \(z=t+i\) the average of \(1/(z-s)\) is
\[
 \frac1D\left(1-\sqrt{\frac{z-D}{z+D}}\right),
\]
using the square root of positive real part. This follows from the arcsine transform \(1/\sqrt{z^2-D^2}\) with the branch asymptotic to \(1/z\) for its reciprocal; substituting \(s=D\cos\theta\) and then \(\tan(\theta/2)\) gives that transform. Taking real parts, the average of the kernel in \(V\) is at most \(1/D\) at every \(t\). Thus \(T_m\le 1/D+o(1/\log m)\), proving the upper asymptotic on letting \(\epsilon\downarrow0\).

## 4. Dual form and continuation through a gap

For a real polynomial \(P(w)=w+\sum_{j=2}^m a_j w^j\) set \(M=\max_{w\in K}\operatorname{Re}P(w)\). We have
\[
 T_m=\inf_P M. \tag{4}
\]
One inequality follows by averaging against a feasible measure. For the other, strictly separate \((T_m+\delta,0,\ldots,0)\), \(\delta>0\), from the convex hull of the real moment vectors. The separating functional, oriented to be larger at this point, has positive first coefficient since \((T_m,0,\ldots,0)\) is feasible. Normalize that coefficient to \(1\) and let \(\delta\downarrow0\).

Fix such a polynomial. Since \(M\ge T_m>0\), the rational function
\[
 H(z)=1-\frac{P(1/z)}M=1-\frac1{Mz}+O(z^{-2})
\]
has real coefficients and \(\operatorname{Re}H\ge0\) on \(|\operatorname{Im}z|\ge1\). The only possible pole is at zero, of order at most \(m\). We prove that, uniformly in \(P\), the real part remains at least \(-o(1)\) outside a thin rectangle with horizontal half-length just above \((2/\pi)\log m\).

Write \(z=x+iy\), and put
\[
 A=\operatorname{Re}H(2i)>0,\quad B=|H(2i)|,\quad
 b=1+\epsilon,\quad k=\frac{\pi}{2(1+3\epsilon/2)},\quad
 X=(1+2\epsilon)\frac2\pi\log m,\quad
 Y=(1+3\epsilon)\frac2\pi\log m .
\]
All constants below may depend on the fixed \(\epsilon\in(0,1/4)\), never on \(P,m\). In \(y>1\) the half-plane Schwarz lemma gives
\[
 \left|\frac{H(z)-H(2i)}{H(z)+\overline{H(2i)}}\right|
 \le\left|\frac{z-2i}{z}\right|.
\]
In particular
\[
 |H(z)-H(2i)|\le A|z|^2/(y-1),\qquad
 \operatorname{Re}H(it)\ge A/(t-1)\quad(t\ge2).
 \tag{5}
\]
For the first use \(1-|1-2i/z|\ge 2(y-1)/|z|^2\); the second is the corresponding lower Harnack inequality. Conjugation gives the reflected bounds. On \(y=\pm b\) this bounds \(|H|\) by \(C B(1+x^2)\) and \(|\operatorname{Re}H|\) by \(C A(1+x^2)\). We must keep these two normalizations separate.

**First passage, logarithmic size.** On the disk \(|w+i/2|\le1/8\), \(z=1/w\) has bounded modulus and \(y-1\) bounded below by a positive constant. Thus (5) bounds the polynomial \(H(1/w)\) there by \(CB\). Taylor coefficient bounds about \(-i/2\) show
\[
 |H(z)|\le CB(m+1)8^m\qquad (x\ge2),
\]
because \(|1/z+i/2|\le1\). In \(x\ge2,\ |y|\le b\), the subharmonic function \(\log|H(z)/(C B z^2)|\) is nonpositive on the horizontal sides for large enough \(C\), at most \(C'm\) on the left, and tends to \(-\infty\) at the right. Since \(\cos(ky)\) has a positive minimum on \([-b,b]\), comparison with the harmonic function
\[
 C''m e^{-k(x-2)}\cos(ky)
\]
gives \(|H|\le C B(1+x^2)\) for \(x\ge X,\ |y|\le b\), using \(m e^{-kX}=o(1)\). The comparison is just the maximum principle on successively longer rectangles.

**Second passage, real part.** On \(x\ge X,\ |y|\le b\), put
\[
 W(z)=C B(1+X^2)e^{-k(x-X)}\cos(ky).
\]
With sufficiently large constants the maximum principle now gives
\[
 -W(z)\le\operatorname{Re}H(z)
 \le C' A(1+x^2-y^2+b^2)+W(z).
 \tag{6}
\]
The first passage controls the left side of the rectangle, (5) the horizontal sides, and \(H(\infty)=1\) the remote end. Both comparison functions are harmonic. The identical bounds hold with \(x\) replaced by \(|x|\) on the opposite end, by applying this argument to \(H(-z)\). For \(|x|\ge Y\), \(W=O(Bm^{-\eta})\) for some \(\eta=\eta(\epsilon)>0\), absorbing the logarithmic factor.

**Removing both normalizations.** Take \(x_0=Y+3\). On all unit disks centered on \(x_0+i[0,2]\), (5) and (6) give
\[
 |\operatorname{Re}H|\le C(AY^2+Bm^{-\eta}).
\]
The interior harmonic gradient bound, or the first derivative of the Poisson formula at the center of each disk, gives the same bound up to a constant for \(|H'|\) on the segment. Since \(H(x_0)\) is real, the imaginary part at \(x_0+2i\) is bounded accordingly. Comparing with \(H(2i)\) via (5) yields
\[
 B\le C(AY^2+Bm^{-\eta}),\qquad B\ll AY^2 .
\]
Thus outside the rectangle \(|x|\le Y,\ |y|\le b\), we have
\(\operatorname{Re}H\ge-\delta_m A\), with \(\delta_m=O(Y^2m^{-\eta})\). In particular the nonnegative harmonic function \(\operatorname{Re}H+\delta_m A\) on \(|z|>2Y\), including infinity, satisfies
\[
 A/(4Y-1)\le\operatorname{Re}H(4iY)
 \le 3(1+\delta_m A)
\]
by (5) and the disk Harnack inequality after inversion. It follows that \(A=O(Y)\), proving the asserted uniform lower bound \(\operatorname{Re}H\ge-o(1)\) outside the rectangle.

## 5. Recovering the first coefficient

Take \(a=Y+1,\ d=2b\sqrt Y\). The ellipse with horizontal and vertical semiaxes \(a,d\) contains the rectangle for large \(m\), since \(Y^2/a^2+b^2/d^2<1\). The map
\[
 z=\frac{a+d}{2\zeta}+\frac{a-d}{2}\zeta
\]
sends \(0<|\zeta|<1\) outside the ellipse, as seen on each concentric circle. The composed function \(H(z(\zeta))\) extends to \(1\) at the origin and has real part at least \(-o(1)\) in the disk. Its first Taylor coefficient is \(-2/(M(a+d))\). The half-plane Schwarz lemma bounds its modulus by \(2(1+o(1))\). Hence
\[
 M\ge (1-o(1))/Y .
\]
This bound is uniform over the polynomials in (4). Letting \(\epsilon\downarrow0\) gives the required lower asymptotic for \(T_m\), and finishes (1).
