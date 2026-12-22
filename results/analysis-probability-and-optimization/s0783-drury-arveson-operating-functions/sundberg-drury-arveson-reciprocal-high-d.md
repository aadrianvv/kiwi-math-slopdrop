# Counterexamples to the Drury–Arveson reciprocal problem in dimensions at least eight

**Updated priority note (22 December 2026).** Cao–He–Zhang, [The Critical Dimension for the Reciprocal Problem in the Drury–Arveson Space](https://arxiv.org/abs/2612.28532), v1 submitted 17 December 2026 at 12:25:36 UTC and revised 18 December, proves the full reciprocal threshold (closed under bounded-below reciprocals iff dimension at most six). The present package was committed later on 17 December and does not claim priority for that counterexample or threshold. The reciprocal manuscripts are alternative proofs of the negative range using a positive-real cone and Baire category. The distinct result counted here is the classification of every holomorphic operating function on that cone in dimensions at least seven, including the logarithm question and the comeagre failures for each fixed nonaffine function. No claim is made for dimensions four, five, or six.


17 December 2026. For every \(d\ge8\), there is \(f\) in the Drury–Arveson space on the complex unit ball \(B_d\) with \(\Re f\ge1\) throughout \(B_d\) but \(1/f\) not in that space. In fact such \(f\)'s are comeagre in the closed cone \(\{f:\Re f\ge1\}\). No assertion is made in dimensions \(4,5,6,7\).

## 1. Exact question and norm calculations

The question in Carl Sundberg's [2010 Oberwolfach problem session, Problem 7, printed pp. 2872–2873](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60) assumes \(f\in H_d^2\) and \(|f(z)|\ge1\) everywhere on the ball and asks whether \(1/f\in H_d^2\), with no upper bound on \(f\). A general positive lower bound is equivalent by scaling. The question is affirmative for \(d\le3\), by the derivative proof recorded there. [Fang's 2017 notes, reciprocal-problem slide](https://cms-math.net.technion.ac.il/files/2016/04/Quanlei_Fang_mvot2017-1.pdf#page=30) report the Richter–Sunkes positive result with an additional Bloch assumption and the general problem open above \(3\). [Cao–He–Zhang, September 2026, v3](https://arxiv.org/abs/2609.19896v3) treats the three-dimensional result and an equivalent weighted integral condition in dimension \(4\); its general weighted-Bergman results have extra hypotheses or different parameters and do not give the counterexamples below. The preceding priority update records the contemporaneous full reciprocal result; no first-priority claim is made.

Take the normalization
\[
 \|h\|_{H_d^2}^2=\sum_{\alpha\in\mathbb N^d}\frac{\alpha!}{|\alpha|!}|h_\alpha|^2,\qquad
 h(z)=\sum_\alpha h_\alpha z^\alpha .
\]
Its kernel is \(K(z,w)=(1-\langle z,w\rangle)^{-1}\), by the multinomial theorem. Use \(R=\sum z_j\partial_{z_j}\) and fix an integer \(m\) with \(2m\ge d\), for instance \(m=d\). Write \(\beta=2m-d\ge0\) and use unnormalized \(2d\)-dimensional Lebesgue measure \(dV\). The monomial beta integral, by polar coordinates in each complex variable and then integration over a simplex, gives exactly
\[
 I(h):=\int_{B_d}|R^m h|^2(1-|z|^2)^\beta\,dV
  =\pi^d\beta!\sum_{|\alpha|\ge1}
       \frac{|\alpha|^{2m}\alpha!}{(|\alpha|+2m)!}|h_\alpha|^2 .
\]
Here one can first integrate over angular variables at fixed radii, then apply Tonelli to the resulting nonnegative series, so the identity allows \(+\infty\). For each \(n=|\alpha|\ge1\),
\[
 (2m+1)!^{-1}\le \frac{n^{2m}n!}{(n+2m)!}\le1 .
\]
Consequently \(I(h)/(\pi^d\beta!)\) lies between \((\|h\|^2-|h(0)|^2)/(2m+1)!\) and \(\|h\|^2-|h(0)|^2\).

## 2. A small positive-real perturbation

Put \(p(z)=\sum_{j=1}^d z_j^2\), so \(|p(z)|\le|z|^2\), and for real \(0<r<1\) use the involution
\[
 \varphi_r(z)=\left(\frac{r-z_1}{1-rz_1},
                   \frac{-\sqrt{1-r^2}\,z'}{1-rz_1}\right),\qquad z'=(z_2,\dots,z_d).
\]
It is a ball automorphism, as is checked from \(1-|\varphi_r(z)|^2=(1-r^2)(1-|z|^2)/|1-rz_1|^2\) and involution. Expanding both squares gives the holomorphic identity
\[
 b_r(z):=1-p(\varphi_r(z))
   =\frac{(1-r^2)(1-p(z))}{(1-rz_1)^2},\qquad \Re b_r(z)>0.      \tag{1}
\]
Set \(D=1-r^2\). We claim \(\|b_r\|_{H_d^2}^2\le C_d D\) for \(1/2\le r<1\). Split its monomials by writing \(1-p=(1-z_1^2)-\sum_{j=2}^d z_j^2\). For any \(j\ge2\), the squared norm of \(Dz_j^2/(1-rz_1)^2\) is
\[
 D^2\sum_{n\ge0}(n+1)^2r^{2n}\frac{2}{(n+1)(n+2)}\le 2D .
\]
The coefficient of \(z_1^n\) in the remaining term for \(n\ge2\) is \(D r^{n-2}[2-(n+1)D]\); coefficients at \(n=0,1\) are \(D,2Dr\). Squaring and summing gives \(O(D)\) by the geometric sums \(\sum r^{2n}=D^{-1}\), \(\sum (n+1)^2r^{2n}=O(D^{-3})\). These monomial sets are orthogonal. This proves the claim.

Let \(P\) be any holomorphic polynomial with \(\Re P\ge1\) on \(B_d\), and for \(M\to\infty\) let
\[
 1-r=M^{-9/4},\qquad F=P+M b_r,\qquad g=1/F .
\]
Then \(\Re F\ge1\) and \(\|F-P\|_{H_d^2}=O_d(M^{-1/8})\). For each fixed \(M,r\), both \(F\) and \(g\) are holomorphic in an open neighborhood of the closed ball: \(F\) is rational without poles there and \(\Re F\ge1\) on the closure. In particular both belong to \(H_d^2\), by the integral calculation in §1.

## 3. The reciprocal grows on a full-volume tube

In the automorphism coordinates,
\[
 h(w):=g(\varphi_r(w))=\big(P(\varphi_r(w))+M(1-p(w))\big)^{-1}=Q(w)^{-1}.    \tag{2}
\]
Take any fixed real sphere patch of positive area in \(S^{d-1}\) with \(|\omega_1|\le1/2\). Use real coordinates \(w=x+iy\) and the tube
\[
 x=(1-a/M)\omega,\quad y=(b/M)\omega+u/\sqrt M,\quad
 1\le a\le2,\quad |b|\le1/10,\quad u\in\omega^\perp,\quad |u|\le1/3 .
\]
On this tube, uniformly as \(M\to\infty\),
\[
 1-|w|^2\asymp M^{-1},\qquad |1-p(w)|=O(M^{-1}),\qquad |w_1|\le3/4 .
\]
Indeed \(1-|w|^2=(2a-|u|^2)/M-(a^2+b^2)/M^2\), and \(1-p(w)=1-|x|^2+|y|^2-2i x\cdot y\). The tube has Lebesgue volume at least \(c_d M^{-(d+3)/2}\): \(x\) has radial length \(M^{-1}\) and fixed spherical patch, and for each \(x\) the \(y\)-slice has one dimension of size \(M^{-1}\) and \(d-1\) of size \(M^{-1/2}\).

Since \(|1-rw_1|\ge1/4\), \(P\circ\varphi_r\) and all its radial derivatives through order \(m\) are bounded there by constants depending only on \(P,d,m\), by the explicit rational formula. Thus \(1\le|Q|\le C_P\), \(|RQ|=|-2Mp+O_P(1)|\ge cM\), and \(R^jQ=O_{P,d,m}(M)\) for each \(1\le j\le m\). The lower bound on \(Q\) also follows globally from \(\Re Q\ge1\).

The chain rule for the derivation \(R\) gives
\[
 R^m(Q^{-1})=(-1)^m m!\frac{(RQ)^m}{Q^{m+1}}+
 \sum_{\ell<m}\sum_{\substack{j_1+\cdots+j_\ell=m\\j_i\ge1}}
     c_{j_1,\dots,j_\ell}\frac{\prod_{i=1}^\ell R^{j_i}Q}{Q^{\ell+1}}.
\]
The displayed first term has modulus at least \(c_{P,d,m} M^m\) on the whole tube, whereas the sum is \(O_{P,d,m}(M^{m-1})\). There is no cancellation at order \(M^m\). The integral norm lower bound therefore gives
\[
 \|h\|_{H_d^2}^2\ge c_{P,d}\,M^{2m}M^{-\beta}M^{-(d+3)/2}
 =c_{P,d}\,M^{(d-3)/2}.                                           \tag{3}
\]

For the transfer back to \(g\), the weighted composition
\[
 U_r v=k_r(v\circ\varphi_r),\qquad k_r(z)=\frac{\sqrt{1-r^2}}{1-rz_1}
\]
is unitary in \(H_d^2\). Indeed the kernel identity
\(k_r(z)\overline{k_r(w)}K(\varphi_r(z),\varphi_r(w))=K(z,w)\)
gives an isometry on kernel spans for its adjoint, and
\(k_r(z)k_r(\varphi_r(z))=1\) gives involutivity. Multiplication by \(z_1\) is a contraction, by the exact monomial norms
\(\|z_1 z^\alpha\|^2/\|z^\alpha\|^2=(\alpha_1+1)/(|\alpha|+1)\).
Hence the geometric series for the multiplier \(k_r\) has norm at most \(\sqrt{1-r^2}/(1-r)\). From \(U_r h=k_r g\) and (3) we obtain
\[
 \|g\|_{H_d^2}\ge \sqrt{\frac{1-r}{1+r}}\,\|h\|_{H_d^2}
 \ge c_{P,d}\,M^{-9/8+(d-3)/4}
 =c_{P,d}\,M^{(2d-15)/8}.
\]
This tends to infinity precisely in the range needed here, \(d\ge8\). Thus polynomial-centered \(H_d^2\)-neighborhoods in the positive-real cone contain functions with arbitrarily large reciprocal norms.

## 4. An actual counterexample, not just lack of a uniform bound

The cone \(\mathcal C=\{f\in H_d^2:\Re f(z)\ge1\ \forall z\in B_d\}\) is closed and complete, by continuity of point evaluations. Its polynomials are dense. For \(f\in\mathcal C\), \(f(\rho z)\to f\) in \(H_d^2\) as \(\rho\uparrow1\) by the coefficient norm. At fixed \(\rho<1\), use its Taylor polynomials, converging both in that norm and uniformly on the closed ball, and add their uniform error as a nonnegative real constant to preserve the constraint.

For each integer \(N\ge1\), \(\mathcal C_N=\{f\in\mathcal C:\|1/f\|_{H_d^2}\le N\}\) is relatively closed. In fact \(H_d^2\) convergence implies uniform convergence on compact subballs by the kernel bound; reciprocals then converge there since \(|f|\ge1\). Their Taylor coefficients converge and the coefficient norm is lower semicontinuous by Fatou. Each such sublevel has empty relative interior: any open subset of \(\mathcal C\) contains a polynomial from the cone, and the positive-real perturbations in §§2–3 converge to that polynomial while their reciprocal norms diverge. The Baire category theorem shows that \(\mathcal C\setminus\bigcup_N\mathcal C_N\) is comeagre and dense, in particular nonempty. Every element there is the claimed counterexample.
