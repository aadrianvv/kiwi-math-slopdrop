# Only affine holomorphic functions operate on the high-dimensional Drury–Arveson positive cone

**Updated priority note (22 December 2026).** Cao–He–Zhang, [The Critical Dimension for the Reciprocal Problem in the Drury–Arveson Space](https://arxiv.org/abs/2612.28532), v1 submitted 17 December 2026 at 12:25:36 UTC and revised 18 December, proves the full reciprocal threshold (closed under bounded-below reciprocals iff dimension at most six). The present package was committed later on 17 December and does not claim priority for that counterexample or threshold. The reciprocal manuscripts are alternative proofs of the negative range using a positive-real cone and Baire category. The distinct result counted here is the classification of every holomorphic operating function on that cone in dimensions at least seven, including the logarithm question and the comeagre failures for each fixed nonaffine function. No claim is made for dimensions four, five, or six.


17 December 2026. Same-package consequence of the automorphism localization in the reciprocal counterexample. For each \(d\ge7\) and each holomorphic \(\Psi\) on \(\mathbb H=\{w:\Re w>0\}\), \(\Psi\circ f\in H_d^2\) for every \(f\in H_d^2\) with \(\Re f\ge1\) if and only if \(\Psi\) is affine. For each fixed nonaffine \(\Psi\), its failures are comeagre and dense in this cone. In particular the answer to [Aleman–Perfekt–Richter–Sundberg–Sunkes, *Cyclicity and iterated logarithms in the Drury–Arveson space*, Question 7.1](https://arxiv.org/pdf/2301.10091#page=15) is negative: the stated question concerns a radially weighted Besov space that is also complete Pick, and asks if \(\log(1+F)\) belongs whenever \(F\) does and \(\Re F\ge0\). Their displayed family \(H_\gamma\) explicitly includes \(H_1=H_d^2\). Our counterexamples use \(F=f-1\), so \(\log(1+F)=\log f\) on its principal half-plane branch. Their Theorem 7.2, with the additional Bloch assumption, is not contradicted. No lower-dimensional extension is asserted here.

## 1. Nonpolynomial \(\Psi\) for \(d\ge8\): relocate the tube to a nonvanishing derivative

Use the notation and exact norm calculations of §§1–3 of [the high-dimensional Sundberg reciprocal proof](sundberg-drury-arveson-reciprocal-high-d.md). In particular \(H_d^2\) has kernel \((1-\langle z,w\rangle)^{-1}\); \(R=\sum z_j\partial_{z_j}\); for integral \(m\) with \(2m\ge d\), its squared norm controls above and below the sum of the constant coefficient squared and
\(\int |R^m h(z)|^2(1-|z|^2)^{2m-d}\,dV\), up to fixed factors. Let \(P\) be any polynomial with \(\Re P\ge1\) on \(B_d\). For \(M\to\infty\) take \(1-r=M^{-9/4}\), the real-axis ball involution \(\varphi_r\), \(p(w)=\sum w_j^2\), and
\[
 f_M=P+M(1-p\circ\varphi_r),\qquad
 Q_M=f_M\circ\varphi_r=P\circ\varphi_r+M(1-p).
\]
We have \(\Re f_M\ge1\) and \(\|f_M-P\|_{H_d^2}=O_d(M^{-1/8})\), by the monomial estimate for \(1-p\circ\varphi_r\). The lower estimate for any \(v\) is transferred back from \(h=v\circ\varphi_r\) with at most the loss
\[
 \|v\|_{H_d^2}\ \ge\sqrt{(1-r)/(1+r)}\,\|h\|_{H_d^2}.
\]
Indeed \(k_r(v\circ\varphi_r)\) is the unitary weighted composition with \(k_r(z)=\sqrt{1-r^2}/(1-rz_1)\), and multiplication by \(k_r\) has norm at most \(\sqrt{(1+r)/(1-r)}\). These facts are established in the referenced §§2–3 directly from kernel and monomial formulas.

Fix \(m=d\). For nonpolynomial \(\Psi\), the derivative \(\Psi^{(m)}\) is not identically zero on the connected half-plane. Choose \(q_*\) with \(\Re q_*>\Re P(e_1)\) and \(\Psi^{(m)}(q_*)\ne0\). On a fixed closed disk \(J\subset\mathbb H\) centered at \(q_*\), of sufficiently small positive radius, \(|\Psi^{(m)}|\) is bounded below, and all derivatives of \(\Psi\) through order \(m\) are bounded above.

Take a fixed positive-area patch \(|\omega_1|\le1/2\) of the real unit sphere and coordinates
\[
 w=x+iy,\qquad x=(1-a/M)\omega,\qquad
 y=(b/M)\omega+u/\sqrt M,\qquad u\in\omega^\perp.
\]
Here \(a,b\) range over fixed small intervals about \(a_*=(\Re q_*-\Re P(e_1))/2>0\) and \(b_*=(\Im P(e_1)-\Im q_*)/2\); \(u\) ranges over a sufficiently small fixed ball in \(\omega^\perp\). Their widths may depend on \(P,\Psi\) but not on \(M,r\). Choose them so \(2a-|u|^2\) is bounded below by a positive constant, and \(P(e_1)+2a+|u|^2-2ib\) stays in the interior of \(J\) with uniform slack. Then the tube lies in \(B_d\), has volume comparable to \(M^{-(d+3)/2}\), and has depth \(1-|w|^2\asymp M^{-1}\), by the same exact real/imaginary coordinate calculation as in the reciprocal proof. On this tube \(|w_1|\le3/4\) for large \(M\); the explicit \(\varphi_r\) converges uniformly to \(e_1\) there. Thus
\[
 Q_M(w)=P(e_1)+2a+|u|^2-2ib+o(1)\in J
\]
uniformly. The derivatives of \(P\circ\varphi_r\) through order \(m\) are bounded uniformly on \(|w_1|\le3/4\) within the closed ball, because all denominators \(1-rw_1\) are bounded away from zero; \(P\) is fixed. Hence \(RQ_M=-2Mp(w)+O_P(1)\) has modulus at least \(cM\), because \(p(w)=1+O(M^{-1})\), and \(R^jQ_M=O_{P,d}(M)\) for \(1\le j\le m\).

The chain rule for the derivation \(R\) now gives
\(R^m(\Psi(Q_M))=\Psi^{(m)}(Q_M)(RQ_M)^m+O_{P,\Psi,d}(M^{m-1})\)
uniformly on the tube: all other terms have at most \(m-1\) derivative factors of \(Q_M\), and their \(\Psi\) derivatives are bounded on \(J\). The leading term is at least \(c_{P,\Psi,d}M^m\) there in modulus. Consequently
\[
 \|\Psi(Q_M)\|_{H_d^2}^2\gtrsim_{P,\Psi,d}
  M^{2m} M^{-(2m-d)}M^{-(d+3)/2}=M^{(d-3)/2}.
\]
The transfer inequality gives \(\|\Psi(f_M)\|_{H_d^2}\gtrsim_{P,\Psi,d}M^{(2d-15)/8}\to\infty\). All these functions are holomorphic past the closed ball for each fixed \(M\): \(f_M\) is rational and has real part at least one on the closed ball, so its image on some neighborhood remains in \(\mathbb H\). This gives actual large finite norms around every polynomial baseline.

## 2. The dimension-seven endpoint

Use the independently established [fractional reciprocal construction](sundberg-drury-arveson-dimension-seven.md), §§1–2, with \(L,\theta=1-\delta,M=L^\theta,\varepsilon,D,r,s\) exactly as there, \(B=1-sp\), and
\[
 f_L=P+M(1-s p\circ\varphi_r)^\theta,\qquad
 Q_L=f_L\circ\varphi_r=P\circ\varphi_r+M B^\theta.
\]
Its uniform input bound already gives \(f_L\to P\) in \(H_7^2\), with \(\Re f_L\ge1\). Use the relocated tube in §1 with \(L\) in place of \(M\), and the same choice of \(J\), \(a,b,u\). On the tube \(LB\to W=2a+|u|^2-2i b\) uniformly, with \(\Re W\) uniformly positive. Thus \(M B^\theta=(LB)^\theta\to W\) uniformly as \(\theta\uparrow1\), giving \(Q_L\in J\) as before. The input estimate is independent of this relocation, and the derivative estimates of the fractional proof hold with the relocated parameters: \(|RQ_L|\ge c L\), and \(R^j Q_L=O((\delta+L^{-1})L^j)\) for fixed \(2\le j\le m\), since every term with two or more derivatives of \(B\) in the fractional chain rule has the falling factor \(\theta-1\). All \(\Psi\) derivatives through \(m\) are bounded on the same fixed \(J\), with \(\Psi^{(m)}\) bounded away from zero. Consequently \(R^m\Psi(Q_L)\) has main term \(\Psi^{(m)}(Q_L)(RQ_L)^m\), of magnitude at least \(cL^m\), and all other terms are \(O((\delta+L^{-1})L^m)\). For \(j<m\) the derivatives are \(O(L^j)\). 

The weighted unitary sends \(\Psi(f_L)\) to \(k_r\Psi(Q_L)\). On this tube, \(|k_r|\gtrsim\sqrt D\) and \(R^j k_r=O(\sqrt D)\) for fixed \(j\), so the \(m\)-th derivative has modulus \(\gtrsim\sqrt D L^m\), the terms with a derivative on \(k_r\) being lower order. The full tube of volume \(\asymp L^{-5}\) and depth \(\asymp L^{-1}\) in \(d=7\) gives \(\|\Psi(f_L)\|_{H_7^2}^2\gtrsim D L^{2m} L^{-(2m-7)}L^{-5}=D L^2=\sqrt{\log L}\). This suffices for the same Baire argument below.

## 3. Nonaffine polynomials and the Baire conclusion

For a polynomial \(\Psi\) of degree \(k\ge2\), fix \(1/(2k)\le a<1/2\). The function \(V(z)=(1-z_1)^{-a}\) has positive real part and belongs to \(H_d^2\): on functions of \(z_1\) alone its norm is the ordinary disk \(H^2\) norm, and these Taylor coefficients are \(O_a(n^{a-1})\). For every \(P\) as above and \(\epsilon>0\), \(P+\epsilon V\) lies in the cone and tends to \(P\) in norm. On the \(z_1\) axis its image under \(\Psi\) has non-square-integrable boundary values at \(1\). The polynomial \(P(z_1,0)\) stays bounded, so near \(e^{it}=1\) the top degree of \(\Psi(P(e^{it},0)+\epsilon V(e^{it}))\) dominates and gives modulus at least \(c|t|^{-ak}\). The axis restriction is a contraction \(H_d^2\to H^2(\mathbb D)\), by dropping every monomial involving any other coordinate. Thus \(\Psi(P+\epsilon V)\notin H_d^2\). This polynomial obstruction already works in every dimension.

The closed cone in \(H_d^2\) is complete. Its polynomials are dense by dilation, Taylor approximation uniformly on the closed ball and in \(H_d^2\), then adding the uniform approximation error as a nonnegative constant. On this cone, each sublevel \(\{f:\|\Psi(f)\|_{H_d^2}\le N\}\) is closed: norm convergence gives locally uniform convergence of \(f\), hence of the compositions, and the coefficient norm is lower semicontinuous by Fatou. Every such sublevel has empty relative interior by §§1–3 and polynomial density. Baire therefore makes the set of failures comeagre. This is a separate assertion for each fixed \(\Psi\), with no uncountable simultaneous intersection claimed. Affine \(\Psi\) plainly operate on the whole space, completing the classification.
