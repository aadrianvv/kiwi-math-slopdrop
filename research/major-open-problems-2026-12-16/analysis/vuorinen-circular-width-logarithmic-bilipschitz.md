# Circular width: logarithmic bi-Lipschitz rigidity and sharp linear-condition-number order

For a proper domain \(\Omega\subsetneq\mathbb C^*\), define
\[
 W(\Omega)=\sup_{z\in\Omega}\frac1{|z|\rho_\Omega(z)}
\]
in [Sugawa's convention \(\rho_{\mathbb D}(z)=(1-|z|^2)^{-1}\), §2](https://sugawa.cajpn.org/papers/kanazawa0411.pdf#page=2). If \(T\) is invertible and real linear, write \(K(T)=s_{\max}(T)/s_{\min}(T)\). We prove
\[
 \frac{B}{K(T)}\,W(\Omega)\ \le\ W(T\Omega)\
 \le\ \frac{K(T)}{B}\,W(\Omega),
 \tag{1}
\]
where \(B>0\) is the classical Bloch constant. These include equivalence of finiteness when the width is infinite. For every fixed \(T\) the optimal two-sided distortion constant is at least \(K(T)\), so its linear growth in the condition number is sharp. This answers [Vuorinen (Pondicherry 2006), printed p. 278](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=6): there is a constant for each invertible \(T\), but no constant independent of \(T\). A singular \(T\) does not take plane domains to plane domains. We do not compute the exact optimal constant for general \(T\).

More generally, let \(H:\mathbb C^*\to\mathbb C^*\) be a quasiconformal homeomorphism, allowing orientation reversal by composition with conjugation. It preserves circular widths up to uniformly bounded two-sided distortion on **all** proper domains if and only if its lift \(G\) to the logarithmic plane is Euclidean bi-Lipschitz. In fact, if \(M=\max\{\operatorname{Lip}(G),\operatorname{Lip}(G^{-1})\}\), the best comparison constant \(C_H\) satisfies
\[
 M\le C_H\le M/B
 \tag{2}
\]
in the extended sense. Exactly the maps \(cz,c/z,c\overline z,c/\overline z\), \(c\ne0\), preserve every width without distortion.

## 1. Logarithmic reduction and upper bound

For a hyperbolic plane domain \(U\), put \(R(U)=\sup_{w\in U}1/\rho_U(w)\) and let \(r(U)\) be its Euclidean inradius. The inclusion of a round disk gives \(r(U)\le R(U)\) by hyperbolic-metric monotonicity. Conversely, apply [Bloch's theorem](https://www.math.stonybrook.edu/~bishop/classes/math638.F20/Ahlfors-Conformal-Invariants.pdf#page=25) to a universal covering \(f:\mathbb D\to U\) with \(f(0)=w\); then \(|f'(0)|=1/\rho_U(w)\), and \(U\) contains disks of radii approaching at least \(B|f'(0)|\). Hence
\[
 r(U)\ \le\ R(U)\ \le\ B^{-1}r(U).
 \tag{3}
\]
This does not require \(U\) simply connected.

If \(U\) is one component of \(\exp^{-1}(\Omega)\), then \(e^w:U\to\Omega\) is a covering and \(W(\Omega)=R(U)\) by hyperbolic local isometry. All components are related by \(2\pi i\)-translations, by path lifting to any fixed point of \(\Omega\). A homeomorphism of the punctured plane has a homeomorphic lift \(G:\mathbb C\to\mathbb C\) satisfying \(e^{G(w)}=H(e^w)\): it induces multiplication by \(1\) or \(-1\) on the fundamental group and the lifts of \(H\) and \(H^{-1}\) can be chosen inverse. In particular \(G(U)\) is the corresponding component over \(H(\Omega)\). If \(G\) is \(M\)-bi-Lipschitz, its inradius comparison in both directions just follows by mapping a disk and using the inverse Lipschitz bound. Equation (3) proves the upper bound in (2).

For \(H=T\), the derivative of the lift is the derivative \(T\) multiplied on either side by rotations and by the scalar \(|e^w|/|T(e^w)|\). Its largest singular value is at most \(K(T)\), and its smallest is at least \(K(T)^{-1}\). The same estimates for the inverse, integrated along straight segments in the logarithmic plane, give \(M\le K(T)\) and (1).

## 2. Sharpness and necessity

After similarities or conjugation take \(T(x+iy)=x+iK y\). For the sector \(\Omega_\theta=\{r e^{it}:r>0,\ |t|<\theta\}\), \(0<\theta<\pi/2\), the logarithmic component is the strip \(|\operatorname{Im}w|<\theta\), whose maximal inverse hyperbolic density is \(4\theta/\pi\) (map to a half-plane by an exponential). The transformed sector has half-opening \(\arctan(K\tan\theta)\). The width ratio is thus \(\arctan(K\tan\theta)/\theta\to K\) as \(\theta\downarrow0\). Sugawa's Example 3.1 also gives these individual sector widths.

For necessity in (2), suppose a finite comparison constant \(C\) works on all proper domains. The lift and its inverse are locally quasiconformal, hence differentiable almost everywhere, in local \(W^{1,2}\), with nonzero derivatives invertible almost everywhere (the quasiconformal distortion inequality implies that a zero Jacobian has zero differential). Fix a differentiability point \(w_0\) of \(G\) with invertible derivative \(A\), of singular values \(a\le b\). Rotate the rectangle \(Q_L=(-L,L)\times(-1,1)\) to have its short axis in the \(b\)-direction. For small \(\epsilon>0\), the open rectangle \(U_\epsilon=w_0+\epsilon Q_L\) is a component of \(\exp^{-1}(\exp U_\epsilon)\), since exponentiation is injective on a neighborhood of its closure and the deck translates are disjoint. Its image \(G(U_\epsilon)\) is the corresponding component after \(H\).

For fixed \(L\), the maps \(u\mapsto (G(w_0+\epsilon u)-G(w_0))/\epsilon\) converge uniformly on \(\overline Q_L\) to \(A u\). The rescaled image is squeezed between the slightly shrunk and enlarged centered rectangles of \(A Q_L\): the rescaled boundary is uniformly near the limiting boundary, while the connected smaller rectangle contains the image of zero and does not meet that boundary. The outer inclusion is immediate from uniform convergence. By monotonicity and dilation covariance of \(R\), the width ratio tends to \(R(AQ_L)/R(Q_L)\) as \(\epsilon\to0\).

As \(L\to\infty\), the two rectangles exhaust strips of half-widths \(b\) and \(1\), respectively, after a rotation of \(A Q_L\). The maxima of inverse densities converge to those of the strips. Indeed they are bounded by the strip values, and at the strip center compact subdisks of its conformal parametrization eventually lie in the increasing rectangles, giving the reverse limit by monotonicity. Thus \(C\ge b=\|D G(w_0)\|\). The same argument applies to \(H^{-1}\) and its lift. Both lifts have weak derivatives essentially bounded by \(C\); mollification on finite balls then gives global \(C\)-Lipschitz bounds on their continuous representatives. This proves the lower bound in (2). If \(C_H=1\) then \(G\) is an isometry, and its linear part takes \(2\pi i\) to \(\pm2\pi i\) by the deck relation. The resulting four forms of \(H\) are exactly those stated, and each preserves \(R(U)\) (including reflection) directly.

Quasiconformal dilatation alone cannot replace logarithmic bi-Lipschitz control. For example \(H(z)=1+(z-1)|z-1|^{\alpha-1}\) with \(0<\alpha<1\) fixes zero and sends \(D(1,r)\) to \(D(1,r^\alpha)\). Here \(W(D(1,r))/r\to1\) by the explicit disk density (or its lower bound at the center and \(|z|\ge1-r\)); the width ratio diverges.

**Priority.** Sugawa's Lemma 3 supplies the covering expression and Proposition 5 already characterizes *infinite* width by arbitrarily thick contained annuli. The quantitative linear distortion and converse for logarithmic lifts are different. [Kim–Sugawa (2008), Theorem 1](https://eudml.org/serve/128715/accessibleLayeredPdf/0#page=2) characterizes the half-plane condition \(W<2\) by property \(M\) and a finite hyperbolic-inradius condition, not the distortion question. Targeted exact-family and terminology searches did not locate an affine estimate or the converse above.