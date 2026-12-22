# A curved real common component at infinity also forces infinite Fourier-translate rank

Research draft, 18 December 2026. Keep the Fourier-translate kernel of the [coprime infinity note](ramm-fourier-rank-coprime-infinity.md), including the compactly supported nonzero \(L^1(\mathbb R^n)\) density and \(n\ge3\). This concerns the genuinely different case of a common leading factor in Ramm [2006 Problems 3.1–3.2](https://arxiv.org/pdf/math/0603631#page=2).

**Theorem.** Write the leading homogeneous parts of the two defining polynomials as \(p\,a_1,p\,a_2\), where \(p\) is a real homogeneous polynomial. Assume there is a nonzero real \(v\) with \(p(v)=0\), \(dp(v)\ne0\), and \(a_1(v)a_2(v)\ne0\), and the bilinear form \(D^2p(v)\) is not identically zero on \(\ker dp(v)\times\ker dp(v)\). Then the kernel on \(L_1\times L_2\) has infinite rank. In particular this covers two equal leading nondegenerate indefinite real quadrics, with arbitrary lower-degree terms, even though their top forms are not coprime. It does not cover definite common quadrics by this argument; the equal Euclidean sphere has the older Rozenblum–Vasilevski theorem cited in the coprime note.

## Proof

Assume the kernel rank is at most \(R\). Let \(m_j=\deg P_j\), and put \(b_j(y)=P_{j,m_j-1}(y)/a_j(y)\), where a missing homogeneous term is zero. Near \(y=v\) the following functions are holomorphic also at \(t=0\):
\[
 A(t,y)=\frac{t^{m_1}P_1(y/t)}{a_1(y)}, \qquad
 B_z(t,y)=\frac{(-1)^{m_2}t^{m_2}P_2(z-y/t)}{a_2(y)}.
\]
Both equal \(p(y)\) at \(t=0\). Expansion of the second leading term \(p(y-tz)a_2(y-tz)\), and of its degree-\((m_2-1)\) term with sign minus, gives
\[
 \left.\frac{A-B_z}{t}\right|_{t=0}
 =D_zp(y)+p(y)\frac{D_z a_2(y)}{a_2(y)}+b_1(y)+b_2(y).
 \tag{1}
\]
Here \(D_z\) denotes directional differentiation with respect to \(y\). Write \(c(y)=-b_1(y)-b_2(y)\) and \(H_v=\{z:dp(v)\cdot z=c(v)\}\). For each \(z\in H_v\) the two equations \(A=0,(A-B_z)/t=0\) hold at \((0,v)\). The restriction to the tangent space \(\ker dp(v)\) of the \(y\)-differential of (1) is
\[
 \tau\longmapsto D^2p(v)[z,\tau]-dc(v)[\tau].
\]
Choose \(\tau_1,\tau_2\) tangent with \(D^2p(v)[\tau_1,\tau_2]\ne0\). Varying \(z\) in \(H_v\) along \(\tau_1\) makes the value at \(\tau_2\) nonconstant. Thus for all \(z\) in a nonempty open subset of \(H_v\), the two \(y\)-differentials are independent. The holomorphic implicit function theorem gives \(y(t)=v+O(t)\) that solves both equations. Consequently \(u(t)=y(t)/t\in L_1\) and \(z-u(t)\in L_2\) for small \(t\ne0\).

Choose row parameters \(t=(T+s_i)^{-1}\) and column parameters \(t=(T+t_j)^{-1}\) on this same branch, with \(T\to+\infty\). The sums tend to \(z+(s_i-t_j)v\), since the constant terms of the Laurent expansion cancel. Thus all \((R+1)\)-minors of \((s,t)\mapsto F(z+(s-t)v)\) vanish. Its translates span a finite-dimensional space stable under differentiation, hence \(s\mapsto F(z+sv)\) satisfies a nonzero constant-coefficient ODE. As \(v\) is real, this function on the real line is the Fourier transform of the compactly supported \(L^1\) marginal of \(f(x)e^{iz\cdot x}\) under \(x\mapsto v\cdot x\). The ODE gives zero marginal off a finite frequency set, so its \(L^1\) density is zero. In particular \(F(z)=0\). Holomorphic continuation in \(H_v\) proves that \(F\) vanishes on the entire hyperplane \(H_v\).

The hypotheses persist on a real smooth arc \(v(\epsilon)\) in \(p=0\) with initial tangent \(\tau_1\), which can be chosen real: the Hessian and tangent space are real and a nonzero restriction has two real test vectors. The derivative of the normal \(dp(v(\epsilon))\) at zero pairs nontrivially with \(\tau_2\), whereas \(dp(v)\) annihilates \(\tau_2\). Thus the projective normal changes with nonzero derivative, and two sufficiently nearby normals are not proportional. Along a small closed interval we obtain a continuous family of affine complex hyperplanes \(H_{v(\epsilon)}\) on all of which \(F\) vanishes. Choose a complex line direction \(d\) transverse to these hyperplanes (take \(dp(v)\cdot d\ne0\) and shrink the interval). In the parallel family of lines in direction \(d\), those meeting the intersection of two chosen nonparallel hyperplanes lie over a proper affine subspace of the quotient \(\mathbb C^n/\mathbb C d\). Every other line meets the two hyperplanes at distinct points, and meets the continuously varying hyperplanes at a nonconstant continuous path of points. The restriction of \(F\) to such a line has accumulating zeros and vanishes identically. These lines fill an open set, proving \(F\equiv0\), a contradiction.

For a nondegenerate indefinite real quadric in \(n\ge3\), choose a nonzero null real \(v\); the restriction of its Hessian to the tangent hyperplane has radical exactly \(\mathbb Rv\) over the reals (or \(\mathbb Cv\) complexified), hence is nonzero. In particular \(p(y)=y_1^2+y_2^2-y_3^2\), \(v=(1,0,1)\), and \(\tau_1=\tau_2=(0,1,0)\) give a concrete example. The curvature is a geometric condition on the shared real component, not merely on how the defining equation is factored.
