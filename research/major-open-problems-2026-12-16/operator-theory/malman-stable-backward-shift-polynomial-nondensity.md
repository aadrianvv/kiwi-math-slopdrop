# A strongly stable contractive backward shift without polynomial density

## 1. The question and a short literal example

[Bartosz Malman, *Operator theory on holomorphic function spaces: Shift and integral operators*, Lund doctoral thesis (2020), §3.3, printed p. xvi](https://malman.eu/website/pdfs/thesis_malman.pdf#page=22), asks whether polynomials must be dense in a Hilbert space \(\mathcal H\) of holomorphic functions on \(\mathbb D\) satisfying his axioms (A.1)–(A.3), invariant under multiplication \(M_z\), when the powers of \(L f=(f-f(0))/z\) tend strongly to zero. The [axioms in §3.1, pp. xi–xii](https://malman.eu/website/pdfs/thesis_malman.pdf#page=17) are bounded disk evaluations, contractivity of \(L\), and \(1\in\mathcal H\) with \(\langle f,1\rangle=f(0)\); the [Lund catalogue records the publication in April 2020](https://portal.research.lu.se/en/publications/operator-theory-on-holomorphic-function-spaces-shift-and-integral/). No restriction on the spectrum of \(M_z\) is stated. The answer is negative, even if \(\sigma(M_z)=\overline{\mathbb D}\) and \(M_z-\lambda\) has closed range of codimension one for every \(\lambda\in\mathbb D\). We address the explicit Hilbert-space formulation, not a separate realization inside a prescribed ambient space with dense polynomials. Targeted searches did not locate an earlier answer to this formulation.

Without requiring the forward spectrum, a short pole example suffices. Choose \(0<a<b<1\), \(0<\delta<1-b\); take the orthogonal sum of the Hardy space on the disk of radius \(1/a\), with norm \(\sum |h_n|^2 a^{-2n}\), and the span of \(g(z)=\delta z/(1-bz)\), given norm one. Regard the sum as functions on \(\mathbb D\): it is algebraically direct because \(g\) has a pole at \(1/b<1/a\). The normalized constant reproduces at zero since \(g(0)=0\). The backward shift is diagonal with blocks a weighted backward shift of constant weight \(a\) and the scalar \(b\), plus the off-diagonal map \(g\mapsto\delta\cdot1\). Hence \(\|L\|\le b+\delta<1\). Multiplication by \(z\) preserves both components of the sum collectively, since \(zg=(g-\delta z)/b\). Its spectral radius is \(1/a>1\), as the Hardy summand has this spectral radius and the other diagonal block is \(1/b\) in the resulting triangular form. Polynomials close just to the Hardy summand. The construction below removes this extra-radius feature.

## 2. A radial dual space and a singular model space with zero intersection

Use ordinary area \(dA\). Let \(d\nu(z)=c\exp[-(1-|z|)^{-2}]dA(z)\) on \(\mathbb D\), with \(c\) chosen to give total mass one, and write \(\omega_n=\int |z|^{2n}d\nu(z)\). The holomorphic \(L^2(\nu)\) space \(\mathcal X\) has squared coefficient norm \(\sum_{n\ge0}\omega_n |x_n|^2\) by the radial Parseval identity; polynomials are dense by truncation. Define its reciprocal coefficient space
\[
 \mathcal H_0=\left\{h(z)=\sum_{n\ge0}h_nz^n:\ 
                  \|h\|_{\mathcal H_0}^2=\sum_{n\ge0}|h_n|^2/\omega_n<\infty\right\}.
\]
Here \(\omega_0=1\), \(0<\omega_1<1\), and \(\omega_{n+1}/\omega_n\) increases to one: monotonicity follows from Cauchy–Schwarz for moments, and \(\omega_n^{1/n}\to1\) since every outer annulus has positive \(\nu\)-mass. In particular \(M_z\) is bounded on \(\mathcal H_0\) with spectral radius one (the norm of its \(n\)-th power is \(\omega_n^{-1/2}\), by monotonicity of the ratios). The backward shift \(L_0\) is a contraction, and strongly stable by density of polynomials. Also \(\mathcal H_0\) includes continuously into ordinary \(H^2\).

Let \(\theta(z)=\exp[-(1+z)/(1-z)]\), a nonconstant zero-free inner function, and \(K_\theta=H^2\ominus\theta H^2\), with the ordinary Hardy norm. We have
\[
 \mathcal H_0\cap K_\theta=\{0\}. \tag{1}
\]
Indeed, \(\theta\) is cyclic in \(\mathcal X\). For each \(0<r<1\), \(1/\theta(rz)\) extends holomorphically beyond the closed unit disk, so \(\theta(z)/\theta(rz)\) is a norm limit in \(\mathcal X\) of polynomial multiples of \(\theta\). These ratios converge pointwise to one, and their absolute value is bounded by \(\exp(2/(1-|z|))\) uniformly in \(r\), by \(|\theta(z)|\le1\) and \(\operatorname{Re}[(1+rz)/(1-rz)]\le 2/(1-|z|)\). Its square is integrable against \(\nu\), so dominated convergence puts \(1\) in the cyclic subspace of \(\theta\); multiplication by \(z\) is bounded on \(\mathcal X\), so that subspace is all of \(\mathcal X\). If \(y\in\mathcal H_0\cap K_\theta\), the coefficient pairing \(x\mapsto\sum x_n\overline{y_n}\) is bounded on \(\mathcal X\) by Cauchy–Schwarz. It is the \(H^2\) pairing on \(H^2\) and vanishes on all polynomial multiples of \(\theta\). By their density it vanishes identically, proving (1).

Let \(C=L|K_\theta\) with \(L\) the ordinary Hardy backward shift. This is well-defined since \(\theta H^2\) is invariant under the forward shift, and \(C^n\to0\) strongly. Moreover,
\[
 C\ \text{is invertible and}\quad \sigma(C)\subset\mathbb T. \tag{2}
\]
For clarity, its adjoint is the compression of \(M_z\) to \(K_\theta\), and the compression of \(H^\infty\) multipliers is multiplicative because \(\theta H^2\) is invariant under them. The compression of multiplication by \(\theta\) is zero. For each \(\lambda\in\mathbb D\), zero-freeness of \(\theta\) yields the bounded analytic function
\[
 b_\lambda(z)=\frac{1-\theta(z)/\theta(\lambda)}{z-\lambda}
\]
using the removable value at \(\lambda\). The compression of multiplication by \(b_\lambda\) is a two-sided inverse to \(C^*-\lambda I\), by the displayed Bezout identity. No point outside the closed disk is in the spectrum of the contraction \(C^*\). This proves (2), and the nonempty spectrum of \(C^{-1}\) also lies on \(\mathbb T\).

## 3. The counterexample with the exact disk spectrum

Fix \(0<\delta\le\sqrt{1-\omega_1}\) and set
\[
 \mathcal H=\{h+\delta z y : h\in\mathcal H_0,\ y\in K_\theta\},
 \qquad \|h+\delta z y\|_{\mathcal H}^2=\|h\|_{\mathcal H_0}^2+\|y\|_{H^2}^2.
 \tag{3}
\]
The representation in (3) is injective: if \(zy\in\mathcal H_0\), applying \(L_0\) gives \(y\in\mathcal H_0\), and (1) applies. Thus (3) is a genuine Hilbert space of holomorphic functions, included continuously into \(H^2\), with bounded evaluations. It contains the constant function \(1\) and \(\langle h+\delta z y,1\rangle=h(0)\), which is evaluation at zero.

Its backward shift is
\[
 L(h+\delta z y)=(L_0h+\delta y(0))+\delta z C y.
\]
Write \(h_n=\sqrt{\omega_n} x_n\). The new constant coefficient in the first summand is \(\sqrt{\omega_1}x_1+\delta y(0)\), whose squared norm is at most \(|x_1|^2+|y(0)|^2\) by the choice of \(\delta\). All other coefficients of \(L_0h\) have squared norm sum at most \(\sum_{n\ge2}|x_n|^2\). Since \(\|Cy\|_{H^2}^2=\|y\|_{H^2}^2-|y(0)|^2\), this proves the contraction property. For \(n\ge1\), the same decomposition reads
\[
 L^n(h+\delta z y)=\big(L_0^n h+\delta(C^{n-1}y)(0)\big)+\delta z C^n y,
\]
which tends to zero in the (3) norm by the strong stability of both diagonal backward shifts.

Since \(zy=C^{-1}y-(C^{-1}y)(0)\), multiplication by \(z\) on (3) has the bounded upper triangular form
\[
 (h,y)\longmapsto\big(M_z h-\delta (C^{-1}y)(0)\,z,\ C^{-1}y\big).
\]
Both diagonal operators have spectral radius one, so for \(|\lambda|>1\) the triangular \(M_z-\lambda\) has a bounded inverse by block substitution. For each \(\lambda\in\mathbb D\) evaluation at \(\lambda\) is a nonzero functional annihilating the range, so the spectrum is exactly \(\overline{\mathbb D}\). In fact the range is exactly the evaluation kernel: the holomorphic formula
\[
 \frac{f(z)-f(\lambda)}{z-\lambda}=(I-\lambda L)^{-1}L f(z)
\]
is valid by the Neumann series since \(L\) is contractive. This gives closed range of codimension one. Finally, by construction the closure of the polynomials in \(\mathcal H\) is precisely the closed summand \(\mathcal H_0\), which is proper because \(K_\theta\ne\{0\}\).