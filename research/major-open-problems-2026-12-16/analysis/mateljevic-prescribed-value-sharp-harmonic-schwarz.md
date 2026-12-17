# The sharp prescribed-value Schwarz lemma for unrestricted harmonic ball maps

Research draft, 17 December 2026. Proof independently checked in draft; external novelty review pending.

Mateljević, *Schwarz lemma and Kobayashi metrics for harmonic and holomorphic functions*, J. Math. Anal. Appl. 464 (2018), 78–100, [§2, Definition 11 and Problem 2](https://www.sciencedirect.com/science/article/pii/S0022247X18302816), asks for the optimal prescribed-value differential constants \(K_{\rm har}(p)\) and \(K_c(p)\) for unrestricted and conformal-at-the-point harmonic self-maps of the disk. The first is \(L_{\rm har}(p)/\sqrt{1-|p|^2}\), where \(L_{\rm har}(p)=\sup_{f(0)=p}\|df_0\|\) is the **real operator norm**, not the Wirtinger derivative alone. His Proposition 2.8 bounds \(K_{\rm har}(p)\) between \(4/\pi\) and \(\sqrt2\) and determines it at \(p=0\). Svetlik, [*A note on the Schwarz lemma for harmonic functions*](https://www.pmf.ni.ac.rs/filomat-content/2020/34-11/34-11-15-12336.pdf), p. 3715, restates the nonzero prescribed-value question. The separate conformal-at-a-point part, \(K_c(p)=1\), is already covered by Forstnerič–Kalaj, [Anal. PDE 17 (2024), 981–1003](https://users.fmf.uni-lj.si/forstneric/papers/2024APDEs.pdf), Theorem 2.1 and its planar corollary. The exact unrestricted part is proved here, including the higher-dimensional center problem invited in Mateljević's discussion following Proposition 2.8.

### 1. Exact formula and equality

Let \(d\ge2\), let \(H\) be a real Hilbert space of dimension at least two, and write \(\mathbb B_H\) for its open unit ball. Put \(X=\zeta_1\) for \(\zeta\) uniform on \(S^{d-1}\), with expectations taken against normalized surface measure. For \(s\in[0,1)\) define \(t=t_d(s)\) by
\[
 s=\mathbb E\frac{t}{\sqrt{t^2+X^2}},\qquad
 D_d(s)=d\,\mathbb E\frac{X^2}{\sqrt{t^2+X^2}}. \tag{1}
\]
Use \(t=0\) at \(s=0\), interpreting the integrands almost everywhere. For \(s>0\) the left parameter exists uniquely: the expectation on the right is continuous strictly increasing from zero to one, by \(\mathbb P\{X=0\}=0\) and monotone convergence along increasing \(t\).

**Theorem.** For each \(b\in\mathbb B_H\),
\[
 \max_{\substack{F:B^d\to\mathbb B_H\ {\rm harmonic}\\ F(0)=b}}\|DF(0)\|
       =D_d(\|b\|).
\]
For \(b\ne0\), the equality cases are exactly the Poisson extensions of the boundary functions
\[
 \Phi(\zeta)=\frac{t\,b/\|b\|+\langle\zeta,\xi\rangle e}
                 {\sqrt{t^2+\langle\zeta,\xi\rangle^2}},\qquad
       \xi\in S^{d-1},\quad e\in S_H,\quad e\perp b. \tag{2}
\]
At \(b=0\), replace (2) by \(e\,{\rm sgn}(\langle\zeta,\xi\rangle)\) for arbitrary unit \(e,\xi\).

**Proof.** First \(F=P[\Phi]\) for some Bochner measurable \(\Phi:S^{d-1}\to\overline{\mathbb B_H}\). To verify this even when \(H\) is nonseparable, work in the separable closed linear span of the continuous image of \(F\). Choose \(r_j\uparrow1\) and a weakly convergent subsequence of the functions \(F(r_j\,\cdot)\) in the Hilbert space \(L^2(S^{d-1};H)\). Their limit belongs to the closed convex set \(\|\Phi(\zeta)\|\le1\) a.e. Using the Poisson formula on radius \(r_j\) and the uniform convergence of its kernel at each fixed interior point gives \(F=P[\Phi]\) there (test against each element of \(H\)). The usual normalized ball Poisson kernel \((1-|z|^2)/|z-\zeta|^d\) gives
\[
 b=\int\Phi\,d\sigma,\qquad DF(0)\xi=d\int\langle\zeta,\xi\rangle\,\Phi(\zeta)\,d\sigma.
\]

Suppose \(b\ne0\) and put \(w=b/\|b\|\). For any unit \(\xi\) in the domain and any unit \(e\) in the target, set \(X_\xi=\langle\zeta,\xi\rangle\). The Cauchy–Schwarz inequality in the target, followed by pairing the identically distributed \(X_\xi\) and \(-X_\xi\), gives
\[
\begin{aligned}
 \frac1d\langle DF(0)\xi,e\rangle
 &=\int\langle X_\xi e+t w,\Phi\rangle\,d\sigma -t s \\
 &\le \mathbb E\sqrt{X^2+t^2+2tX\langle e,w\rangle}-t s \\
 &\le \mathbb E\sqrt{X^2+t^2}-t s
  =\mathbb E\frac{X^2}{\sqrt{X^2+t^2}}.
\end{aligned}
\]
The penultimate step uses concavity of the square root on each pair. It is strict if \(\langle e,w\rangle\ne0\), since \(t>0\) and \(X\ne0\) a.e. There is a maximizing \(\xi\) for \(DF(0)\) (the input sphere is compact), and if that derivative is nonzero one may choose \(e\) in its output direction. Equality forces \(e\perp w\), then forces \(\Phi=(X_\xi e+tw)/\|X_\xi e+tw\|\) a.e. Conversely, (2) has mean \(b\) by (1) and the symmetry of \(X_\xi\), and its derivative realizes the bound. Its Poisson extension lies strictly in the open unit ball by strict convexity: equality in the norm at an interior point with strictly positive Poisson kernel would force the nonconstant unit boundary function to have a single value a.e. At \(b=0\) use \(t=0\) in the same pointwise bound; equality forces \(\Phi=e\,{\rm sgn} X_\xi\) and this function has mean zero. \(\square\)

### 2. The disk curve and its normalization

In dimension \(d=2\), write \(X=\cos\theta\) with \(d\theta/(2\pi)\). The exact answer to the unrestricted half of Problem 2 is
\[
 L_{\rm har}(p)=D_2(|p|),\qquad
 K_{\rm har}(p)=\frac{D_2(|p|)}{\sqrt{1-|p|^2}}. \tag{3}
\]
One may equivalently express (1) by the complete elliptic integrals \(\mathcal K(m),\mathcal E(m)\) in parameter \(m=(1+t^2)^{-1}\):
\[
 s=\frac{2t}{\pi\sqrt{1+t^2}}\mathcal K(m),\qquad
 D_2(s)=\frac4\pi\left(\sqrt{1+t^2}\mathcal E(m)
            -\frac{t^2}{\sqrt{1+t^2}}\mathcal K(m)\right).
\]
At \(t=0\) use the integral formula, giving \(D_2(0)=4/\pi\).

The normalized ratio in (3) is strictly increasing in \(s\), from \(4/\pi\) to \(\sqrt2\) as \(s\uparrow1\). In fact this monotonicity holds for \(D_d(s)/\sqrt{1-s^2}\) for each \(d\ge2\). With \(U_t=\sqrt{t^2+X^2}\), \(s(t)=\mathbb E(t/U_t)\), and \(B(t)=\mathbb E(X^2/U_t)\), differentiation at \(t>0\) gives \(s'>0\) and \(B'=-t s'\). The derivative of the ratio has the sign of
\[
 sB-t(1-s^2)=s\,\mathbb E U_t-t
             =t\big[(\mathbb E U_t)(\mathbb E U_t^{-1})-1\big]>0
\]
by strict Cauchy–Schwarz, because \(X^2\) is nonconstant. As \(t\to\infty\), dominated convergence gives \(t^2(1-s)\to\mathbb E X^2/2=1/(2d)\) and \(tD_d(s)\to d\mathbb E X^2=1\); thus the limiting ratio is \(\sqrt d\).

### 3. Arbitrary reference points on the disk

Precomposing by the disk automorphism \(\varphi_z(w)=(z+w)/(1+\bar z w)\), whose derivative at zero has modulus \(1-|z|^2\), preserves harmonicity. Hence for any harmonic \(F:\mathbb D\to\mathbb B_H\),
\[
 (1-|z|^2)\|DF(z)\|\le D_2(\|F(z)\|).
\]
This is sharp for every prescribed \(z\) and interior \(F(z)\); the equality cases pull back to those of §1. In particular the universal constant \(4/\pi\) is improved at every point with a nonzero **local** value, since \(D_2\) is strictly decreasing by (1).

A different question holds the value \(f(0)=b\) fixed while measuring the derivative at \(z\), for a disk self-map. Then the unconditioned Colonna constant is still attained at \(z\) **if and only if**
\[
 |b|\le\frac4\pi\arctan |z|.
\]
Indeed equality forces \(f(z)=0\) by the strict decrease and makes \(f\circ\varphi_z\) a unit multiple of a rotated half-circle extremal in §1. Its magnitude at \(\varphi_z^{-1}(0)=-z\) can attain, by varying the input rotation, every value between zero and \((4/\pi)\arctan |z|\): the real half-circle Poisson integral is \((4/\pi)\operatorname{Re}\arctan w\) up to input rotation, with range on \(|w|=r\) given by \(\operatorname{Re}\arctan w=\tfrac12\arctan(2\operatorname{Re}w/(1-r^2))\). Choose the target rotation to give \(b\) exactly. If \(|b|\) is larger, no equality is possible. The conditional maximum is attained (normal compactness for bounded planar harmonic maps; the fixed interior value rules out a boundary-valued limit), so the bound is then strictly smaller.

### Prior scope

Colonna's 1989 unconstrained sharp constant and Mateljević's \(p=0\) case are not new. Kovalev–Yang, [arXiv:2001.09465](https://arxiv.org/abs/2001.09465), Theorems 4.1 and 5.1, describe the admissible derivative body at zero target value; the constant freedom there is removed by antisymmetrization, not by conditioning on arbitrary \(b\ne0\). The nearby [Knežević–Mateljević preprint, arXiv:2609.19609](https://arxiv.org/html/2609.19609v1), treats the unrestricted zero-value norm (Proposition 6.1), prescribed values under conformality at the point (Theorem 6.2), and optimal intermediate pointwise distortion constants specifically at zero value (§8). Those results do not supply (1) under a nonzero prescribed value and no conformality condition. The extremals here have rank-one differential; they are not harmonic homeomorphisms or conformal-at-a-point extremizers. No solution of any prescribed finite-distortion problem at nonzero value is asserted.
