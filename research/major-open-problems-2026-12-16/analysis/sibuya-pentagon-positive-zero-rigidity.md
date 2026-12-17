# Positive-zero rigidity for the Sibuya–Cameron pentagon

**Research manuscript, 17 December 2026. The proof passed an independent adversarial audit. Literature priority remains provisional, including the full 1988 paper.**

Put \(\alpha=2\pi/5\), \(\omega=e^{i\alpha}\), and \(\rho=5/6\). Consider
\[
              f(z)+f(\omega z)f(\omega^{-1}z)=1.                 \tag{1}
\]
Among all **nonconstant entire functions whose zeros are all positive real numbers**, there is a unique solution of (1) up to positive input dilation. Thus the cubic Stokes multiplier, with its normalization as in Eremenko's reference below, is the unique such solution after fixing its first zero to be 1. No growth or spacing assumption is imposed. Every such solution has simple zeros and a constant \(C>0\) such that its zero count satisfies
\[
                   |N(r)-Cr^{5/6}|\le 5/7\qquad (r>0).        \tag{2}
\]
The bound and uniqueness are deduced from the functional equation rather than input from cubic spectral asymptotics. This says nothing about classification of solutions with zeros on several rays or the existence of exact radial distributions at other angles.

**Exact historical scope.** Y. Sibuya and R. Cameron published the [pentagon equation and an entire solution](https://link.springer.com/book/10.1007/BFb0060041) in LNM 312 (1973), pp. 194–202. Sibuya's [1984 survey, §§3–5](https://www.numdam.org/item/RCP25_1984__34__91_0/) discusses several families and the Hilbert-90-type representation; his subsequent [Analysis paper](https://doi.org/10.1524/anly.1988.8.34.271) is 8(3–4), 271–296, **1988** according to the publisher, rather than the year 1998 in some later references. Its accessible publisher page does not expose the full text. Eremenko's [2015 preprint, §1, p. 3 of the PDF](https://arxiv.org/pdf/1510.02504#page=3) explicitly states (1), and records that a Stokes multiplier for \(-y''+(z^3-\lambda)y=0\) solves it with all zeros positive; the spectral positivity comes from [Shin](https://arxiv.org/abs/hep-ph/0207251). Eremenko's [2017 problem sheet](https://www.math.purdue.edu/~eremenko/dvi/radial.pdf) raises uniqueness in the discussion of this positive-zero example. Its displayed equation has the opposite sign on the right, and its “up to rotation” must at least allow positive scaling, since \(f(az)\) is a solution for every \(a>0\). Read literally, the opposite-sign equation \(f(\omega z)f(\omega^{-1}z)=f(z)-1\) has only the two constant entire solutions: \(a=f(0)\) satisfies \(a^2=a-1\); a first nonconstant Taylor term of degree \(m\) would require \(2a\cos(2\pi m/5)=1\), impossible for those nonreal \(a\). For (1), unrestricted uniqueness is already false, e.g. precomposition of the cubic example by \(z^6\) gives another entire solution of a different order. The theorem concerns exactly the positive-zero normalization, not the unrestricted literal statement.

## 1. Product and exact phase quantization

Let \(f\) be as in the theorem. A nonconstant polynomial cannot satisfy (1), by comparing its degree with that of the product. A zero of \(f\) produces 1-points at both its rotations \(\omega^{\pm1}\); conversely a 1-point has one of those rotations a zero, directly from (1). If there were finitely many zeros, there would be finitely many 1-points too, contradicting the great Picard theorem at infinity. Thus the zero ray and each of the two 1-point rays contain infinitely many corresponding points. By the finite-order theorem of Edrei as quoted in [Bergweiler–Eremenko–Hinkkanen, Thm. A](https://arxiv.org/pdf/1509.03283) and their Thm. 4, the order is \(\pi/(2\pi-2\alpha)=5/6\): the rays satisfy their exact minimality and separation hypotheses and their largest gap is \(2\pi-2\alpha\). In particular, Hadamard factorization gives
\[
  f(z)=a\prod_{j\ge1}(1-z/E_j),\qquad E_j>0,\quad\sum_j E_j^{-1}<\infty .
\tag{3}
\]
The zeros are initially listed with multiplicity; \(a=f(0)\) is a root of \(a+a^2=1\) and real. Since \(f'(0)=-a\sum_j E_j^{-1}\ne0\), differentiating (1) at zero gives \(1+2a\cos\alpha=0\), so \(a=-(1+\sqrt5)/2\). The real coefficients of (3) give \(f(\bar z)=\overline{f(z)}\).

For every \(t>0\), the modulus \(|f(te^{i\vartheta})|\) is strictly increasing on \(0\le\vartheta\le\pi\): each positive-zero factor has increasing modulus as its squared modulus is \(1-2(t/E_j)\cos\vartheta+(t/E_j)^2\); convergence and one fixed factor give strictness away from the zero case, which is immediate. Suppose that \(q=f(\omega t)\) is positive real. Then (1) at \(t\) gives \(f(t)=1-q^2\). If \(q\ne1\), (1) at \(\omega t\) gives \(f(\omega^2t)=(1-q)/(1-q^2)=1/(1+q)\). Since \(0<\alpha<2\alpha<\pi\), strict angular monotonicity would give
\[
                    |1-q^2|<q<1/(1+q).
\]
The first inequality implies \(q^2+q>1\), and the second \(q^2+q<1\), contradiction. Therefore \(f(\omega t)>0\) real occurs precisely when \(f(\omega t)=1\), equivalently when \(f(t)=0\).

Use the continuous phase
\[
  A(r)=\sum_j \psi(r/E_j),\qquad
  \psi(v)=\arg(1-\bar\omega v)\in[0,\pi-\alpha),\quad v\ge0 ,
\tag{4}
\]
with each branch equal to zero at \(v=0\). The absolute convergence in (3) ensures that \(A(r)\) and its derivative converge locally uniformly on \([0,\infty)\). In fact \(\psi'(v)=\sin\alpha/(1-2v\cos\alpha+v^2)>0\). We have \(f(\omega r)=-|f(\omega r)|e^{-iA(r)}\); the initial sign is essential. The phase starts at zero, is strictly increasing with positive derivative, and tends to infinity by monotone convergence because there are infinitely many factors and \(\psi(+\infty)=\pi-\alpha>0\). At a 1-point of \(f(\omega r)\) its derivative in \(r\) has a nonzero imaginary part (the phase has nonzero derivative and the modulus is one). In the identity \(1-f(\omega r)=f(r)f(\omega^2 r)\), the last factor is nonzero for positive \(r\). Thus every zero on the positive ray is simple. Increasingly indexed, they now satisfy
\[
        A(E_j)=(2j-1)\pi,\qquad
        N(r)=\#\{j:E_j\le r\}
            =\left\lfloor \frac{A(r)}{2\pi}+\frac12\right\rfloor.
\tag{5}
\]
In particular \(|N(r)-A(r)/(2\pi)|\le 1/2\) for all \(r>0\), including at the crossings.

## 2. A biased renewal equation for the count

By Stieltjes integration by parts (or by summing the integral for each positive summand),
\[
  A(r)=\int_0^\infty N(rt) k(t)\,dt,\qquad
  k(t)=\frac{\sin\alpha}{1-2t\cos\alpha+t^2}.
\tag{6}
\]
Indeed \(-\frac{d}{dt}\psi(1/t)=k(t)\), \(\psi(1/t)\to0\) as \(t\to\infty\), and Tonelli applies. Write
\[
 \begin{split}
 F(s)&=e^{-\rho s}N(e^s),\\
 R(s)&=e^{-\rho s}\bigl[N(e^s)-A(e^s)/(2\pi)\bigr],\\
 K(u)&=(2\pi)^{-1} e^{(1+\rho)u} k(e^u).
 \end{split}
\tag{7}
\]
If \(P F(s)=\int F(s+u)K(u)\,du\), then (6) gives \(F=PF+R\), with all terms pointwise finite. The Mellin integral of \(k\) is
\[
 I(v)=\int_0^\infty t^v k(t)\,dt
     =\frac{\pi\sin((\pi-\alpha)v)}{\sin(\pi v)}\qquad (|v|<1),
 \quad I(0)=\pi-\alpha .
\tag{8}
\]
For \(-1<v<0\), partial fractions \((2i)^{-1}(1/(t-\omega)-1/(t-\bar\omega))\) and the beta integral with the principal powers of \(-\omega,-\bar\omega\) give the identity. Substitution \(t\mapsto1/t\) gives evenness and the other half. At \(\rho=5/6\) we get \(I(\rho)=2\pi\). Thus \(K\) is a probability density, positive on all of \(\mathbb R\), with
\[
    \int e^{b u}K(u)\,du=I(\rho+b)/(2\pi)
         \quad\text{for }|\rho+b|<1 ,
\tag{9}
\]
and the integral diverges otherwise, by the density's two exponential tails. The function \(I\) is even and strictly convex (differentiate under the integral on compact subintervals of \((-1,1)\)), so the only real \(b\) for which (9) is 1 are \(0,-2\rho\). In particular for \(X\) with density \(K\), \(\mathbb E e^{-\rho X}=I(0)/(2\pi)=3/10<1\).

By (5), \(|R(s)|\le e^{-\rho s}/2\) everywhere. At \(s\to-\infty\) the count is zero and \(A(e^s)=O(e^s)\) by (3)–(4); hence \(R(s)=O(e^{(1-\rho)s})\) there. Therefore \(\sum_{\ell\in\mathbb Z}\sup_{[\ell,\ell+1)}|R|<\infty\). Let \(S_n\) be the random walk with increments of law \(K\), \(S_0=0\). For every start \(s\) and any unit interval \(J\), the expected occupation count of \(s+S_n\) in \(J\) is at most \(\sum_{n\ge0}\Pr(S_n\le1)\). Indeed, condition at its first entrance time, after which any later membership requires displacement at most 1. By the exponential moment at \(-\rho\) this upper bound is at most \(e^\rho/(1-3/10)\), uniformly. Consequently
\[
 G(s)=\sum_{n\ge0}\mathbb E R(s+S_n)
\]
is absolutely convergent and bounded uniformly in \(s\), and the same absolute convergence justifies \(G=R+PG\). The global pointwise bound on \(R\) also gives the sharper estimate
\[
                        |G(s)|\le \frac57 e^{-\rho s}.         \tag{10}
\]

Set \(H=F-G+\|G\|_\infty\), nonnegative pointwise. It is locally integrable and \(PH=H\), finite everywhere. Apply the positive form of [Deny's convolution theorem, Thm. 3 and §6](https://numdam.org/item/SBCD_1959-1960__4__A5_0.pdf): the positive locally finite Radon measure \(H(s)\,ds\) is invariant under convolution by the reflected law of \(X\), whose support generates \(\mathbb R\), and is a positive mixture of densities \(e^{bs}\) with \(\mathbb E e^{bX}=1\). This formulation does not require boundedness of \(H\) at \(+\infty\). By (9) the density is \(A_0+B_0e^{-2\rho s}\), \(A_0,B_0\ge0\), almost everywhere. It agrees everywhere since \(PH=H\) pointwise and \(K\) is absolutely continuous. At \(-\infty\) we have \(F=0\) eventually and \(G\) bounded, so \(B_0=0\). Thus \(F=C+G\) for a constant \(C\). Nonnegativity of \(F\) and (10) imply \(C\ge0\); if \(C=0\) then \(N(r)\le5/7\) by (10), contrary to infinitely many zeros. This proves \(C>0\) and (2).

## 3. Strict comparison modulo dilation

For two solutions as above, (2) ensures that their increasing zero sequences \(E_j,\widetilde E_j\) have a finite positive limiting ratio. Positive input dilation of one solution makes \(E_j/\widetilde E_j\to1\), preserving (1) and the exact phase targets (5). If the sequences then differ, interchange them if necessary so \(M=\sup_j\log(E_j/\widetilde E_j)>0\). The supremum is attained at a finite index \(k\), since the log discrepancies tend to zero. Consequently
\[
       E_k/E_j\ge\widetilde E_k/\widetilde E_j\quad\text{for all }j,
\]
with strict inequality for at least one \(j\). The strictly increasing \(\psi\) of (4) makes the first solution's phase at \(E_k\) strictly greater than the second one's phase at \(\widetilde E_k\), contradicting their common target \((2k-1)\pi\). All zeros coincide, and the same \(a\) in (3) makes the functions equal. Existence of the normalized representative comes from the earlier cubic example, cited above.

## Literature boundary

Avila's [convergence of exact quantization](https://arxiv.org/abs/math/0306218), especially the weak contraction / uniqueness within a fixed asymptotic class, is close prior and motivates comparing phase-fixed zero sequences. Eremenko already applies Avila to related positive-zero spectral products in §2 of the 2015 preprint. The steps not supplied by that conditional uniqueness are showing every positive-real phase crossing actually lies at the value 1 for the pentagon equation, and obtaining a fixed exact power-law tail from the original entire function by the signed-remainder renewal equation, without assuming matching leading zero asymptotics. The full 1988 paper itself remains a best-priority check if access is available; its 1984 precursor and the later sources above do not give this positive-zero classification. No novelty is asserted for the cubic Stokes solution, for spectral positivity, or for related eigenvalue asymptotics obtained by analyzing that differential operator.
