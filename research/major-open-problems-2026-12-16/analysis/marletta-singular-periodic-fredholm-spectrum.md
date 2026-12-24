# A positive Fredholm determinant and the real spectrum of the degenerate periodic convection–diffusion operator

For the singular operator studied by [Boulton–Levitin–Marletta (2010), arXiv:0801.0172v2](https://arxiv.org/html/0801.0172#S1) and [arXiv:1004.2355](https://arxiv.org/html/1004.2355#S1), a simple covariance Fredholm determinant gives real, algebraically simple discrete spectrum without their half-period antisymmetry or simple outer zeros. It also gives the sharp spectral counting law for the flat-exit examples in the [growth companion](marletta-singular-ode-sharp-growth.md) to [Marletta’s 2010 ESF growth-order problem](https://nsa.fjfi.cvut.cz/problems/01_ESF_2010/2010-09/2010-09_ESF_Marletta.pdf#page=1).

## 1. Positive determinant identity

Let \(a\in C^1[0,L]\), \(a(0)=a(L)=0\), \(a'(0)>0\) and \(a>0\) on \((0,L)\). Let \(y(0,E)=1\) denote the regular solution of \((a y'+y)'=Ey\). For \(0<t<x<L\), set \(V(x,t)=1-\exp(-\int_t^x a^{-1})\), with \(V(L,t)=1\), and let \(V\) be the corresponding triangular operator. Elementary integration at zero gives \(y=1+E V y\) (and the continuous terminal value), as proved in the companion. With \(A'(x)=1/a(x)\) define the positive operator \(K\) on \(L^2(0,L)\) by
\[
k(x,t)=\exp\bigl(-|A(x)-A(t)|/2\bigr).
\]
The additive constant in \(A\) has no effect. Then
\[
D(E):=y(L,E)=\det(I+E K). \tag{1}
\]
In fact \(K\) is the integral of the positive rank-one operators \(v_\xi v_\xi^*\), \(v_\xi(x)=e^{i\xi A(x)}\), against the Cauchy probability density \([2\pi(\xi^2+1/4)]^{-1}\). The Bochner integral in trace class is justified by continuity of \(v_\xi\) in \(L^2\), the uniform trace \(L\), and the elementary Cauchy characteristic function. In particular \(\operatorname{Tr}K=L\). If its quadratic form were zero on \(h\), the Fourier transform of the pushforward under \(A\) of \(h(x)\,dx\) would vanish everywhere, first almost everywhere for the positive Cauchy density and then by continuity. Since \(A\) is strictly increasing, Fourier uniqueness yields \(h=0\) almost everywhere. Thus the positive eigenvalues \(t_j\) of \(K\) are infinite in number and \(\sum_j t_j=L\).

For ordered \(0<x_1<\dots<x_n<L\),
\[
\det[k(x_i,x_j)]_{i,j=1}^n=\prod_{i=1}^{n-1}\!\left(1-e^{-(A(x_{i+1})-A(x_i))}\right).
\tag{2}
\]
Subtract \(e^{-(A(x_{i+1})-A(x_i))/2}\) times row \(i\) from row \(i+1\), starting at the last row, to get an upper triangular matrix with precisely these factors on the diagonal after its first entry. In the Fredholm determinant expansion, symmetry cancels the \(1/n!\) when integrating over ordered points. The integrand (2) is exactly the \(n\)-th Volterra iterate at \(L\), since its final-point kernel is \(V(L,x_n)=1\). One can first use the usual continuous-kernel expansion on \([\delta,L-\delta]\); its compression \(P_\delta K P_\delta\) converges in trace norm by the rank-one integral (uniform error at most \(2\sqrt{2L\delta}\)), and the expansions converge by the bound \(L^n/n!\) on the coefficients. This proves (1) also at the degenerate endpoints. In particular all zeros of \(y(L,E)\) are negative real, and their reciprocals in absolute value sum to \(L\), counting multiplicity.

## 2. Exact domain and resolvent with arbitrary flat outer zeros

Extend \(a\) oddly to \([-L,L]\), assume it is \(C^2\) there, and require \(0<a'(0)<2\). No relation \(a(x+L)=-a(x)\) is imposed. In \(L^2(-L,L)\), take the maximal periodic distributional realization \(H=iT\), where
\[
Tu=(a u'+u)',\qquad 
\mathcal D(T)=\{u\in L^2:Tu\in L^2\text{ distributionally},\ u(-L)=u(L)\}.
\]
Endpoint values in this definition are well defined. Indeed, for \(u\) in the distributional maximal domain before imposing endpoint equality, \(S=a u'+u\) belongs to \(H^1(-L,L)\) because \(S'\in L^2\). On each open half the equation \(a u'+u=S\) is regular in its interior. On the positive side the unique \(L^2\) solution at zero is
\[
u(x)=S(0)+\int_0^x V(x,t)S'(t)\,dt .
\tag{3}
\]
This is obtained by an integrating factor; the bounded particular solution is (3), and the homogeneous solution is a multiple of \(e^{-A(x)}\asymp x^{-1/a'(0)}\), not in \(L^2\). The comparability uses \(a(x)=a'(0)x+O(x^2)\). On the negative side reflect \(x\mapsto-x\); the same equation holds with \(S(-x)\). As \(x\uparrow L\), (3) tends to \(S(L)\) by dominated convergence; the negative trace is \(S(-L)\). Both origin traces are \(S(0)\).

For \((T-E)u=F\), put \(u_\pm(x)=u(\pm x)\), \(F_\pm(x)=F(\pm x)\), \(0<x<L\). Formula (3) and its reflection give
\[
u_+=c\,y(\cdot,E)+(I-EV)^{-1}V F_+,\qquad
u_-=c\,y(\cdot,-E)-(I+EV)^{-1}V F_-.\tag{4}
\]
These formulas reconstruct a global distributional solution: define \(S=c+\int_0^x(Eu+F)\); the first-order relation holds on each half and \(a u\) is continuous at zero with locally integrable derivative \((a'-1)u+S\), so no point mass is introduced. The inverses in (4) are entire operator functions by \(\|V^k\|_{2\to2}\le L^k/k!\) (the iterated kernel is bounded by \((x-t)^{k-1}/(k-1)!\), then use Schur's test). Also \(V:L^2\to C[0,L]\) is bounded, and \(V\) is Hilbert–Schmidt as an \(L^2\) operator. Periodicity determines \(c\) by a single linear equation with coefficient \(D(E)-D(-E)\); the two forcing contributions evaluated at \(L\) are bounded linear functionals. Thus if the coefficient is nonzero, (4) gives a bounded compact inverse of \(T-E\). If it is zero, the homogeneous solution with \(c=1\) is periodic and has \(u(0)=1\). This proves directly that the spectrum is exactly the zero set of \(D(E)-D(-E)\); the resolvent is nonempty by the next paragraph, which also gives closedness. The domain is dense since it contains \(C_c^\infty(-L,L)\).

If \(\Re E>0\), every positive \(t_j\) satisfies \(|1+Et_j|>|1-Et_j|\); taking products gives \(|D(E)|>|D(-E)|\). To justify strictness, a zero factor on the right is immediate; otherwise its product is nonzero by trace summability and the first strict ratio already bounds the limiting ratio away from one. The reverse holds when \(\Re E<0\). Hence \(T\) has purely imaginary spectrum and \(H=iT\) purely real spectrum. This includes the cubic and arbitrarily flat exits, not just a statement about eigenvalues of a formal shooting equation.

## 3. Quantization, simplicity, and the flat-exit counting law

On the imaginary axis the exact phase is
\[
\Theta(s)=\Im\log D(i s)=\sum_j\arctan(s t_j).
\tag{5}
\]
Trace summability gives local uniform differentiability, \(\Theta'(s)=\sum_j t_j/(1+s^2 t_j^2)>0\). By infinite rank \(\Theta(s)\to+\infty\) as \(s\to+\infty\), and it is odd. Then \(D(i s)-D(-i s)=2i|D(i s)|\sin\Theta(s)\), and its zeros are simple and exactly \(\Theta(s)\in\pi\mathbb Z\). Geometric multiplicity is one in (4); the meromorphic inverse (4) has at most a simple pole at each of these zeros, so algebraic multiplicity is one as well. If \(N_+(r)\) counts the eigenvalues of \(H\) in \((0,r]\), equation (5) gives \(N_+(r)=\lfloor\Theta(r)/\pi\rfloor\).

More broadly, whenever \(\log D(r)\) is regularly varying of index \(0<\rho\le1\), 
\[
N_+(r)\sim \frac{\sin(\pi\rho/2)}{\pi}\,\log D(r).
\tag{6}
\]
For a self-contained proof, define \(\log D(z)=\sum_j\log(1+zt_j)\) with the principal branches on the slit plane \(\mathbb C\setminus(-\infty,0]\). On each compact subset there, \(|\log(1+z u)|\le C\,\log(1+u)\) for all \(u\ge0\): use the Taylor bound at zero, the logarithmic bound at infinity, and compactness elsewhere. The normalized holomorphic functions \(\log D(rz)/\log D(r)\) are therefore locally bounded, and converge on \(z>0\) to \(z^\rho\) by regular variation. Montel and the identity theorem give local uniform convergence to the principal power on the slit plane. Evaluation at \(z=i\) proves (6) through (5).

In particular, for the original \(a=\varepsilon f\), the companion’s growth law gives \(N_+(r)\sim (\ell_L/(\sqrt2\,\pi))\sqrt r\) for a simple exit, \(\ell_L=\int_0^L a^{-1/2}\). If \(a(L-t)\sim c t^m\) with \(m>2\), it gives the different law
\[
N_+(r)\sim
\frac{\sin(\pi(1-1/m)/2)}{\pi c^{1/m}}
\left(\int_0^\infty\frac{2\,du}{1+\sqrt{1+4u^m}}\right) r^{1-1/m}.
\]
For the companion’s smooth flat \(a=\varepsilon\sin x\,\exp(1-\sec^2(x/2))\) on \((0,\pi)\), it gives \(N_+(r)\sim 2r/(\pi\sqrt{\log r})\). These different exponents concern the actual periodic operator.

## 4. Scope compared with prior work

The purely real spectrum in the balanced/simple-endpoint model is old, not a new solution of that narrower spectral problem. [Boulton–Levitin–Marletta, arXiv:0801.0172v2 §§1, 3](https://arxiv.org/html/0801.0172#S3) already derive the periodic boundary comparison, prove the zero-axis restriction for the endpoint shooting function in their class, and prove reality there; [arXiv:1004.2355 §§1, 3–4](https://arxiv.org/html/1004.2355#S1) prove compactness and Schatten bounds, with \(f(x+\pi)=-f(x)\) in (1.2), hence nondegenerate outer zeros. The related bounded triangular kernel is also explicit in [Boulton–Marletta, arXiv:2310.13611v2 §3, eqs. (9), (13)](https://arxiv.org/html/2310.13611#S3), in their model with nonzero outer endpoint coefficients. It is the positive determinant identity (1) at a singular exit and its full consequences above that are at issue here; Gelfand–Yaglom/Fredholm determinant comparisons are classical in regular Sturm–Liouville theory. A targeted check did not locate the exact formula for this degenerate periodic model or the flat-exit spectral law in the earlier primary work; this is not a guarantee of priority.
