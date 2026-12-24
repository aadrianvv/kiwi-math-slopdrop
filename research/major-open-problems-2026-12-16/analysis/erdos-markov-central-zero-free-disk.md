# A uniform strict Markov factor from a fixed central zero-free disk

## 1. The exact question

Tamás Erdélyi, *A Markov-Type Inequality for the Derivatives of Constrained Polynomials*, J. Approx. Theory **63** (1990), 321–334, [§9, printed p.334, the displayed conjecture](https://people.tamu.edu/~terdelyi/papers-online/MCP.pdf#page=14), attributes the following question to Paul Erdős: for every \(0<r<1\), are there \(c(r)<1\) and \(n_0(r)\) such that
\[
\|p'\|_{[-1,1]}\le c(r)n^2\|p\|_{[-1,1]}
\quad(p\in S_n^0(r),\ n\ge n_0(r))?
\]
Pages 321–322 define \(S_n^0(r)\) as the real polynomials of degree at most \(n\) with no zero in \(\{|z|<r\}\), including complex zeros. The threshold \(n\ge n_0(r)\) is visible in the original display (some text extractions omit it entirely).

We prove this for **complex** polynomials of degree at most \(n\). No exact optimal value of \(c(r)\) is asserted.

The 1990 theorem, pp.322–323, gives the two-sided order \(n+(1-r)n^2\) up to constants in the real zero-free case, but does not give a leading factor strictly below one for small \(r\). Related but distinct exact hypotheses in Erdélyi's [Illinois J. Math. 42 (1998), 544–563, Theorems 2.1–2.2](https://doi.org/10.1215/ijm/1255985460) are a disk of radius **one** with possibly some zeros, or disks **at the endpoints**. The second, diamond-shaped region question in 1990 §9 is not the target here: Halász determined its order in [J. Approx. Theory 101 (1999), 148–155](https://doi.org/10.1006/jath.1999.3363); see Erdélyi's [survey, §4](https://people.tamu.edu/~terdelyi/papers-online/erdos.pdf#page=7). Targeted searches for the exact small central disk, with “strict,” “conjecture,” Erdős/Erdélyi and later restricted-zero Markov literature, and direct code searches in the Kiwi and Cinna repositories did not locate an earlier proof of this particular strict-constant statement. This is a literature search, not a proof of priority.

## 2. Loss in the Bernstein–Walsh growth rate

Normalize \(p\ne0\) to \(\|p\|_{[-1,1]}=1\). Write
\[
u(z)=n^{-1}\log |p(z)|,\qquad g(z)=-\log|\zeta(z)|,\qquad
\zeta(z)=\bigl(z+\sqrt{z^2-1}\bigr)^{-1}.
\]
The branch is chosen to make \(|\zeta(z)|<1\) off \([-1,1]\). In the extended plane, \(\zeta\) maps the slit exterior onto the unit disk, taking \(\infty\) to \(0\); its inverse is \(z=(\zeta+\zeta^{-1})/2\). Set \(g=0\) on the interval by continuity. Bernstein–Walsh in this case is immediate: \(\zeta^n p((\zeta+\zeta^{-1})/2)\) is a polynomial in \(\zeta\), bounded by \(1\) on the unit circle, so \(u\le g\). In particular \(v=g-u\) is nonnegative and superharmonic in the slit exterior, with the value \(+\infty\) allowed at zeros. It also extends superharmonically at \(\zeta=0\): there it is \(-(1-\deg(p)/n)\log|\zeta|\) plus a harmonic function.

Fix \(R=r/2\) and \(M>1+\max_{|z|\le R}g(z)\). Because \(p\) has no zeros on a neighborhood of \(\{|z|\le R\}\), \(H=M-u\) is a positive harmonic function there. Also \(H(0)\ge M\). For \(0<y<R\), putting \(t=y/R\), the pointwise average of the two normalized disk Poisson kernels for \(iy,-iy\) on \(|z|=R\) is at least
\[
\frac{1-t^2}{1+t^2}\ge1-2t^2.
\]
Indeed the two denominators are \(1+t^2\mp2t\sin\theta\); average their reciprocals. The circle Poisson formula gives
\[
\frac{u(iy)+u(-iy)}2\le M-(1-2t^2)H(0)\le 2Mt^2
\]
when \(t<1/2\). No lower bound on \(p(0)\), and no reality of its coefficients, is required.

Fix \(0<y<\min\{R/4,\,R^2/(16M)\}\). As \(g(iy)=g(-iy)=\operatorname{arsinh}y\ge y/2\), for at least one of \(a_+=iy,a_-=-iy\) we have \(v(a_\pm)\ge y/4\). The nonnegative \(v\) is harmonic on both disks of radius \(y/2\) about these points, because they are off the slit and inside the forbidden disk. Harnack gives \(v\ge b=y/12\) on the respective closed disk \(B_\pm=\overline B(a_\pm,y/4)\). All these choices are independent of \(p,n\); only the sign varies.

For a sign with this deficit, put \(D_\pm=\zeta(B_\pm)\), \(w_\pm=\zeta(a_\pm)\), and use the disk Green function
\[
G(w,w_\pm)=\log\left|\frac{1-\overline{w_\pm}w}{w-w_\pm}\right|
 =\frac12\log\left(1+\frac{(1-|w|^2)(1-|w_\pm|^2)}{|w-w_\pm|^2}\right).
\]
It is continuous and bounded on \(\partial D_\pm\); take \(L_\pm=1+\max_{\partial D_\pm}G\). On the complement of \(D_\pm\) in the unit disk, the minimum principle gives
\[
v(\zeta^{-1}(w))\ge (b/L_\pm) G(w,w_\pm).
\]
Indeed on \(\partial D_\pm\) there is the uniform deficit, on the unit circle the lower limit is nonnegative since \(v\ge0\) and \(G\to0\), and \(w=0\) is an ordinary interior point in the superharmonic sense just explained. Singularities at other zeros are upward and cause no difficulty for the minimum principle.

For \(|w|\) close enough to \(1\), uniformly in \(w\), the displayed Green formula gives \(G(w,w_\pm)\ge c_\pm(1-|w|^2)\ge c'_\pm(-\log|w|)\) with positive constants: bound the denominator by \((1+|w_\pm|)^2\), use \(\log(1+s)\ge s/2\) for \(0\le s\le1\) on that lower estimate, and use \(-\log|w|\le2(1-|w|^2)\) for \(|w|\ge1/2\). Choose the same annulus close to the circle for both signs and away from both \(D_\pm\). We conclude that some \(\rho=\rho(r)<1\), which can be taken at least \(1/2\), satisfies
\[
|p(z)|\le \exp\{\rho n g(z)\}\tag{1}
\]
on a fixed neighborhood of the whole interval \([-1,1]\) (including real points of it by normalization). This answers the growth-rate issue; using a Cauchy bound directly would lose the sharp numerical constant needed at the final step.

## 3. Entire limits recover the exact derivative normalization

The classical Bernstein inequality
\[
|p'(x)|\le n/\sqrt{1-x^2}\quad(-1<x<1)
\]
holds also for complex \(p\) under this normalization, by the trigonometric Bernstein inequality for \(p(\cos t)\) (or by taking the real part after rotating the phase of the derivative at \(x\)).

Consider any sequence of such polynomials with \(n\to\infty\) and maximizing points \(x_n\) for \(|p_n'|\). Along any subsequence where \(n\sqrt{1-x_n^2}\to\infty\), the normalized derivative tends to zero by Bernstein. Otherwise, when taking a subsequence along a positive limsup, \(n\sqrt{1-x_n^2}\) is bounded after extraction and \(x_n\to +1\) or \(-1\). Keep that sign \(\varepsilon\) fixed and write \(x_n=\varepsilon\cos(s_n/n)\) with \(s_n=n\arccos(\varepsilon x_n)\ge0\) bounded; pass to \(s_n\to s\).

The even entire functions \(F_n(z)=p_n(\varepsilon\cos(z/n))\) satisfy
\[
|F_n(z)|\le e^{\rho|\operatorname{Im} z|}
\]
on any fixed compact set for all sufficiently large \(n\). This follows from (1) and \(g(\varepsilon\cos w)=|\operatorname{Im}w|\), directly from \(z=(\zeta+\zeta^{-1})/2\). Montel gives a locally uniform entire limit \(F\), even and bounded by \(1\) on the real axis. Bernstein's entire-function inequality, applied twice, gives \(\|F''\|_{\mathbb R}\le\rho^2\).

For clarity, the required classical bound follows directly from residues: if an entire \(f\) obeys \(|f(x+iy)|\le C e^{\rho |y|}\), integrate \(f(x+z)/(z^2\cos(\sigma z))\) for \(\sigma>\rho\) on the rectangle with sides at \(\operatorname{Re}z=\pm N\pi/\sigma\), \(\operatorname{Im}z=\pm N\pi/\sigma\). The contour tends to zero, using \(\cosh(\sigma y)\) on the vertical sides and \(\sinh(\sigma|y|)\) as a lower bound on the horizontal ones. The residue at zero is \(f'(x)\), and those at \(z_k=(k+1/2)\pi/\sigma\) have absolute values at most \(\|f\|_{\mathbb R}/(\sigma z_k^2)\). Their sum of bounds is \(\sigma\|f\|_{\mathbb R}\). Let \(\sigma\downarrow\rho\), and apply again to \(f'\), which has the same directional growth bound by Cauchy's formula on unit circles.

The chain rule gives
\[
\frac{|p_n'(x_n)|}{n^2}
=\left|\frac{F_n'(s_n)}{s_n}\right|
 \frac{s_n/n}{\sin(s_n/n)}.
\]
Both factors are interpreted by continuous extension at \(s_n=0\): the first as \(|F_n''(0)|\), the second as \(1\). Derivatives converge locally uniformly, and \(F_n'(s_n)/s_n=\int_0^1F_n''(t s_n)\,dt\) even at zero. Therefore the limsup of the left side is at most \(\rho^2\). This reasoning works on any maximizing sequence and proves
\[
\limsup_{n\to\infty}\frac1{n^2}
 \sup_{\substack{0\ne p\in\mathbb C[z],\,\deg p\le n\\p\ne0\ \mathrm{on}\ \{|z|<r\}}}
 \frac{\|p'\|_{[-1,1]}}{\|p\|_{[-1,1]}}\le \rho(r)^2<1.
\]
In particular any \(c(r)\) strictly between \(\rho(r)^2\) and \(1\) gives the eventual bound in the printed question.
