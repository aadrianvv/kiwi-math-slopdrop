# The Sundberg reciprocal counterexample in Drury–Arveson dimension seven

**Updated priority note (22 December 2026).** Cao–He–Zhang, [The Critical Dimension for the Reciprocal Problem in the Drury–Arveson Space](https://arxiv.org/abs/2612.28532), v1 submitted 17 December 2026 at 12:25:36 UTC and revised 18 December, proves the full reciprocal threshold (closed under bounded-below reciprocals iff dimension at most six). The present package was committed later on 17 December and does not claim priority for that counterexample or threshold. The reciprocal manuscripts are alternative proofs of the negative range using a positive-real cone and Baire category. The distinct result counted here is the classification of every holomorphic operating function on that cone in dimensions at least seven, including the logarithm question and the comeagre failures for each fixed nonaffine function. No claim is made for dimensions four, five, or six.


17 December 2026. Companion to the dimension-\(\ge8\) proof. Here the fractional exponent tends to the polynomial endpoint; taking a fixed fractional exponent does not give the required separation. No claim in dimensions 4, 5, or 6.

**Theorem.** In \(H^2_7\) there exists \(f\) with \(\Re f\ge1\) throughout the ball and \(1/f\notin H^2_7\). Such functions form a comeagre subset of that positive-real closed cone. This is a negative answer in dimension seven to [Sundberg's 2010 Oberwolfach Problem 7](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60), which only prescribes \(|f|\ge1\). The argument below extends the separately proved negative range \(d\ge8\) by one dimension.

## 1. One weighted norm estimate

Use the monomial norms \(\|z^\alpha\|_{H_d^2}^2=\alpha!/|\alpha|!\), \(p(z)=\sum_{j=1}^7z_j^2\), the involution
\[
 \varphi_r(z)=\left(\frac{r-z_1}{1-rz_1},\frac{-\sqrt{1-r^2}\,z'}{1-rz_1}\right),
 \qquad k_r(z)=\frac{\sqrt{D}}{1-rz_1},\qquad D=1-r^2 .
\]
For real \(r\in[1/2,1)\), the map \(U_rv=k_r(v\circ\varphi_r)\) is unitary and involutive by the kernel identity and \(k_r(z)k_r(\varphi_r(z))=1\), as in the higher-dimensional manuscript. Let \(s=1-\varepsilon\in[1/2,1)\), \(3/4\le\theta<1\), \(\delta=1-\theta\). Fractional powers are the principal branch in the open right half-plane. We prove the **uniform** bound
\[
 \left\| k_r(1-sp)^\theta\right\|_{H_7^2}^2
 \ \le\ C\left[D\bigl(1+\delta\varepsilon^{-2\delta}\bigr)
                      +\varepsilon^{2\theta}\right].
 \tag{1}
\]

Write \(z=(z_1,z')\), \(p'(z')=\sum_{j=2}^7z_j^2\). Inside the ball the binomial series in \(s p'(z')/(1-s z_1^2)\) has modulus of its argument strictly less than one, since \(s|p'(z')|\le s|z'|^2<1-s|z_1|^2\). It yields
\[
 k_r(z)(1-sp(z))^\theta
 =\sqrt D\sum_{\ell\ge0}\binom\theta\ell(-s)^\ell
       \frac{(1-s z_1^2)^{\theta-\ell}}{1-rz_1}\,p'(z')^\ell .
\]
The equality uses the branch at \(z'=0\) and analytic continuation within the disk of the binomial argument. The terms of distinct \(\ell\) are orthogonal by degree \(2\ell\) in \(z'\); the norm sum is valid also before proving finiteness, by coefficient norms.

For \(\ell\ge1\) the contribution, divided by \(D|\binom\theta\ell|^2s^{2\ell}\|p'^\ell\|_{H_6^2}^2\), is
\[
 2\ell I_\ell,\quad
 I_\ell=\int_{\mathbb D}
      \frac{(1-|z|^2)^{2\ell-1}|1-s z^2|^{2\theta-2\ell}}{|1-rz|^2}
      \frac{dA(z)}{\pi}.
\]
Indeed the \(z_1\)-coefficients of order \(v\) have relative factor \(v!(2\ell)!/(v+2\ell)!\); this is \(2\ell\) times the weighted disk integral of \(|z|^{2v}\).

At \(\ell=0\), use the \(H^2(\mathbb D)\) boundary norm and
\[
 |1-s e^{2i\phi}|\le\varepsilon+4|\sin(\phi/2)|,\qquad
 |1-r e^{i\phi}|^2=(1-r)^2+4r\sin^2(\phi/2).
\]
The \(\varepsilon^{2\theta}\) part integrates against the norm-one kernel density \(D/|1-r e^{i\phi}|^2\), and the remainder is \(\le C D\int|\sin(\phi/2)|^{2\theta-2}d\phi\le C D\) uniformly. At \(\ell=1\), \(|1-sz^2|\ge 1-|z|^2\), and \(2\theta-2\le0\). After angular integration of the reciprocal squared denominator, the integral is at most \(\int_0^1(1-t)^{2\theta-1}(1-r^2t)^{-1}dt\le \int_0^1(1-t)^{2\theta-2}dt\le2\). Thus the \(\ell=1\) term is \(O(D)\).

For \(\ell\ge2\), put \(t=|z|^2\), \(a=1-t\), \(q=1-st\). Then \(q\ge a\), \(|1-rz|\ge a/2\), and
\[
 |1-s z^2|^2=q^2+4st\sin^2\phi .
\]
The angular factor satisfies, with a uniform constant,
\[
  \int_0^{2\pi}\left(1+\frac{4st}{q^2}\sin^2\phi\right)^{-(\ell-\theta)}d\phi
       \le C\frac{q}{\sqrt{\ell t}} .
\]
Use symmetry on a quadrant and \(\sin\phi\ge 2\phi/\pi\) there, substitute \(u=c\sqrt t\,\phi/q\), and bound the extended integral \(\int_0^\infty (1+u^2)^{-v}\,du\le C/\sqrt v\) for \(v=\ell-\theta\ge\ell/2\). The last estimate follows from \(\log(1+u^2)\ge u^2/2\) for \(u\le1\), and \(1+u^2\ge2u\) for \(u\ge1\) when \(v\ge2\); for \(1\le v\le2\) use the integrable exponent \(1\). Consequently
\[
 I_\ell\le \frac{C}{\sqrt\ell}\int_0^1 t^{-1/2}
          a^{2\theta-2}(a/q)^{2\ell-2\theta-1}\,dt
       \le \frac{C'}{\sqrt\ell}.
\]
The power of \(a/q\) is nonnegative and both endpoint exponents are dominated by the fixed beta integrand \(t^{-1/2}(1-t)^{-1/2}\).

The multinomial calculation gives
\[
 \|p'^\ell\|_{H_6^2}^2=\frac{4^\ell\ell!(3)_\ell}{(2\ell)!}
       \le C\ell^{5/2}\quad(\ell\ge1),
\]
since the sum of the central-binomial products over \(\alpha'\) of degree \(\ell\) is the coefficient of \(x^\ell\) in \((1-4x)^{-3}\). Also, for \(\ell\ge2\),
\[
 |\binom\theta\ell|=\frac{\theta\delta}{\ell}
       \prod_{j=2}^{\ell-1}(1-\theta/j)
       \le C\delta\,\ell^{-1-\theta},
\]
using \(\log(1-u)\le-u\), with \(C\) uniform in \(\theta\). The \(\ell\ge2\) sum is therefore bounded by
\[
 CD\delta^2\sum_{\ell\ge2}s^{2\ell}\ell^{-1+2\delta}
 \le CD\delta^2(2\varepsilon)^{-2\delta}\Gamma(2\delta)
 \le C'D\delta\varepsilon^{-2\delta}.
\]
For the middle bound use \(s^{2\ell}\le e^{-2\varepsilon\ell}\), compare a decreasing positive function with its integral on \((0,\infty)\), and use \(\Gamma(2\delta)\le C/\delta\) for \(0<\delta\le1/4\). This proves (1), including the important small coefficient at the polynomial endpoint.

## 2. Small input, divergent reciprocal

Let \(P\) be any polynomial with \(\Re P\ge1\) on the ball. For \(L\to\infty\) set
\[
 \delta=\frac{\log\log L}{\log L},\quad \theta=1-\delta,\quad
 M=L^\theta=\frac{L}{\log L},\quad \varepsilon=\frac1{L\log L},\quad
 D=L^{-2}\sqrt{\log L},\quad r=\sqrt{1-D},\quad s=1-\varepsilon .
\]
Put \(F=P+M(1-s p\circ\varphi_r)^\theta\) and \(g=1/F\). The principal fractional power has positive real part; for each fixed choice of parameters the base has real part at least \(1-s>0\) on the closed ball, so both \(F,g\) are holomorphic in a neighborhood of that ball. In particular \(F\) lies in the cone and \(g\in H_7^2\).

Apply \(U_r\) to the perturbation and use involution. By (1), its squared norm is bounded by
\[
 C M^2\left[D\bigl(1+\delta\varepsilon^{-2\delta}\bigr)
                    +\varepsilon^{2\theta}\right]=o(1).
\]
Indeed \(M^2D=(\log L)^{-3/2}\), \(\varepsilon^{-2\delta}=(\log L)^2\exp(2(\log\log L)^2/\log L)\), and \(M^2\varepsilon^{2\theta}=(\log L)^{-2\theta}\). In particular the middle term is \(O((\log\log L)/\sqrt{\log L})\).

Let \(Q=P\circ\varphi_r+M B^\theta\) with \(B=1-sp\). Under \(U_r\), the reciprocal \(g\) is \(k_r/Q\). Put \(R=\sum_j w_j\partial_{w_j}\) in its argument \(w=x+iy\). On a positive-area real spherical patch \(|\omega_1|\le1/2\) use the tube
\[
 x=(1-a/L)\omega,\qquad
 y=(b/L)\omega+u/\sqrt L,\qquad
 1\le a\le2,\quad |b|\le1/10,\quad u\perp\omega,\quad |u|\le1/3 .
\]
It has volume at least \(c L^{-5}\) in dimension seven, lies where \(1-|w|^2\asymp L^{-1}\), and satisfies \(|w_1|\le3/4\) for large \(L\). These come from the one radial and one longitudinal width \(L^{-1}\) and six transverse widths \(L^{-1/2}\). Also \(\Re(1-p)=1-|x|^2+|y|^2\) is bounded below by \(c/L\) and \(|1-p|\le C/L\). Our choice \(\varepsilon=o(L^{-1})\) thus gives \(c/L\le|B|\le C/L\), with \(p=1+O(L^{-1})\). The fixed degree derivatives of \(P\circ\varphi_r\) are uniformly bounded on this patch, by \(|1-rw_1|\ge1/4\).

On the tube \(1\le |Q|\le C_P\), \(|RQ|\ge c_P L\), and for each fixed \(2\le j\le m\),
\[
 |R^j Q|\le C_{P,m}(\delta+1/L)L^j .
\]
In fact \(R^j B=-2^j s p\); in the \(j\)-th power chain rule the term with one \(B\)-derivative is \(O(M L^{1-\theta})=O(L)\). Each term with \(\ell\ge2\) differentiated factors carries the falling coefficient \(\theta(\theta-1)\cdots(\theta-\ell+1)=O_m(\delta)\), and its bound after multiplication by \(M\) is \(O_m(\delta L^\ell)\). For \(|RQ|\), the single factor \(M\theta B^{\theta-1} RB\) has magnitude \(\gtrsim L\) and the polynomial term is bounded. Constants in these bounds stay uniform as \(\theta\uparrow1\).

The main term in \(R^m(Q^{-1})\) is \((-1)^m m!(RQ)^m/Q^{m+1}\) of magnitude \(\gtrsim L^m\). Every other term has at least one \(R^j Q\) with \(j\ge2\) and is \(O((\delta+1/L)L^m)\); hence this main term cannot cancel. Also \(R^j(Q^{-1})=O(L^j)\) for \(0\le j<m\). Since \(|k_r|\gtrsim\sqrt D\) and \(R^j k_r=O_m(\sqrt D)\) on the same tube, the product has \(|R^m(k_r/Q)|\gtrsim\sqrt D\,L^m\). Terms where \(R\) hits \(k_r\) lose one or more powers of \(L\).

Choose any fixed \(m\) with \(2m\ge7\). The monomial beta integral in §1 of the higher-dimensional proof gives \(\|v\|_{H_7^2}^2\gtrsim_m\int |R^m v|^2(1-|w|^2)^{2m-7}\,dV(w)\). Thus
\[
 \|g\|_{H_7^2}^2=\|U_rg\|_{H_7^2}^2
 \gtrsim_{P,m} D L^{2m} L^{-(2m-7)} L^{-5}
 = D L^2 = \sqrt{\log L}\ \longrightarrow\ \infty .
\]

## 3. Category and scope

For completeness \(\mathcal C=\{f:\Re f\ge1\}\subset H_7^2\) is closed by continuity of evaluations; its polynomials are dense by dilation, uniformly approximating the dilation by Taylor polynomials and adding their uniform error as a constant. For every finite \(N\), \(\{f\in\mathcal C:\|1/f\|\le N\}\) is relatively closed by compact-open convergence of reciprocals, Taylor coefficient convergence, and Fatou. The polynomial-centered sequence in §2 makes it nowhere dense. Baire gives the claimed comeagre set outside the union over \(N\). The method does not assert an extension to dimension six, or counterexamples among bounded or multiplier-norm controlled input functions.
