# The first Slepian-zero window is singular to Brownian bridge

Research draft, 17 December 2026. Independent proof check passed; external review and priority confirmation pending.

Let \(B\) be standard Brownian motion on \([0,\infty)\), \(S_t=B_{t+1}-B_t\), and
\[
 F=\inf\{t\ge0:S_t=0\},\qquad X(u)=B_{F+u}-B_F,\quad 0\le u\le1.
\]
Here \(0<F<\infty\) a.s.: \(S_0\ne0\) a.s. and continuity give positivity, while the \(S_n\) for integer \(n\ge0\) are independent standard normals, so both signs occur a.s. In particular \(B_{F+1}=B_F\) and \(X\) is a continuous zero-to-zero path.

**Theorem.** The law of \(X\) and the law of the standard Brownian bridge \(b^0\) on \([0,1]\) are mutually singular. More precisely, for a zero-to-zero path \(w\) write
\[
 {\cal L}(w)=\lim_{T\to\infty}\frac1T\int_0^T
                  {\bf 1}_{\{w(1-e^{-r})>0\}}\,dr
 \tag{1}
\]
when this limit exists. Then \({\cal L}(b^0)=1/2\) a.s., whereas, putting \(q=3/4+1/(2\pi)\),
\[
 {\cal L}(X)=q\quad\text{on }\{S_0>0\},\qquad
 {\cal L}(X)=1-q\quad\text{on }\{S_0<0\}
 \tag{2}
\]
a.s. The test (1) uses only the terminal germ of the observed bridge-like path.

## 1. The last increments of the first zero-window

Fix deterministic rational \(0\le a<b\) with \(h=b-a<1\). Write for \(0\le r\le h\)
\[
 A_r=B_{a+r}-B_a,\qquad C_r=B_{a+1+r}-B_{a+1},\qquad D=S_a.
\]
The two Brownian paths \(A,C\) are independent by disjoint increments. Moreover \(D=A_h+(B_{a+1}-B_b)\), with the parenthesized increment independent of \(A,C\) and normally distributed with variance \(1-h>0\). Conditional on \(A,C\), the density of \(D\) is everywhere positive. Hence the law of \((D,A,C)\) is equivalent to a reference law under which \(D\) has standard normal distribution independent of the two standard Brownian motions \(A,C\). This equivalence is only on the three displayed variables and does not require conditioning on \(F\) or on earlier Slepian signs.

Under the reference law set
\[
 U=(C-A)/\sqrt2,\quad V=(C+A)/\sqrt2,\qquad
 \tau=\inf\{r\ge0:D/\sqrt2+U_r=0\}.
\]
The Brownian motions \(U,V\) are independent, also independent of \(D\); one can extend them as independent Brownian motions beyond \(h\) to define \(\tau\), since only \(\tau<h\) is used. As a path identity on \(0\le r\le h\), \(S_{a+r}=D+\sqrt2\,U_r\). Thus on \(\{a<F<b\}\) under the original law, \(\tau=F-a\). On this event the terminal germ has the orientation
\[
 X(1-u)=B_{F+1-u}-B_{F+1}
       =C_{\tau-u}-C_\tau
       =\frac{U_{\tau-u}-U_\tau+V_{\tau-u}-V_\tau}{\sqrt2},
       \qquad 0\le u\le\tau .
 \tag{3}
\]

For clarity, under the reference law, conditional on \(D=d\ne0\) and \(\tau=t\in(0,h)\), the reversed first term \(U_{t-u}-U_t\) is \(\operatorname{sgn}(d)\) times a \(\mathrm{BES}(3)\) bridge from \(0\) to \(|d|/\sqrt2\) of duration \(t\). This conditional law may be read directly from transition densities. For \(y=|d|/\sqrt2>0\), the positive-side killed Brownian kernel and hit density are
\(p_r^+(x,x')=\varphi_r(x'-x)-\varphi_r(x'+x)\) and
\(f_r(x)=x\varphi_r(x)/r\), where \(\varphi_r\) is the centered normal density of variance \(r\). The joint density of reversed values \(x_1,\ldots,x_k>0\) at times \(0<u_1<\cdots<u_k<t\), conditional on hitting at \(t\), is
\[
 \frac{f_{u_1}(x_1)
 \big(\prod_{i=1}^{k-1}p^+_{u_{i+1}-u_i}(x_{i+1},x_i)\big)
 p^+_{t-u_k}(y,x_k)}{f_t(y)} .
\]
By symmetry of \(p^+\), this is the Bessel bridge density: the Bessel kernel is \(p_r^{(3)}(x,x')=(x'/x)p_r^+(x,x')\) with entrance \(p_r^{(3)}(0,x')=2x'f_r(x')\), and the size factors telescope. This identifies a regular conditional law for almost every \(d,t\) in the event in question.

The second reversed term \(V_{t-u}-V_t\) is a standard Brownian motion over \(0\le u\le t\), independent of the first term conditional on \(d,t\), because \(V\) is independent of \((D,U)\). Over \(0\le u\le t/2\) the Bessel bridge is absolutely continuous relative to a Bessel process started at zero, with positive density \(p^{(3)}_{t-t/2}(R_{t/2},y)/p^{(3)}_t(0,y)\). Therefore, for every almost sure germ property of \((W+\operatorname{sgn}(d)R)/\sqrt2\), with \(W\) standard Brownian motion independent of a \(\mathrm{BES}(3)\) process \(R\) started at zero, the path on the right of (3) has that property a.s. on this reference event, after disintegrating in \(d,t\).

We apply this only to the single Borel property computed below. Equivalence of the three-variable laws transfers its almost sure assertion on \(\{0<\tau<h\}\) back to the original. Restricting afterwards to \(\{a<F<b\}\) does not require any independence under the further conditioning. Take the intersection of the full-probability assertions for the countably many rational \((a,b)\); every finite \(F>0\) lies in some such interval. Finally \(D=S_a\) has the same sign as \(S_0\) on \(\{a<F<b\}\), by continuity and the definition of first zero.

## 2. A separating logarithmic germ statistic

If \(Z\) is standard Brownian motion, \(e^{r/2}Z(e^{-r})\), \(r\ge0\), is a stationary Ornstein–Uhlenbeck Gaussian process with covariance \(e^{-|r-r'|/2}\). The vector of four such processes from independent Brownian coordinates is stationary mixing (the Gaussian covariance between two finite blocks tends to zero, and cylinder approximation yields mixing), hence ergodic. Since \(\mathrm{BES}(3)\) from zero is the norm of three independent Brownian coordinates, the ergodic theorem gives a.s.
\[
 \lim_{T\to\infty}\frac1T\int_0^T
  {\bf1}_{\{W(e^{-r})\pm R(e^{-r})>0\}}\,dr
  =\mathbb P\{G_0\pm\sqrt{G_1^2+G_2^2+G_3^2}>0\}
 \tag{4}
\]
for independent standard normals \(G_i\). Any truncation to a sufficiently short germ, or multiplication of the path by a positive constant, leaves the limit unchanged. The value for the plus sign is \(q\): the probability of its complement equals the spherical cap probability that the first coordinate of a uniform point on \(\mathbb S^3\) is at most \(-1/\sqrt2\). The first-coordinate density is \(2\sqrt{1-x^2}/\pi\), so this cap has probability \(1/4-1/(2\pi)\). By symmetry the minus value is \(1-q\). Equations (3)–(4), and the almost sure transfer in §1, prove (2).

The reversal of a standard Brownian bridge is again a standard Brownian bridge. On any proper initial segment it is absolutely continuous relative to ordinary Brownian motion, whose logarithmic sign occupation limit is \(1/2\) by the same one-coordinate ergodic theorem. Hence \({\cal L}(b^0)=1/2\) a.s. The set on which (1) equals \(1/2\) is Borel (one can take integer \(T\)), so it separates the laws.

## Original problem and scope

This answers both parts of [Pitman and Tang, *The Slepian zero set, and Brownian bridge embedded in Brownian motion by a spacetime shift*, Electron. J. Probab. 20 (2015), no. 61, Question 1.2, p. 2](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-20/issue-none/The-Slepian-zero-set-and-Brownian-bridge-embedded-in-Brownian/10.1214/EJP.v20-3911.pdf#page=2) in the negative, with mutual singularity. The same questions are restated as Question 4.0.5 of [Tang's 2017 thesis](https://escholarship.org/content/qt51j6244c/qt51j6244c_noSplash_0d298bb720a71e482d931510dcf532d2.pdf#page=40). The original paper's own Theorem 3.1 studies first-passage and Bessel pieces of the *scalar Slepian process*, not the law of the Brownian path in the first-zero window; its Theorem 1.3 gives a **different** random shift that really does embed a standard Brownian bridge. There is no contradiction with that embedding. This note makes no assertion about other selection times, or the Markov or semimartingale status of the first-zero window process.