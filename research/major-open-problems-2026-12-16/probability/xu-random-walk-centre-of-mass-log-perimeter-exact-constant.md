# The exact logarithmic coefficient for the centre-of-mass perimeter

This evaluates the universal mean \(m\) in the [centre-of-mass hull theorem](xu-random-walk-centre-of-mass-hull-logarithmic-perimeter.md), without changing its fluctuation proof. For standard Brownian motion \(B\), put \(A(t)=t^{-1}\int_0^t B(u)du\) and
\[
                        M=\sup_{t>0}\{A(t)-t\}.
\]
Then \(\mathbb E M=1/12\) and \(m=2\mathbb E M=1/6\). Thus the theorem's logarithmic coefficient for \(P_n-2\|G_n\|\) is exactly \(\sigma^2/(6\|\mu\|)\).

## First-return formula in the correct Brownian normalization

Fix \(x>0\). Consider the integrated process \(J_x(t)=\int_0^t(B(u)-x)du\), started at position zero and velocity \(-x\). By continuity of the velocity, \(J_x(t)<0\) on a nonempty interval immediately after time zero. Hence the first **positive** return time \(T=\inf\{t>0:J_x(t)=0\}\) is separated from zero a.s.; it is an optional hitting time, equivalently the decreasing limit of first zero hits after times \(1/k\) for all sufficiently large \(k\). The return has velocity \(v=B(T)-x>0\) a.s. on finiteness. [McKean (1963)](https://doi.org/10.1215/kjm/1250524936) gives the joint return law. In the variance-\(t\) Brownian convention, it is written explicitly in [Godrèche–Luck, equations (2.1)–(2.4)](https://arxiv.org/pdf/2109.05582#page=10):
\[
 f_x(t,v)=\frac{\sqrt3\,v}{\pi t^2}
       \exp\!\left[-\frac{2(v^2-xv+x^2)}t\right]
       \operatorname{erf}\!\sqrt{\frac{6xv}{t}},\qquad t,v>0.                  \tag{1}
\]
Related drifted integrated-Brownian first-passage formulas are treated by [Lachal (1996)](https://math.univ-lyon1.fr/~alachal/english_publications.html). The calculation here extracts the expectation needed for the hull coefficient. As a normalization check, for \(A,C>0\),
\[
 \int_0^\infty t^{-2}e^{-A/t}\operatorname{erf}\sqrt{C/t}\,dt
     =\int_0^\infty e^{-Ay}\operatorname{erf}\sqrt{Cy}\,dy
     =\frac{\sqrt C}{A\sqrt{A+C}},
\]
by Fubini in the error-function integral. With \(A=2(v^2-xv+x^2)\), \(C=6xv\), (1) integrates in \(t\) to \(3\sqrt x\,v^{3/2}/[2\pi(v^3+x^3)]\). Its integral over \(v>0\) is one: substituting \(v=xz\) gives \(3/(2\pi)\int_0^\infty z^{3/2}/(1+z^3)dz\), and the last integral is \((\pi/3)\csc(5\pi/6)=2\pi/3\). In particular there is no missing zero-velocity or finite-time atom.

Replacing \(B(u)\) by \(B(u)-2u\) changes \(J_x(t)\) to \(J_x(t)-t^2\), which enters the positive half-line exactly when \(M>x\). Under that drifted law the finite first positive return still has strictly positive velocity, by absolute continuity on every finite interval and the driftless law (1). Thus a finite return is equivalent to entering the positive half-line. For a finite deterministic horizon \(H\), the drift change on the path through \(H\) has density \(\exp(-2B(H)-2H)\); conditional expectation at the bounded time \(T\wedge H\) gives
\[
         \mathbb P_{\rm drift}(T\le H)
                       =\mathbb E\bigl[e^{-2B(T)-2T};T\le H\bigr].
\]
Both sides converge by monotone convergence as \(H\uparrow\infty\), giving
\[
            \mathbb P(M>x)=\int_{(0,\infty)^2} e^{-2(x+v)-2t} f_x(t,v)\,dt\,dv. \tag{2}
\]
Here \(B(T)=x+v\), not \(v\).

## Mean integration

Integrate (2) over \(x>0\) by Tonelli. Put \(x=u\sqrt t\), \(v=w\sqrt t\), and then \(t=z^2\); the measure \(t^{-1/2}dt\) from \(v\,dx\,dv/t^2\) is \(2\,dz\). This gives
\[
 \mathbb E M = \frac{2\sqrt3}{\pi}\int_{u,w>0}
     w\,e^{-2(u^2-uw+w^2)}\operatorname{erf}\sqrt{6uw}
     \left(\int_0^\infty e^{-2z^2-2(u+w)z}\,dz\right)du\,dw.
\]
Everything except the factor \(w\) is symmetric in \(u,w\), so use \((u+w)/2\) in its place. With \(s=u+w,\ h=u-w\), the Jacobian is \(1/2\), the region is \(s>0,|h|<s\), and the exponent from the first Gaussian is \(-s^2/2-3h^2/2\). The remaining transverse integral is
\[
 \begin{split}
 \int_{-s}^s e^{-3h^2/2}\operatorname{erf}\!\left(\sqrt{\tfrac32(s^2-h^2)}\right)dh
   &=\sqrt{\frac6\pi}\int_{h^2+y^2\le s^2,\ y\ge0}e^{-\frac32(h^2+y^2)}dh\,dy\\
   &=\sqrt{\frac{2\pi}{3}}\,(1-e^{-3s^2/2}).
 \end{split}
\]
The inner \(z\) integral by completing the square is \(\frac{\sqrt\pi}{2\sqrt2} e^{s^2/2}\operatorname{erfc}(s/\sqrt2)\). The scalar factors \((2\sqrt3/\pi)(1/4)\sqrt{2\pi/3}\,\sqrt\pi/(2\sqrt2)\) multiply to \(1/4\). Therefore
\[
 \mathbb E M=\frac14\int_0^\infty s(1-e^{-3s^2/2})\operatorname{erfc}(s/\sqrt2)\,ds.
\]
The unweighted integral is \(1/2\) by the complementary-error-function definition and the Gaussian second moment. For the other integral, Fubini gives, for \(a,b>0\),
\[
 \int_0^\infty s e^{-as^2}\operatorname{erfc}(bs)\,ds
        =\frac1{2a}\left(1-\frac{b}{\sqrt{a+b^2}}\right).
\]
Taking \(a=3/2\), \(b=1/\sqrt2\) gives \(1/6\), yielding \(\mathbb E M=(1/2-1/6)/4=1/12\).

At logarithmic time zero, the two extrema defining \(Y(0)\) are \(\sup_{t>0}\{A(t)-t\}\) and \(\sup_{t>0}\{-A(t)-t\}\), with the same mean by symmetry. Thus \(m=1/6\), and \(\sigma^2m/(2a)=\sigma^2/(6\|\mu\|)\). This calculation does not evaluate the long-run variance \(v\).
