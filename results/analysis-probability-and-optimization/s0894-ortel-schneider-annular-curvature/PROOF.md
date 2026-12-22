# Both annular curvature bounds in Ortel–Schneider Conjecture 3.2 fail

Proof draft, 18 December 2026; independently checked by a second internal reader. [Ortel and Schneider (1983), Conjecture 3.2, printed p. 403](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65601B719080DC6D87BB4ADA584BB676/S0008439500065061a.pdf/curvature_of_level_curves_of_harmonic_functions.pdf#page=5) predicts that the signed curvature of every level of the outer-boundary harmonic measure of an annulus between proper analytic Jordan curves is between the minimum and maximum of the two boundary curvatures. Their Theorem 3.1 proves the lower bound for convex rings; their Example 4.3 refutes the different Conjecture 4.1 about arbitrary local harmonic functions.

**Theorem.** There are analytic annuli for which the harmonic-measure level curvature strictly exceeds the maximum of both boundary curvatures. This can occur with both boundaries and every level curve strictly convex. There are also analytic annuli in which the level curvature falls strictly below the minimum of both boundary curvatures. The latter examples are nonconvex, as required by the known minimum principle. These are counterexamples to both inequalities of the literal Conjecture 3.2.

We use the counterclockwise signed convention, positive on convex curves, as in the proof of Theorem 3.1 on p. 403. The isolated displayed formula on p. 402 has the opposite sign; reversing the convention throughout just exchanges the two failures.

## 1. A family of mapped circular annuli

Take an integer \(n\ge2\) and real \(A,B\). Write
\[
 \exp(Az^n+Bz^{-n})=\sum_{j\in\mathbb Z}c_jz^{jn},\qquad
 f(z)=\sum_{j\in\mathbb Z}\frac{c_j z^{jn+1}}{jn+1}.
 \tag{1}
\]
The expansions converge normally on compact subsets of \(\mathbb C\setminus\{0\}\), by the double exponential series. The nonresidue condition \(jn\ne-1\) gives the single-valued primitive \(f'(z)=\exp(Az^n+Bz^{-n})\), never zero.

Here is a useful sufficient condition for \(f\) to embed a neighborhood of the unit circle. In the instances below let \(C_0=A+B\ge0\), \(M=|A-B|<\pi/2\). On \(|z|=1\),
\[
 c_0\ge e^{-C_0}\cos M>0,\qquad
 \big|f(z)/z-c_0\big|\le\frac{e^{|A|+|B|}}{n-1}.
 \tag{2}
\]
The Laurent constant \(c_0\) is the angular average of \(f'\), real by conjugation symmetry, whose real part is at least \(e^{-C_0}\cos M\); the radius estimate follows from \(\sum_j |c_j|\le e^{|A|+|B|}\) and \(|jn+1|\ge n-1\) for \(j\ne0\). If the radius in (2) is less than \(c_0\cos M\), the disk inclusion gives \(|\arg(f(z)/z)|<\pi/2-M\). Also \(|\arg f'(z)|\le M\), from the imaginary part of its exponent on the circle. Therefore the angular derivative
\[
 \frac{d}{dy}\arg f(e^{iy})=\operatorname{Re}\frac{zf'(z)}{f(z)}
\]
is positive. The winding is one, since \(f(z)/z\) stays in a disk in the right half-plane. The image of the unit circle is consequently a simple, positively oriented star-shaped curve. The map is injective on some annular neighborhood of that circle: if thinner and thinner neighborhoods still contained pairs of distinct points with equal images, take limit points on the circle. Injectivity there makes the two limits coincide, contradicting local injectivity near the common limit since \(f'\ne0\).

In that neighborhood let \(x=\log|z|\), \(y=\arg z\), \(c=\cos(ny)\), and
\[
 C(x)=Ae^{nx}+Be^{-nx},\qquad D(x)=C'(x),\qquad
 v(x,y)=x+C(x)c.
\]
The signed curvature of \(y\mapsto f(e^{x+iy})\), oriented counterclockwise, is
\[
 k(x,c)=e^{-v(x,y)}v_x(x,y)=e^{-x-C(x)c}(1+D(x)c).
 \tag{3}
\]
In fact the tangent vector is \(izf'(z)\), its modulus is \(e^v\), and the \(y\)-derivative of its argument is \(1+\operatorname{Re}(zf''(z)/f'(z))=v_x\). The images of nearby circles are positive analytic Jordan curves, nested in increasing \(x\): they all have winding one about zero and their outward direction is the image of increasing \(x\), namely \(zf'(z)\), the right normal to \(izf'(z)\). Their analytic arclength parameters qualify as proper curves in the original statement. For any sufficiently small \(\eta>0\), the outer-boundary harmonic measure on the image of \(e^{-\eta}<|z|<e^\eta\) pulls back to \((x+\eta)/(2\eta)\). Thus (3) is the actual level curvature asked about, with boundary values at \(x=\pm\eta\).

For \(c=1\), the condition \(n^2 C_0=(1+D_0)^2\), where \(D_0=D(0)\), gives
\[
 k_x(0,1)=0,\qquad
 k_{xx}(0,1)=e^{-C_0}\big[n^2D_0-2(1+D_0)^3\big].
 \tag{4}
\]
Indeed \(k_x=e^{-v}(v_{xx}-v_x^2)\), and \(C''=n^2 C\). The angular extrema can be placed uniformly in a whole thin annulus since
\[
 \partial_c k=e^{-x-C(x)c}\big[D(x)-C(x)(1+D(x)c)\big].
 \tag{5}
\]

## 2. Strictly convex failure of the upper bound

Use
\[
 n=3,\qquad A=5/24,\quad B=1/24,\qquad C_0=1/4,\quad D_0=1/2.
\]
For (2), \(M=1/6\) and the required inequality follows from
\[
 e^{1/4}/2<2/3< (3/4)(71/72)^2
   \le e^{-1/4}\cos^2(1/6) \le c_0\cos M .
\]
Here \(e^t\le1/(1-t)\) for \(0\le t<1\), \(e^{-t}\ge1-t\), and \(\cos t\ge1-t^2/2\). At \(x=0\), the bracket in (5) is \(1/4-c/8>0\) uniformly on \([-1,1]\), hence stays positive in a thin annulus, whose maximal curvature on each level is at \(c=1\). Equation (4) gives \(k_{xx}(0,1)=-(9/4)e^{-1/4}<0\), so for every sufficiently small \(\eta>0\), \(k(0,1)>\max\{k(-\eta,1),k(\eta,1)\}\). Finally \(|D(x)|<1\) in this annulus, implying positive curvature at all points of all its level curves and boundaries. They are simple and strictly convex.

## 3. Failure of the lower bound

Use
\[
 n=100,\qquad A=-253/2500,\quad B=811/1250,\qquad
 C_0=1369/2500,\quad D_0=-75 .
\]
Here \(|A|+|B|=M=3/4\), and (2) gives univalence as before, using
\[
 e^{3/4}/99 <4/99 < (7/16)(23/32)^2
  \le e^{-C_0}\cos^2(3/4) \le c_0\cos M .
\]
The bracket in (5) at \(x=0\) is strictly negative for all \(c\), since its maximum at \(c=1\) is \(D_0(1-C_0)-C_0<0\). Thus on every level in a thin annulus the minimum occurs at \(c=1\). Equation (4) now gives \(k_{xx}(0,1)=60448e^{-C_0}>0\), and \(k(0,1)<\min\{k(-\eta,1),k(\eta,1)\}\) for every sufficiently small positive \(\eta\). Curvature changes sign along the levels, so there is no conflict with the convex-ring minimum theorem.

The stronger local conjecture was already refuted in Ortel and Schneider's own Section 4; it need not be invoked for either annulus. Related later minimum principles, such as [Jost–Ma–Ou, 2012, Theorem 1.2](https://doi.org/10.1090/S0002-9947-2012-05436-5), impose positive/convex curvature; a linear equation for the **normalized** curvature \(k/|\nabla H|\), e.g. [Adamowicz–Veronelli, 2021, Theorem 4.2](https://doi.org/10.1007/s00526-021-02109-z), governs a different observable. Here both counterexamples are for unnormalized signed curvature in the closed harmonic-measure foliation of an actual analytic plane annulus.