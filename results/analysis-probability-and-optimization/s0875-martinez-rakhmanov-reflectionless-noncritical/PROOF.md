# A finite-energy reflectionless measure with a nonpolar first-variation defect

Research manuscript, December 18, 2026. **Theorem.** There exists an absolutely continuous probability measure \(\mu\) supported on a compact real interval, with finite logarithmic energy, that is reflectionless in the principal-value sense but is not \(A\)-critical for any compact polar set \(A\subset\mathbb C\). In fact its first variation is a nonzero signed measure with a diffuse positive-capacity part.

This answers the negative-existence question exactly as posed by the authors in [Van Assche's report of the 2008 open-problem session, §5.1, Problem 5.1](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf#page=12): a compact capacity-zero set \(A\), with arbitrary \(C^1(\mathbb C)\) variations vanishing on \(A\). It is the conjecture in Martínez-Finkelshtein–Rakhmanov's [arXiv:0902.0193v1, Conjecture 5.10](https://arxiv.org/pdf/0902.0193v1#page=26) (February 2009; v3 and published-source numbering Conjecture 5.13, [v3 p. 27](https://arxiv.org/pdf/0902.0193#page=27)). Their Definition 3.6 uses smooth variations, and §6.2 explicitly refers to the extension to compact sets of capacity zero. The compact/closed convention matters: if one allowed arbitrary nonclosed dense polar \(A\) and still required continuous tests to vanish there, the condition could be vacuous. No such interpretation is intended here.

Write \(C_\lambda(z)=\int (x-z)^{-1}\,d\lambda(x)\) for a real-line measure. Let \(\nu\) be the equal-weight two-branch Cantor probability on \(E\subset[-2,-1]\) with contraction \(1/16\) and extreme branches. At level \(j\) there are \(2^j\) disjoint intervals of length \(16^{-j}\), equal masses \(2^{-j}\), and gaps between siblings fourteen times that length. Consequently \(\nu([x-r,x+r])\ll r^{1/4}\) for \(0<r\le1\). This ensures finite logarithmic energy and that \(\nu\) gives zero mass to every compact polar set: a positive-mass restriction would, after normalization, be a finite-energy probability on a polar set.

Put \(b=1\). On the upper half-plane define
\[
 F(z)=\exp\!\left(\tfrac12\bigl[\log C_\nu(z)+\log (b-z)^{-1}\bigr]\right),
 \tag{1}
\]
where the logarithm of each factor has imaginary part in \((0,\pi)\). Both factors are Herglotz functions, so their half-sum of arguments lies in \((0,\pi)\) and \(F\) is Herglotz. At \(z=iy,\ y\to\infty\), each factor is asymptotic to \(i/y\), hence \(F(iy)\sim i/y\). The Herglotz representation implies \(F=C_\mu\) for a probability measure: \(\lim_{y\to\infty}y\,\operatorname{Im}F(iy)=1\) removes the linear term and gives total mass one by monotone convergence, and the vanishing limit of \(F(iy)\) removes the real additive constant in the ordinary finite-measure representation. Outside \([-2,b]\) the two factors have the same real sign, so \(F\) continues there with real values; Stieltjes inversion proves that \(\mu\) is supported in \([-2,b]\).

For \(z=x+iy,\ 0<y\le1\), one factor in (1) is \(O(1)\) and the other is \(O(y^{-1})\), uniformly in \(x\): split into \(|x-b|\ge1/2\) and its complement, which stays far from \(E\). Therefore
\[
 |C_\mu(x+iy)|\ll y^{-1/2},\qquad
 \mu([x-r,x+r])\le 2r\,\operatorname{Im}C_\mu(x+ir)\ll r^{1/2}.
 \tag{2}
\]
This supplies finite logarithmic energy by integrating the ball masses against \(dr/r\) at small \(r\), and no atoms. The level-\(j\) cover of \(E\) has \(\mu\)-mass \(O(2^j16^{-j/2})\to0\), so \(\mu(E\cup\{b\})=0\). Off \(E\cup\{b\}\) and the zeros of \(C_\nu\) on its real complement, both factors have nonzero real boundary values and continue analytically from the upper half-plane near the point. There are only countably many such zeros, since \(C_\nu'(x)>0\) on every real complementary interval. Stieltjes inversion gives a smooth local density \(\pi^{-1}\operatorname{Im} F(x+i0)\) at these regular points; it vanishes wherever the product of the factors is positive, and where the product is negative \(F(x+i0)\) is purely imaginary. The excluded set has \(\mu\)-mass zero by (2), so \(\mu\) is absolutely continuous and \(F(x+i0)\) is purely imaginary for \(\mu\)-a.e. \(x\). For a locally smooth real-line density the real principal value equals the real part of its upper boundary Cauchy value: subtract the constant density on a symmetric interval to get a locally integrable error, and handle the tail by dominated convergence. Hence the principal value is zero at \(\mu\)-a.e. \(x\), i.e. \(\mu\) is reflectionless in the stipulated sense.

## The first variation is not supported on a polar set

Squaring is now an exact additive representation, by partial fractions:
\[
 C_\mu(z)^2 =\frac{C_\nu(z)}{b-z}=C_\tau(z),\qquad
 \tau=\frac{d\nu(x)}{b-x}
       -\left(\int\frac{d\nu(x)}{b-x}\right)\delta_b.
 \tag{3}
\]
(Here the first term is the measure with indicated Radon–Nikodym factor.) Let \(h\in C_c^\infty(\mathbb R,\mathbb R)\), and put \(h_y=P_y*h\), with \(P_y(t)=y/[\pi(t^2+y^2)]\). For fixed \(y>0\), use the identity
\[
 ((x-z)(v-z))^{-1}
 =\frac{(x-z)^{-1}-(v-z)^{-1}}{v-x}
 \quad(x\ne v).
\]
Integrating the imaginary part against \(h(t)\,dt/\pi\) for \(z=t+iy\), then over \(x,v\) with respect to \(\mu\otimes\mu\), gives
\[
 \frac1\pi\int h(t)\operatorname{Im}C_\mu(t+iy)^2\,dt
 =-\iint\frac{h_y(x)-h_y(v)}{x-v}\,d\mu(x)d\mu(v).
\]
Fubini is valid on the original bounded kernel at fixed positive \(y\); the diagonal has product mass zero and the integrated difference quotient is bounded by \(\|h'\|_\infty\). Hence as \(y\downarrow0\), (3), uniform Poisson approximation and dominated convergence yield
\[
 -\iint\frac{h(x)-h(v)}{x-v}\,d\mu(x)d\mu(v)=\int h\,d\tau .
 \tag{4}
\]
The left side is the first derivative of logarithmic energy under real horizontal displacement \(x\mapsto x+t h(x)\). Indeed off the diagonal the logarithmic difference is \(-\log |1+t(h(x)-h(v))/(x-v)|\), with bounded derivative near zero, permitting differentiation by dominated convergence. Extend \(h\) to any smooth real-valued planar field agreeing on the real axis to get the same displacement and derivative.

Given compact polar \(A\), choose \(u\in E\setminus A\) in the support of \(\nu\), possible since \(\nu(A)=0\). A small closed planar neighborhood of \(u\) avoids \(A\cup\{b\}\). Take a nonnegative smooth real bump supported in its interior and positive near \(u\), with trace \(h\) on the real line. This is an admissible field vanishing on \(A\), and the right side of (4) is strictly positive. Thus \(\mu\) is not \(A\)-critical for any such \(A\).

## Priority boundary

The same sources discuss critical measures where the squared Cauchy transform is rational (e.g. [v3 Proposition 5.23](https://arxiv.org/pdf/0902.0193#page=32)); here its boundary defect has a nonpolar diffuse part, not finitely many poles. The measure has active and inactive subintervals in every bounded Cantor gap: \(C_\nu\) is increasing there, tends to \(-\infty\) just right of the left endpoint and \(+\infty\) just left of the right endpoint (Bernoulli endpoint masses at scale \(16^{-j}\) are \(2^{-j}\)). Thus the actual support is not a finite union of arcs; this proof does not invoke nor purport to contradict the narrower rational/finite-arc assertion. Nearby real-line results in [Poltoratski–Simon–Zinchenko, *The Hilbert Transform of a Measure*](https://people.math.wisc.edu/~poltoratski/PSZ.pdf) concern absolute continuity and reflectionless measures on specific sets, and [Melnikov–Poltoratski–Volberg, *Uniqueness Theorems for Cauchy Integrals*](https://mat.uab.cat/pubmat/fitxers/download/FileType%3Aabstract/FolderName%3Av52%282%29/FileName%3AA52208_03.pdf) distinguish the stronger integrability of the Cauchy maximal function. Focused searches by exact conjecture, title, and the reflectionless/nonpolar defect terms did not identify an exact earlier counterexample. This is not an exhaustive priority claim.
