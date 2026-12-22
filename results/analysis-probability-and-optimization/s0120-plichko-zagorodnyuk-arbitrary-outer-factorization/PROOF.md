# Mazur 55 and Plichko–Zagorodnyuk Question 1: even an arbitrary outer function does not suffice

*Research draft. Independently checked; no external peer review.*

[Scottish Book Problem 55, printed p. 131](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=144) asks whether a polynomial bounded on a fixed neighborhood of an unbounded set \(M\) factors through a first-degree polynomial taking \(M\) to a bounded set. [Plichko–Zagorodnyuk, J. Math. Anal. Appl. 220 (1998), pp. 479–480, Question 1](https://aplichko.orgfree.com/pdf/74.pdf#page=4) expressly leave the version open allowing a discontinuous outer polynomial, even on a separable Banach space with continuous linear inner self-map. The answer is negative on every infinite-dimensional real Banach space. The outer map can be arbitrary, the affine inner map need not be continuous, and its target can be any normed space. A nonhomogeneous ordinary quadratic suffices. We also give the exact criterion for a continuous affine inner factor and any outer polynomial, on separable spaces with an inner self-map, or on arbitrary spaces allowing a Banach target.

[V. Pestov, 1997](https://arxiv.org/pdf/funct-an/9705002), already proves a negative answer when the outer polynomial is continuous, by making \(P\) unbounded on a rescaling of \(M\). This only rules out a continuous outer polynomial: [Plichko–Zagorodnyuk, Example 2, printed p. 488](https://aplichko.orgfree.com/pdf/74.pdf#page=12) give the same rescaling obstruction together with an actual bounded linear inner / discontinuous polynomial outer factorization. Their nonseparable same-space obstruction in Remark 4, p. 491, is also prior; it does not address their separable Question 1 or arbitrary normed targets. The finite-dimensional positive case is [Auerbach, 1934](https://doi.org/10.4064/sm-5-1-171-173), as credited by both sources. Focused problem/author searches located no earlier negative in the precise Question 1 scope. The results here concern affine maps with values in a normed space, as in the original problem, not an unrestricted nonlinear bounded encoding.

## 1. An unavoidable midpoint contradiction

The example on \(\mathbb R\oplus\ell^2\) is
\[
 P(s,y)=s+\sum_{j=1}^\infty \frac{y_j^2}{j},
 \qquad z_{j,\pm}=(-j,\ \pm j e_j).
\]
For \(M=\{z_{j,\pm}:j\ge1\}\) there is the uniform identity
\[
 P(z_{j,\pm}+(t,u))=t\pm2u_j+\sum_{i=1}^{\infty}\frac{u_i^2}{i},
\]
so \(P\) is bounded on every fixed-radius neighborhood of \(M\). Any affine map \(\Phi\) bounded on \(M\) is bounded at the midpoints \((-j,0)\), and therefore its linear part kills \((1,0)\). Indeed their images are \(\Phi(0)-j(\Phi(1,0)-\Phi(0))\) in the normed target. But \(P(s,0)=s\), so no function on that target can recover \(P\) from \(\Phi\).

For general infinite-dimensional real \(X\), choose \(e\in X\) and \(\ell\in X^*\) with \(\ell(e)=1\), and unit vectors \(x_j\in\ker\ell\) and continuous \(g_j\) with \(g_j(x_i)=\mathbf1_{i=j}\), \(g_j(e)=0\). Inductively choose \(x_j\) in the common kernel of the earlier coordinate functionals and of \(\ell\), then extend its coefficient functional from the enlarged finite-dimensional span by Hahn–Banach. Choose positive \(a_j\) with \(\sum_j a_j\|g_j\|^2<\infty\), and set
\[
 Q(x)=\sum_j a_j g_j(x)^2,\quad P(x)=\ell(x)+Q(x),\quad
 r_j=(a_j\|g_j\|)^{-1},\quad b_j=a_j r_j^2=(a_j\|g_j\|^2)^{-1}\ \longrightarrow\infty .
\]
The series defines a continuous homogeneous quadratic \(Q\), by its absolutely operator-norm-summable bilinear forms. Set \(z_{j,\pm}=-b_j e\pm r_j x_j\). Then \(P(z_{j,\pm}+h)=\ell(h)\pm 2a_j r_jg_j(h)+Q(h)\), uniformly bounded when \(\|h\|\) is bounded, because \(a_j r_j\|g_j\|=1\). The midpoints \(-b_j e\) again force the affine map to kill the linear direction \(e\), whereas \(P(se)=s\).

One may make \(M\) closed and path connected, still with boundedness on every fixed-radius tube. Let \(B\) be the bilinear form of \(Q\); use \(\{y-Q(y)e:y\in\ker\ell,\ \|B(y,\cdot)\|\le1\}\) in place of \(M\). This is a continuous graph over a closed convex subset of the complemented hyperplane \(\ker\ell\), has every \(z_{j,\pm}\), and has the same uniform bounds by expansion at the graph points. Degree two is minimal, since an affine scalar polynomial always factors through its own scalar value (or through that encoded on a fixed line of \(X\)).

## 2. Criterion for a continuous bounded-image inner map

For any \(M\subset X\), put
\[
 K_M=\bigcap\{\ker f:f\in X^*,\ \sup_{x\in M}|f(x)|<\infty\}.
\]
An ordinary polynomial \(P\) has a factorization \(P=q\circ T\) with \(T\) continuous linear into some Banach space, \(T(M)\) bounded and \(q\) an algebraic polynomial, if and only if \(P(x+v)=P(x)\) for every \(x\in X,\ v\in K_M\). The same criterion holds for affine \(T\), and the factorization can use a compact linear self-map \(T:X\to X\) when \(X\) is separable. Necessity follows even for arbitrary \(q\): apply continuous target functionals to the linear part of \(T\), and use Hahn–Banach separation to obtain \(K_M\subseteq\ker T_{\rm lin}\).

For sufficiency in arbitrary \(X\), define the seminorm
\[
 p_M(x)=\sup\{|f(x)|:\|f\|\le1,\ \sup_{m\in M}|f(m)|\le1\}.
\]
It is dominated by the original norm, has kernel \(K_M\) by rescaling each testing functional, and is at most one on \(M\). Take the map \(T\) to the completion of \(X/K_M\) with this norm. When \(X\) is infinite-dimensional and separable, the cover of \(X\setminus K_M\) by the open sets \(\{x:f(x)\ne0\}\) has a countable subcover; normalize its functionals \(f_i\) so \(\|f_i\|,\sup_M|f_i|\le1\). Choose any unit biorthogonal sequence of vectors \(u_i\) in \(X\) with continuous coefficient functionals, constructed as above. Then \(T(x)=\sum_i2^{-i}f_i(x)u_i\) has \(T(M)\) bounded and kernel exactly \(K_M\), and is compact as a norm limit of finite-rank operators. Use a finite sum if the subcover is finite. For finite-dimensional \(X\) an algebraic complement projection gives the same assertion, since \(M\) projects to a bounded set by the finite spanning family of testing functionals.

In either construction \(P\) descends to an algebraic polynomial \(q_0\) on the range: choose an algebraic linear right inverse of \(T\) on its image and compose with \(P\); invariance along the kernel makes the result independent of the lift. Compose \(q_0\) with an algebraic projection onto that image to extend it to the full target. This last step is the same algebraic extension mechanism as [Plichko–Zagorodnyuk, Corollary 12](https://aplichko.orgfree.com/pdf/74.pdf#page=15) in their essential-kernel case; the criterion imposes the full bounded-image condition for arbitrary \(M\).

## 3. Sharp positive boundaries

Every homogeneous polynomial \(P\) of degree \(d\) bounded on a fixed-radius tube about \(M\) satisfies this criterion (a constant summand is harmless). A polynomial bounded on such a tube is bounded on a ball about some point of the set. Translating that ball to zero, finite interpolation along radii bounds each homogeneous component locally, and polarization makes the associated multilinear maps continuous. In particular the linear functionals used below belong to the continuous dual. If \(A\) is its polarized form, the coefficient of \(t^{d-1}\) in \(P(x+th)\) is \(dA(x,h,\ldots,h)\). A finite interpolation stencil inside the tube bounds this coefficient uniformly for \(x\in M,\ \|h\|\le1\). Polarizing the last \(d-1\) arguments shows that every functional \(A(\cdot,h_2,\ldots,h_d)\) is bounded on \(M\), so \(A\) kills \(K_M\) in every argument. This proves positive factorization in every homogeneous degree (allowing a possibly discontinuous outer polynomial), and explains why the inhomogeneous example above is necessary.

More generally if \(M\) is star-shaped about a point \(x_0\in M\), a continuous polynomial bounded on its tube can always be factored in the same sense. Translate \(x_0\) to zero. The tube is itself stable under \(x\mapsto t x,\ 0\le t\le1\). Evaluate \(P(tx)\) at a fixed degree-sized stencil in that interval; every homogeneous part is then uniformly bounded on the same tube. Use the criterion separately on these parts. Translating \(M\) does not change \(K_M\), and an affine translation of the argument preserves the claimed existence.
