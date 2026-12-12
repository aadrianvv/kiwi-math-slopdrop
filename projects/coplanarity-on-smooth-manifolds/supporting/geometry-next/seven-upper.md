# A local upper bound of seven in ambient dimension five

**Proposed proof.** For [Green's Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35), this gives $f(5,2)\le7$. With [the definite lower bound](seven-definite.md), it gives equality for the class with a definite scalar second fundamental form at some point.

**Theorem.** There exists a polynomial $G$ of degree at most seven such that, on some open ball about zero in $\mathbb R^3$, the graph of $(|x|^2,G(x))$ meets every affine two-plane in at most seven distinct points.

## Two conditions on the polynomial

Choose $G$ in the vector space of polynomials of degree at most seven. We impose two conditions.

**A.** There is no two-dimensional linear subspace $E$ on whose unit circle the second harmonic of $D^2G(0)[x,x]$ and the third harmonic of $D^3G(0)[x,x,x]$ both vanish.

This holds on a nonempty open set. For instance take the quadratic and cubic parts $x_1^2-x_3^2$ and $x_2^3$. The third harmonic vanishes only when $x_2$ vanishes on the whole plane, since the cube of a nonzero first harmonic has a nonzero third harmonic. On that plane the second harmonic of $x_1^2-x_3^2$ is nonzero. Openness follows by compactness of the orthonormal frame space.

**B.** For $|u|=1$ and $w\perp u$, set

$$
\psi_w(t)=\frac{2t^2}{1+\sqrt{1-4|w|^2t^2}},\qquad
\gamma_{u,w}(t)=tu+w\psi_w(t).
$$

There is no pair $(u,w)$ for which the Taylor polynomial through order seven of $G(\gamma_{u,w}(t))$ at zero agrees with that of $a+bt+c\psi_w(t)$ for real $a,b,c$.

Condition B holds outside a measure-zero set of coefficients. The order zero, one and two terms uniquely determine $a,b,c$ since $\psi_w(t)=t^2+O(t^4)$. Vanishing of the five remaining differences is a smooth system on the product of coefficient space and the four-dimensional tangent bundle of $S^2$. The derivative in coefficient space is surjective, since the five variations $(u\cdot x)^j$, $3\le j\le7$, evaluate to exactly $t^j$. The zero set thus has dimension one less than coefficient space, and its projection has measure zero by Sard's theorem. This uses only smooth maps of finite-dimensional second-countable manifolds. Choose $G$ satisfying both conditions.

## Excluding eight intersections

Suppose to the contrary that some sequence of planes contains eight distinct graph points apiece whose input norms tend uniformly to zero. Projection of a plane to the input has rank zero, one or two. Rank zero is impossible. In rank one, the inputs are on a line and a nontrivial linear combination of $|x|^2$ and $G$ agrees with an affine function there at all eight nodes, by annihilating the vertical direction in the plane. A multiple of $|x|^2$ alone could not do so. Hence $G$ agrees at the eight nodes with a polynomial of degree at most two on the line. In rank two both outputs agree with affine functions of the projected coordinates. The equation for $|x|^2$ puts the inputs on a circle in the projected plane, and $G$ agrees there at the nodes with an affine function.

Pass to a subsequence of one type. There are two possibilities for circles.

### Lines and circles with radius bounded away from zero

At one of the nodes $p$ use the unit tangent $u$ and the local parametrization $p+\gamma_{u,w}(t)$. On a line take $w=0$. On a circle of radius $R$ take $w$ pointing toward its centre with norm $1/(2R)$. The formula is obtained from the circle equation and satisfies $|\gamma_{u,w}(t)|^2=\psi_w(t)$. All eight nodes lie on this local branch for sufficiently large indices and give distinct parameters tending to zero. Indeed on a circle their distances to $p$ tend to zero uniformly while $R$ has a positive lower bound. On a common interval about zero the parameters $w$ remain bounded and the parametrizations and their derivatives converge along a subsequence, with $p\to0$ and $(u,w)$ convergent.

At the eight nodes $G(p+\gamma_{u,w}(t))$ equals $a+bt+c\psi_w(t)$ with coefficients depending on the index. This follows from affine restriction on the circle, and from quadratic restriction on a line. Normalize the four coefficients $(1,-a,-b,-c)$ of the difference to unit length and pass to a convergent subsequence. The limiting function has all derivatives of orders zero through seven vanishing at zero by repeated Rolle's theorem and convergence in $C^7$. Its coefficient on $G$ cannot vanish since $1,t,\psi_w$ have independent two-jets. Dividing by that coefficient contradicts B.

### Circles with radii $R\to0$

Their centres $p$ also converge to zero. In convergent orthonormal frames of the circle planes, write $x=p+R e(\theta)$ with $e(\theta)=u\cos\theta+v\sin\theta$. The difference of $G$ and the fitted affine function on each circle is a trigonometric polynomial of degree at most seven. Its coefficients in orders four through seven are $O(R^4)$ uniformly by polynomial expansion. The coefficients at positive frequencies two and three are respectively

$$
\frac{R^2}{2}\widehat{D^2G(p)[e,e]}(2)+O(R^4),\qquad
\frac{R^3}{6}\widehat{D^3G(p)[e,e,e]}(3)+O(R^4).
$$

Here an odd homogeneous cubic has no second harmonic. By A at the limiting plane, at least one of the two coefficients has magnitude bounded below by a positive constant times $R^3$ for all large indices. Divide by the largest modulus among **all** Fourier coefficients and pass to a subsequence on which the normalized coefficients converge. The limit is a nonzero trigonometric polynomial of degree at most three.

Each normalized polynomial has eight distinct zeros on the circle. Passing to convergent subsequences for their angles, each cluster of $j$ zeros gives a limit zero of multiplicity at least $j$ by repeated Rolle's theorem in a local angular chart, since the convergence holds with all derivatives. This forces at least eight zeros counting multiplicity. A nonzero trigonometric polynomial of degree at most three has at most six, by multiplying by $e^{3i\theta}$ and using the polynomial root bound. This final contradiction proves the theorem.
