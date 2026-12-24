# Chordal ovals: the sharp regularity boundary depends on the vertex convention

This is a companion to the [classification for \(C^3\) chord laws](cieslak-wolowik-four-vertex-chordal-ovals-all-cubically-smooth-laws.md) in the problem of [Cieślak–Wołowik (2009), end of §4, p.421](https://www.researchgate.net/publication/266032702_g-Chordal_curves). They ask for all strictly monotone \(C^1\) laws admitting a one-parameter family of four-vertex ovals; the results below resolve regularity cutoffs, not that entire classification. As in the companion, the chordal point is in the interior, and radial parametrization has the regularity of the oval: the tangent line is supporting and cannot contain the interior origin, so radial projection is transverse.

1. There is a strictly convex, strictly increasing **nonlogarithmic \(C^{2,1}\)** law for which no noncircular \(C^3\) chordal oval exists at any chord sum. Thus the \(C^3\) assumption of the companion's universal nonlogarithmic positive theorem cannot be replaced by \(C^{2,1}\) when requiring a \(C^3\) oval and classical stationary-curvature vertices.
2. If vertices instead mean **ordinary local curvature extrema** (both strict and non-strict extrema count), every strictly monotone nonlogarithmic \(C^{2,1}\) law has a one-parameter family of \(C^{2,1}\) ovals with exactly four such extrema, all strict and nondegenerate. Logarithmic laws are still excluded. For every \(0<\alpha<1\) there is a strictly increasing and strictly convex \(C^{2,\alpha}\) law with no nonconstant \(C^2\) chordal oval of bounded-variation curvature, and in particular no such oval whose curvature has only finitely many local extrema.

## 1. A \(C^{2,1}\) law obstructing every nonconstant \(C^3\) radius

Enumerate the positive rationals without repetitions as \(q_j\). With \(x_+=\max(x,0)\), set
\[
 f(r)=1+\sum_{j\ge1}2^{-j}(1-e^{-(r-q_j)_+})^2,\qquad
 g(r)=\int_1^r f(s)\,ds .
\]
Each summand before weighting is \(C^{1,1}\) with a uniform norm bound. Its one-sided second derivatives at its \(q_j\) are 0 from the left and 2 from the right, and agree everywhere else. The one-sided difference quotients of the first derivatives are uniformly bounded, hence can be summed by dominated convergence. Thus \(g\in C^{2,1}\), \(g'=f\ge1\) is strictly increasing, and \(J=f''_+-f''_-\) is strictly positive at every \(q_j\) and zero elsewhere.

If a nonconstant radial \(C^3\) oval has constant chord sum \(c\), the decreasing involution \(h(x)=g^{-1}(c-g(x))\) is \(C^3\) on some open radial interval: choose an angle where \(r'\ne0\) and use \(h=r(\,\cdot+\pi)\circ r^{-1}\) there. Also \(h'=-f/(f\circ h)<0\). From \(f=-h'(f\circ h)\), differentiating twice one-sided gives
\[
 f''_\pm(x)=-(h'(x))^3 f''_{\mp}(h(x))
            -3h'(x)h''(x)f'(h(x))-h'''(x)f(h(x)).
\]
In particular \(J(x)=(h'(x))^3J(h(x))\), impossible at any rational of that open interval. Convexity and monotonicity of \(g\) also rule out any affine logarithm with the same monotonicity.

## 2. The positive endpoint for ordinary extrema

For a nonlogarithmic \(C^{2,1}\) law the regular radius \(R\) with \(g'(R)\ne0\) and \(g'(R)+Rg''(R)\ne0\) is found exactly as in the companion (the regular radii are dense). The local decreasing involution \(h\) and inverse coordinate \(a\) there are \(C^{2,1}\) by the inverse derivative formulas. Use the same small antipodally odd cosine perturbation, cubic angular correction, and four disjoint antipodal root surgeries of the companion. Its smooth quadratic radial model has the same four nonantipodal first-order curvature critical angles, each simple.

Here the global comparison of the true and quadratic-model radii holds in \(C^{2,1}\) with error \(O(\varepsilon^3)\). In fact \(a-\bar a\), the quadratic Taylor residual, has derivatives through order two bounded by \(C|w|^{3-j}\), \(0\le j\le2\), and its second derivative is Lipschitz. For \(w=O(\varepsilon)\) with derivatives \(O(\varepsilon)\), the two terms in its composed second derivative are \((a-\bar a)''(w)(w')^2\) and \((a-\bar a)'(w)w''\); both have Lipschitz norm \(O(\varepsilon^3)\). The cutoff changes keep this bound. For matching the antipodal radius, compare \(h(y)-h(x)\), with \(x=r^0_\varepsilon\), \(y-x=O_{C^{2,1}}(\varepsilon^3)\). In the second derivatives, the term \([h''(y)-h''(x)] (y')^2\) has Lipschitz bound \(O(\varepsilon^3)\) just from \(\operatorname{Lip}(h''(y)-h''(x))=O(\varepsilon)\) and \(y'=O_{C^{0,1}}(\varepsilon)\). The other terms use the \(O_{C^{0,1}}(\varepsilon^3)\) difference \(h'(y)-h'(x)\) (differentiate once, using Lipschitz \(h''\)) or derivatives of \(y-x\). The polar curvature formula therefore gives the original derivative comparison \(O(\varepsilon^3)\) almost everywhere. The actual curvature is Lipschitz and integrates this derivative: it is strictly monotone off the four root intervals, and each smooth model root interval has a unique nondegenerate extremum. This gives exactly four local extrema, with the same chord sum, positive curvature and distinct one-parameter family.

For the logarithmic law the equiproduct identity \(r\kappa'+r_\pi\kappa_\pi'=0\) from the companion holds almost everywhere by the chain rule for Lipschitz curvature. If the curvature has finitely many ordinary extrema, it is strictly monotone between them. The identity switches strict increase and strict decrease on every antipodal pair of such intervals (integrate the weighted derivatives, with both weights positive). Thus each half-turn beginning away from the extrema has an odd number of direction reversals, giving total count \(2\bmod 4\), not four.

## 3. Below the endpoint: dense local variation fingerprints

For a continuous function \(u\) and an interior input \(x\), define its local variation threshold
\[
 \nu_u(x)=\inf\{p\ge1:[u]_{p\text{-var};I}<\infty\text{ on some compact neighborhood }I\text{ of }x\}.
\]
It is unchanged by adding a locally BV function or multiplying by a nonvanishing \(C^1\) factor, by the triangle and product bounds for the \(p\)-variation seminorm; a monotone homeomorphism transports the threshold, also when decreasing. We construct \(u=g''\) with distinct values \(p_j\downarrow1\) at the \(q_j\), and value 1 at every other point.

Choose \(1<p_j<1/\alpha\) strictly decreasing to 1. For each \(j\), divide \((q_j,q_j+1)\) into adjacent intervals of lengths \(w_{jm}=c_jm^{-1/(\alpha p_j)}\), normalized to sum to 1, accumulating at \(q_j\) as \(m\to\infty\). On each interval put a copy of one smooth nonnegative unimodal bump compactly supported in \((0,1)\), rescaled horizontally to that interval and with peak \(w_{jm}^{\alpha}\). Call the sum \(B_j\), extended by zero off \((q_j,q_j+1)\). These functions have a uniform \(\alpha\)-Hölder bound: within a lobe use the scaling of the Hölder constant, and across lobes use vanishing at the separating endpoints. They are smooth away from \(q_j\). Their \(p\)-variation is finite exactly when \(\sum_m w_{jm}^{\alpha p}<\infty\), i.e. \(p>p_j\). The lower bound reads off complete lobes by their peak and neighboring zeros. For the upper bound each lobe has total variation twice its peak; intervals of a partition crossing between lobes cost at most the sum of endpoint peaks to power \(p\), and at most two such endpoints are charged to any one lobe. The divergence occurs in every neighborhood of \(q_j\) when \(p\le p_j\). For any fixed \(p>1\) the \(p\)-variation norms are uniformly bounded for all sufficiently large \(j\), since \(p/p_j\) is then bounded strictly above 1.

Set \(u(r)=e^{-r}+\sum_j2^{-j}B_j(r)\), \(g'(r)=1+\int_0^r u(s)\,ds\), \(g(r)=\int_1^r g'(s)\,ds\). This gives a strictly convex and increasing \(C^{2,\alpha}\) law. On a small neighborhood avoiding the earlier \(q_i\), the terms \(B_i\) for \(i<j\) are smooth. At \(q_j\) a \(p\) with \(p_{j+1}<p<p_j\) makes the entire later tail finite \(p\)-variation by Minkowski and the uniform bound, while the \(j\)-th term has infinite \(p\)-variation. For \(p>p_j\) all terms starting at \(j\) are finite \(p\)-variation there. This yields \(\nu_u(q_j)=p_j\). At any nonmarked point and for any \(p>1\), avoid a finite initial list of markers and use the finite \(p\)-variation tail, yielding threshold 1.

If a \(C^2\) chordal oval has BV curvature, the polar formula, solved for \(r''\), makes \(r''\) BV: all its other factors are \(C^1\) functions of \(r,r'\), with \(r>0\). If its radius is nonconstant, choose an angular interval with \(r'\) bounded away from zero. On the radial image interval,
\[
 h''(r)=\frac{r_\pi''-h'(r)r''}{(r')^2}
\]
is BV by monotone change of variable. Differentiating \(g(x)+g(h(x))=c\) twice gives
\[
 u(x)+(h'(x))^2u(h(x))=-g'(h(x))h''(x).
\]
The right side is BV and \(h'\) is a nonvanishing \(C^1\) factor. It follows that \(\nu_u(x)=\nu_u(h(x))\) on the radial interval, so \(h(q_j)=q_j\) for every \(q_j\) it contains. This contradicts strict decrease. Finally, a continuous curvature with finitely many local maxima and minima in the ordinary sense is strictly monotone on the intervening intervals, hence BV; the obstruction applies to that interpretation independently of any curvature derivatives.