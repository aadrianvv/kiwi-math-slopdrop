# Continuous X-rays do not give continuous choices of small slices

[Croft–Falconer–Guy, *Unsolved Problems in Geometry* (1991), G7, printed p. 175](https://www.scribd.com/document/722412493/Unsolved-Problems-in-Geometry-Unsolved-Problems-in-Intuitive-Mathematics-1-Hallard-T-Croft-Kenneth-Falconer-Etc-1991-Z-Library) first asks whether a planar set of positive finite area has line sections of every sufficiently small positive length, and then asks whether the line can be chosen continuously as a function of its required length. The second answer is **no**, even for the closure of a bounded connected open set whose line-section lengths are jointly continuous on the entire space of lines. Our example itself attains all sufficiently small lengths. We do not decide existence of exact slices for every measurable planar set; we do show that the small positive interval always lies in the essential range in almost every direction.

The distinction matters: [Elekes–Keleti–Máthé, Theorems 5.10–5.12](https://arxiv.org/pdf/1109.6169#page=14) study when the Radon transform has a continuous or absolutely continuous representative. Their planar noncontinuity example does not address continuous inverse choices of levels; we exhibit failure even with positive continuity. Likewise the three-dimensional continuity result cited in G7 does not imply continuous level selection, and §2 gives a counterexample there too.

## 1. Connected planar example with joint continuity

Take annuli with radii \(a_j=1-2^{-2j}<b_j=1-2^{-(2j+1)}<a_{j+1}\) for \(j\ge1\). Their union's line-intersection length depends only on distance \(s\) from the origin. Write it as \(\ell(s)\). Individual summands are
\[
 2\left(\sqrt{(b_j^2-s^2)_+}-\sqrt{(a_j^2-s^2)_+}\right).
\]
They are continuous, with the entire tail bounded uniformly by the longest chord portion in the full annulus from \(a_j\) to \(1\), namely \(2\sqrt{1-a_j^2}\). Thus \(\ell\) is continuous and positive for \(0\le s<1\), and zero at \(1\). On the gap \((b_j,a_{j+1})\) it is strictly increasing: only outer annuli are met, and each summand for such an annulus is strictly increasing \(s\) while \(0<s<a_k<b_k\). Fix \(b_j<s_{j,1}<s_{j,2}<a_{j+1}\), and put \(d_j=\ell(s_{j,2})-\ell(s_{j,1})>0\).

Join each successive pair of open annuli by an open ellipse along the positive \(x\)-axis, whose major-axis endpoints lie strictly inside the two respective radial intervals. Give this ellipse minor semiaxis \(w_j\), small enough that its greatest norm is less than \(b_{j+1}\), \(w_j<1/8\), and
\[
        4\sum_{k\ge j}w_k<d_j/2\qquad (j\ge1).
\]
For example cap \(w_k\) by \(2^{-k-5}\min_{j\le k}d_j\). The union \(U\) of the open annuli and bridges is bounded, open and connected, and let \(E=\overline U\). Its boundary lies in the countable family of constituent circles and ellipses and the limiting unit circle: strictly inside the disk the union is locally finite. Consequently the boundary has zero linear measure on every line, so the length function of \(E\) is jointly continuous in direction and offset by dominated convergence in an arclength parameter on the line. In particular closure has not changed any line length. Applying the intermediate-value theorem along a fixed parallel family gives every sufficiently small positive length.

All earlier bridges are invisible to lines of offset at least \(s_{j,1}\). If a line with unit normal \(n=(n_x,n_y)\) and distance \(s>3/4\) meets any later bridge \(k\), its point there has \(0<x<1\) and \(|y|\le w_k<1/8\). Consequently \(|n_x|\ge s-w_k>1/2\). The line's unit tangent has vertical speed \(|n_x|\); hence its intersection with \(\{|y|\le w_k\}\) has length at most \(4w_k\). Therefore every line at offset \(s_{j,1}\) has length at most \(\ell(s_{j,1})+d_j/2\), strictly below the length of every line at offset \(s_{j,2}\).

Suppose a continuous choice \(L(t)\) gave length \(t\) for \(0<t<\delta\). Its distance \(s(t)\) from the origin is continuous, \(s(t)<1\), and \(s(t)\to1\) as \(t\downarrow0\) because \(\ell\) has a positive minimum on each compact interval in \([0,1)\). Fix \(t_0\in(0,\delta)\) and take a gap with \(s_{j,1}>s(t_0)\). As \(t\) increases from sufficiently near zero to \(t_0\), continuity forces a hit of \(s_{j,2}\) followed by a hit of \(s_{j,1}\); no monotonicity of \(s(t)\) is assumed. The first hit has strictly greater section length than the second, contradicting that their required lengths are their increasing time parameters.

## 2. Three-dimensional selection also can fail

Use the analogous concentric closed spherical shells with their limiting unit sphere; optionally add a radial segment joining them, which changes no plane-section area. Every plane-section area is a continuous function of its offset, again by dominated convergence since boundary spheres have plane area zero. An individual shell contributes \(\pi[(b_j^2-s^2)_+-(a_j^2-s^2)_+]\), so the total is **constant** on each radial gap. It is positive for \(s<1\) and zero at \(1\). An identical two-offset argument (now the intersection areas are equal) rules out a continuous selection of all sufficiently small areas. The three-dimensional continuity statement cited by CFG is about attainment, not a way to continuously select the sections.

## 3. Universal essential-range interval in the plane

For any measurable \(E\subset\mathbb R^2\) of finite positive area, choose \(R>0\) with \(|E\cap B_R|>0\) and put \(c=|E\cap B_R|/(2R)\). For almost every unit normal \(n\), the essential range of \(g_n(s)=\int_{n\cdot x=s}1_E\,d\mathcal H^1\) contains \([0,c]\). This means that every open interval about a value in \([0,c]\) is met on a positive-measure set of offsets; it need not give an exact offset at a prescribed value.

Indeed the Fourier-slice identity gives \(\widehat g_n(\tau)=\widehat {1_E}(\tau n)\). Since \(1_E\) is in \(L^1\cap L^2\), the Fourier transform is bounded, and polar coordinates with Plancherel show that its line restrictions have finite \(\int(1+|\tau|)|\widehat g_n(\tau)|^2\,d\tau\) for almost every \(n\). Thus \(g_n\) is in the fractional Sobolev space \(H^{1/2}(\mathbb R)\); the \(L^1\) slice is identified with this \(L^2\) representative by Fourier uniqueness. Fubini gives \(\int_{-R}^R g_n\ge |E\cap B_R|\), hence essential supremum at least \(c\); integrability gives essential infimum zero.

If some \((a,b)\subset(0,c)\) were missed almost everywhere, composition with the Lipschitz ramp from \(0\) at \(a\) to \(1\) at \(b\) would give a nonzero indicator \(1_A\in H^{1/2}\) with \(|A|<\infty\). This is impossible: the fractional seminorm implies
\[
 \int_0^1\frac{\|1_A(\cdot+h)-1_A\|_1}{h^2}\,dh<\infty,
\]
because the squared \(L^2\) norm of an indicator difference equals its \(L^1\) norm. Along some \(h_k\downarrow0\) the difference quotient has \(L^1\) norm tending to zero. Testing against smooth compactly supported functions forces the distributional derivative of \(1_A\) to vanish, making it a constant almost everywhere, contrary to finite positive measure. This proves the claimed essential range without mistaking it for exact attainment.
