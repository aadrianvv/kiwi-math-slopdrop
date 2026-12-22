# Every intermediate planar random-polytope exponent, with a genuine equivalent

Proposed proof, 19 December 2026 UTC. Not externally refereed.

**Question and precise scope.** Besau–Gusakova–Thäle ask for natural convex containers that interpolate between the two classical extremal asymptotics without Baire-generic oscillation; see [Oberwolfach Report 58/2024, pp. 3341–3342](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?isAllowed=y&sequence=1#page=41), and [their block-product paper](https://arxiv.org/abs/2411.19163). They give products of Euclidean balls, with a discrete set of power and logarithmic exponents in each fixed dimension. In dimension two we show that **every** power strictly between the polygonal and positive-curvature powers occurs, with an exact positive leading equivalent, in strictly convex \(C^{1,\eta}\) bodies with singular curvature. The two classical endpoints are not claimed as new. This is a fixed-dimensional continuum of powers, not a result about varying the dimension or varying a sampling density.

**Theorem.** For every \(0<\gamma<1/3\), there is a strictly convex planar body \(K\) of class \(C^{1,\eta}\) for some \(\eta>0\), and a constant \(c\in(0,\infty)\), such that for the hull \(P_n\) of \(n\) independent uniform points in \(K\),
\[
 \mathbb E f_0(P_n)\sim c n^\gamma,\qquad
 \mathbb E|K\setminus P_n|\sim c |K|\,n^{\gamma-1}.
\]
The same equivalents hold for homogeneous Poisson samples of mean \(n\). The planar edge count has the same equivalent. In addition
\(\operatorname{Var} f_0(P_n)\asymp n^\gamma\) and
\(\operatorname{Var}|K\setminus P_n|\asymp n^{\gamma-2}\)
in both models. The equivalent is the new part; the variance transfers via the known wet-part comparison and [the wet-part variance theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md). This proof uses that manuscript's common-cap barycenter estimate in a one-sentinel calculation.

## 1. A strictly convex self-affine cap

Fix \(\gamma\). Choose adjacent intervals \(I_1=[0,r]\), \(I_2=[r,1]\) with lengths \(r_1=r,r_2=1-r\), and Bernoulli weights \(m_1=m,m_2=1-m\). Their increasing affine maps from \([0,1]\) are denoted \(S_i\). Set
\[
 a_i=r_i^2m_i,\qquad a_1^\gamma+a_2^\gamma=1.                     \tag{1}
\]
We can impose \(\log a_1/\log a_2\notin\mathbb Q\). Indeed, for each \(0<r<1\) the strictly concave function
\[
 m\longmapsto r^{2\gamma}m^\gamma+(1-r)^{2\gamma}(1-m)^\gamma
\]
is below one at zero and above one at \(m=r\), the latter by \(3\gamma<1\). It has a unique crossing \(m(r)\) in \((0,r)\), with positive derivative there. This is a continuous branch. As \(r\downarrow0\), \(a_1\to0\) and by (1) \(a_2\to1\); the positive logarithm ratio diverges, so some value of the ratio is irrational.

Let \(\mu\) be the self-similar probability of the two interval maps with these weights. The full support is \([0,1]\), there are no atoms, and
\(\mu(S_i E)=m_i\mu(E)\) for Borel \(E\subset[0,1]\) (the two branches only meet at the atomless common endpoint). Put
\[
 f(x)=\int_0^x\mu([0,y])\,dy,\qquad L(x)=(1-x)f(0)+x f(1),\qquad
 K_0=\{(x,y):0\le x\le1,\ f(x)\le y\le L(x)\}.
\]
The graph is \(C^1\) and strictly convex, with \(f'(0)=0,f'(1)=1\) and \(0<f(1)<1\). In fact if \(\eta=\min_i(\log m_i/\log r_i)>0\), the interval weights of a cylinder of length \(\ell\) are at most \(\ell^\eta\). At the stopping scale \(\ell\le h<\ell_{\rm parent}\), all stopped intervals have length in \([\min(r_1,r_2)h,h]\), cover \([0,1]\) with disjoint interiors, and an interval of length \(h\) meets only a bounded number of them. Thus \(f'\) is \(\eta\)-Hölder. The curvature measure is singular when \(m\ne r\): relative to Lebesgue the address frequencies are \(r_1,r_2\), while \(\mu\)-almost surely they are \(m_1,m_2\), by the Bernoulli law of large numbers.

On each \(I_i\), \(f(S_i x)\) is an affine function of \(x\) plus \(r_i m_i f(x)\), by integrating the measure scaling relation. The cap \(K_i\) cut off by the secant joining the two graph endpoints of \(I_i\) is therefore an affine copy of \(K_0\) of area factor \(a_i\). Its vertical projection is \(I_i\): the extended secant lies below \(f\) outside that interval. More generally the same holds for any cylinder interval and the area factors multiply. The remainder of \(K_0\) outside the two child cap interiors is a triangle, between \(L\) and the broken secant joining the three consecutive graph endpoints.

## 2. A uniform-in-intensity endpoint loss bound for a planar cap

For a fixed planar convex body \(D\) and a fixed \(x\in\partial D\), let \(V_t(x)\) be the area of the points that share with \(x\) some cap of area at most \(t\). Put a support line at \(x\), and slice \(D\) at inward normal distance \(h>0\) from that line. If \(y\) on this slice belongs to a witnessing cap, at least one end \(b\) of the slice belongs to it too (the halfspace complement is convex). The triangle \(x,y,b\) is in the cap, so \(y\) lies within length \(2t/h\) of one of the two slice ends. The ranges of \(h\) and of the slice lengths are bounded for the fixed body. Integrating \(\min(C_D,4t/h)\) yields
\[
 V_t(x)=O_D\big(t(1+\log_+(1/t))\big).                            \tag{2}
\]
This estimate works for any supporting point, including endpoints with corners.

In a Poisson sample of intensity \(\lambda\) on \(D\), the expected number of old hull edges visible from \(x\) is \(O_D(1+\log_+\lambda)\). To see this, for an ordered pair of edge vertices \(p,q\) and its exterior cap of area at most \(t\) containing \(x\), change variables to the midpoint \(z=(p+q)/2\) and \(p\). The Jacobian is \(4\), \(z\) shares the cap with \(x\), and \(p\in D\cap(2z-D)\). The area of this centrally symmetric region is at most \(2t\), since the witnessing cap contains its center. Thus the measure of eligible pairs is at most \(8t V_t(x)\), as in the two-point case of the common-cap argument. For \(t_j=2^j/\lambda\) count cap areas in \((t_j/2,t_j]\), with all \(\le1/\lambda\) in the initial bin. Given the two points, their exterior side facing \(x\) is fixed almost surely; the remaining process avoids that cap at cost at most \(e^{-\lambda t_j/2}\) in the noninitial bins. The Poisson pair formula and (2) give an upper sum bounded by a constant times
\[
 (1+\log_+\lambda)\sum_{j\ge0} 2^{2j}\exp(-c2^j).
\]
The initial bin can use a constant factor; small counts giving a lower-dimensional hull contribute \(O(1)\). A bounded number of vertices can be lost per visible edge. Inserting a second deterministic sentinel can lose at most the vertices controlled by its visible old edges plus a constant: after the first insertion, every surviving old edge visible from the second had the same exterior side before the first insertion, and at most two new edges were created by the first insertion. Thus inserting two fixed points on \(\partial D\) loses \(O_D(1+\log_+\lambda)\) vertices in expectation.

For a cap \(D\) of a larger planar body and the two ends of its bounding chord as sentinels, every nonsentinel vertex of the local hull **after** sentinel insertion remains a vertex of the global hull. To verify this, choose a line uniquely exposing such a vertex \(z\), with both sentinels strictly in its retained open side. Local sample points lie strictly into the cap almost surely. If any point of the larger body outside the cap were on the exposing line or its exterior side, its segment to \(z\) would meet the chord in that same closed exterior side. The whole chord is in the retained open side, a contradiction. This proves the claimed survival for any such local cap, without an independence assertion between the survival events.

## 3. Exact renewal asymptotic

Let \(F(\lambda)\) be the expected vertex count in \(K_0\) for Poisson intensity \(\lambda\) per unit area (take one vertex for a singleton and zero for the empty hull). From the cap decomposition,
\[
 F(\lambda)=F(a_1\lambda)+F(a_2\lambda)+D(\lambda),\qquad
 |D(\lambda)|=O(1+\log\lambda)\quad(\lambda\ge1).                 \tag{3}
\]
For the upper bound, every global vertex is a vertex of the hull of its own group of points in \(K_1,K_2\), or the leftover triangle. The two cap groups have the stated means by their affine maps and the triangle contributes \(O(1+\log\lambda)\) by the classical polygon case (see [the Oberwolfach report, p. 3341](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?isAllowed=y&sequence=1#page=41)). For the lower bound add the two sentinels in each cap and use §2. The regions are disjoint up to area zero, so none of the surviving random vertices is double counted. The Poisson series and the bound of the vertex count by the point count give continuity of \(D\) and \(|D(\lambda)|=O(\lambda)\) as \(\lambda\downarrow0\).

Put \(b_i=-\log a_i>0,\ p_i=a_i^\gamma,\ G(t)=e^{-\gamma t}F(e^t)\) and \(q(t)=e^{-\gamma t}D(e^t)\). Equation (3) becomes
\[
 G(t)=q(t)+\sum_i p_i G(t-b_i).
\]
Iteration gives \(G=U*q\), where \(U=\sum_{k\ge0}\nu^{*k}\) for \(\nu=\sum_i p_i\delta_{b_i}\): the remainder tends to zero since \(G(t)=O(e^{(1-\gamma)t})\) as \(t\to-\infty\), and increments are bounded below positively. The directly Riemann integrable function \(q\) is continuous and decays exponentially up to a polynomial factor at both infinities. By the nonarithmetic key renewal theorem, since \(b_1/b_2\) is irrational,
\[
 \lim_{t\to\infty}G(t)=
 C=\frac{1}{\sum_i p_i b_i}\int_{0}^{\infty}
          D(\lambda)\lambda^{-1-\gamma}\,d\lambda .              \tag{4}
\]
There is no sign assumption on the remainder.

For positivity, stop each address at the first word \(w\) with \(a_w\le \lambda^{-1}\), with \(a_w\) the product of its area factors. Then \(a_{\min}/\lambda<a_w\le1/\lambda\) and the probabilities \(a_w^\gamma\) of the stopping words sum to one. Hence there are at least \(\lambda^\gamma\) stopped words. The corresponding global secant caps of \(K_0\) are pairwise disjoint up to their boundaries and each receives at least one sample with probability bounded below positively independently of \(\lambda\ge1\). Any occupied cap has a global hull vertex (maximize its cap normal). Consequently \(F(\lambda)\gtrsim\lambda^\gamma\); thus \(C>0\) in (4). This proves \(F(\lambda)\sim C\lambda^\gamma\).

## 4. A closed strictly convex container and the two sampling models

For a globally \(C^{1,\eta}\) container instead of the two corner endpoints of \(K_0\), first flatten its top chord by an affine shear. Its bottom graph then starts at slope \(-b\) and ends at slope \(1-b\) for \(b=f(1)\in(0,1)\). Rescale vertically by \(1/\sqrt{b(1-b)}\), so the total tangent turn between ends is \(\pi/2\). Use four congruent copies of this rescaled cap, with chords the directed sides of the unit square and their graphs bulging outward. The cap interiors are mutually disjoint. The boundary arcs meet with identical tangent directions because consecutive copies are rotated by \(\pi/2\). The resulting simple closed \(C^{1,\eta}\) curve turns monotonically once through \(2\pi\), hence bounds a convex body; the absence of any line segment in each arc gives strict convexity. Four side caps and the square interior give the same upper/lower comparison from §2, now with an additive \(O(\log\lambda)\) and main term the sum of four equal rescaled \(F\)'s. Thus the final \(K\) has \(\mathbb E f_0\sim c n^\gamma\) at Poisson mean \(n\) for some \(c>0\), by (4) and the fixed area normalizations.

The expected planar vertex count is nondecreasing with the fixed sample size ([Devillers–Glisse–Goaoc–Moroz–Reitzner, Theorem 1](https://arxiv.org/pdf/1211.7020#page=6)). At Poisson means \((1\pm\epsilon)n\), exponential tails and the bound by the sample count sandwich the fixed-size mean between the two Poisson means up to exponentially small additive error and a factor \(1+o(1)\). Taking the limit and then \(\epsilon\downarrow0\) gives the same leading coefficient for fixed sample size. Efron's identity \(\mathbb E|K\setminus P_n|=|K|\,\mathbb E f_0(P_{n+1})/(n+1)\) and its intensity version by Mecke give the claimed volume equivalents. The face count equals the vertex count in full planar dimension, with exponentially small Poisson exceptions. Finally the classical expected missed-volume comparison to \(w(1/n)\), and the cited wet-part variance theorem in area-one coordinates, give the two variance orders.

*Prior check:* Thäle–Winter, [Floating Body Asymptotics via Fractal Strings (11 November 2026)](https://arxiv.org/html/2611.16052v1), Example 4.1 and §5, already established the full continuum of planar powers in two-sided order for almost polygonal bodies, crediting the earlier Schütt–Werner Example 2.8. The distinct result here is the positive leading equivalent and globally strictly convex, C^{1,η} self-affine container, rather than a new claim of realizing the planar power alone. No exact variance coefficient is asserted.
