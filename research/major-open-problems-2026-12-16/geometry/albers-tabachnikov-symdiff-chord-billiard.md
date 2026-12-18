# An exact twist billiard for free polygon approximation in symmetric difference

**Theorem.** Let \(K\subset\mathbb R^2\) be a convex body with smooth boundary and strictly positive curvature, and let \(\alpha,\beta>0\). Define
\[
E_n=\min_{P}\{\alpha|P\setminus K|+\beta|K\setminus P|\},
\]
where \(P\) ranges over convex polygons with at most \(n\) vertices, \(n\ge3\), with no containment constraint. There is an explicit exact area-preserving positive twist map of a bounded exterior annulus, such that \(E_n/\alpha\) is its minimum total action at winding one and period \(n\), with the inner-boundary primitive normalization below. Equivalently \(E_n=\alpha n\,b(1/n)\), where \(b\) is the rational minimal mean action. Moreover \(E_{n-1}+E_{n+1}>2E_n\) for \(n\ge4\).

For \(\alpha=\beta=1\), this answers the area symmetric-difference question at the end of [Albers–Tabachnikov, *Monotone twist maps and Dowker-type theorems*, 2024, §5 / PDF p. 23](https://msp.org/pjm/2024/330-1/pjm-v330-n1-p01-s.pdf#page=23) ([author arXiv text](https://arxiv.org/html/2307.01485v2)), reprised as “Approximating a convex curve by polygons with respect to the symmetric difference” in [Albach et al., arXiv:2602.12896, p. 19](https://www.math.toronto.edu/khesin/papers/OpenBilliardProblems2602.12896.pdf#page=19). It does not address perimeter deviation or interpolating Hamiltonians. The length balance at optimal sides and nonstrict Dowker convexity have classical predecessors: [Eggleston (1957)](https://doi.org/10.1112/plms/s3-7.1.351) and G. Fejes Tóth, *On a Dowker-type theorem of Eggleston*, Acta Math. Acad. Sci. Hungar. 29 (1977), 131–148, including weighted convexity; see [Brass–Lassak, §II](https://refubium.fu-berlin.de/bitstream/handle/fub188/17758/tr_b00-20.pdf?sequence=1#page=2) and *Research Problems in Discrete Geometry*, §11.5. The new claim here is the exact dynamical representation, not priority for Dowker convexity or for the necessary edge balance. No estimate comparing different target bodies is asserted.

## 1. Balance of the complete chord at every optimal edge

Put \(\tau=\alpha/(\alpha+\beta)\in(0,1)\). A minimizer exists: comparison to an inscribed nondegenerate triangle gives \(E_n<\beta|K|\), so along a minimizing sequence \(|P\cap K|\) is bounded below and \(|P|\) bounded above. Such convex polygons have bounded vertices. Indeed if \(v\in P\) is far from the origin and \(K\subset B(0,R)\), choose two points \(p,q\) in \(P\cap K\) whose separation projected onto the line perpendicular to \(v\) is at least \(|P\cap K|/(2R)\), by the elementary product-of-widths bound. The triangle \(vpq\subset P\) has twice its area at least \(|v||P\cap K|/(2R)-R^2\). Compactness of bounded vertex lists and continuity of area symmetric difference for convex bodies give the minimizer, still with positive area.

Orient its boundary counterclockwise. One may independently translate and rotate an edge's supporting line slightly, leaving the other lines fixed, since the extreme vertices are distinct and adjacent lines transverse. If \(s\in[0,L]\) is arclength on that edge, arbitrary affine first-order outward speeds \(u(s)\) are obtained. The first variation is
\[
\int_0^L u(s)\big(\alpha-(\alpha+\beta){\bf1}_K(s)\big)\,ds.
\]
To see this directly, integrate along the perpendicular thin edge strip; the two end slivers are \(O(\epsilon^2)\) and the trace of the indicator is unambiguous except at the at most two points on \(\partial K\). Test \(u=1,s\). The edge's intersection with \(K\) is an interval of length \(\tau L\) with midpoint \(L/2\). It lies strictly inside the edge, so it is the complete chord of \(K\) on that line, and both vertices lie outside \(K\).

A minimizing polygon with fewer than \(n\) vertices can be strictly improved: move the midpoint of one edge a little outward and take its convex hull with the old polygon. For a small displacement it adds only the triangle over that edge. The normal-speed hat has height one, integral \(L/2\), and integral \(L(\tau-\tau^2/2)\) on the central chord. The area variation is \(-\alpha L(1-\tau)/2<0\). Thus a minimizer uses exactly \(n\) vertices.

## 2. The exterior chord map and its orientation

Write \(t=(1-\tau)/(2\tau)>0\), \(a=1+t\), so \(a+t=1/\tau\). Define
\[
\widehat K=aK-tK,\qquad \Omega=\operatorname{int}\widehat K\setminus K .
\]
The support functions show \(K\subset\operatorname{int}\widehat K\), since \(h_{\widehat K}(n)-h_K(n)=t(h_K(n)+h_K(-n))>0\). An oriented chord \(p\to q\) with endpoints in \(\partial K\) is extended to
\[
v=ap-tq,\qquad w=aq-tp. \tag{1}
\]
Its central fraction is \(\tau\). From \(v\in\Omega\) there are exactly two rays of the form (1). Indeed \(K\cap[v+(t/a)(K-v)]\) has nonempty interior precisely when \(v\in\operatorname{int}\widehat K\), and is seen from \(v\notin K\) in a nontrivial closed angular interval of width \(<\pi\). For a ray on which \(K\) has near and far parameters \(A<B\), the lens has interval \([A,(t/a)B]\) when nonempty. Equality \(B/A=a/t\) holds exactly on the extreme two angular rays of the lens: all interior directions meet the interior of this full-dimensional lens by convexity. Such a ray is not tangent to \(K\). At its intersection point the normals at \(p\) and \(q\) are not parallel. Equality of normals would mean \(p=q\); opposite normals would put \(v\) on \(\partial\widehat K\) by (1) and the support inequalities. The same argument shows \(w\in\Omega\).

Define \(T(v)=w\) along the clockwise extreme ray. For an orientation check let \(e\) be the ray unit vector, \(J\) rotation through \(+\pi/2\), and \(n_p,n_q\) the outward normals. For a small CCW change of the ray angle, implicit differentiation gives
\[
\frac{d}{d\theta}\left(B-\frac at A\right)
=B\left(\frac{n_p\cdot Je}{n_p\cdot e}-\frac{n_q\cdot Je}{n_q\cdot e}\right)
\]
at equality. Since \(n_p\cdot e<0<n_q\cdot e\), its sign is that of \(\det(n_p,n_q)\), which is nonzero. It is positive for the clockwise ray, negative for the other. On reversing the flight from \(w\), the near and far normals are interchanged and the ratios do not change under \(e\mapsto-e\). The inverse therefore uses the counterclockwise ray. With CCW tangents \(u,z\) at \(p,q\), the forward branch is equivalently \(\det(u,z)>0\): the CCW normal turn from \(p\) to \(q\) is in \((0,\pi)\). From (1), the Jacobians of the maps \((p,q)\mapsto v,w\) in CCW arclength coordinates both equal \(-at\det(u,z)\). These coordinates give local smoothness, a smooth inverse, and preservation of Euclidean area.

The map extends continuously as the identity on \(\partial K\): every limiting chord for \(v\to x\in\partial K\) must have \(p=q=x\) by strict convexity and (1). At the outer boundary, for \(v=ap(n)-tp(-n)\), where \(p(n)\) is the support point with normal \(n\), the unique limiting chord gives \(T(v)=ap(-n)-tp(n)\). Thus on the outer boundary it is the fixed-point-free order-two map taking outer normal \(n\) to \(-n\).

There is a useful winding convention. At a vertex \(w=T(v)\), the previous far point \(q\) and the next near point \(p'\) are both on the visible arc of \(K\) from \(w\). Its normals satisfy \(n\cdot w>h_K(n)\), a connected angular interval of width \(<\pi\) after choosing the origin in \(\operatorname{int}K\). Indeed this set is the intersection over \(y\in K\) of \(\{n:n\cdot(w-y)>0\}\), hence the spherical section of a convex cone within an open hemisphere. On the visible arc the argument of \(z-w\) strictly decreases as \(z\) traverses \(\partial K\) counterclockwise, since its derivative has the sign of \(\det(z-w,z')<0\). Thus \(q\to p'\) follows the visible arc CCW, from the counterclockwise incoming reverse ray to the clockwise outgoing ray. Lifting tangent angles using \(p\to q\to p'\) defines the forward lift, which extends the identity lift at the inner boundary and increases by a half-turn in outer-normal coordinates on the outer boundary. It gives the same winding as polar angle of \(v\): \(v\cdot n_p>0\), so the lifted difference of the polar argument and the tangent angle at \(p\) is a single continuous value in \((-\pi,0)\).

The angle of the flight \(v\to w\) lies strictly between the lifted tangent angles at \(p\) and \(q\), because it enters \(K\) at \(p\) and leaves at \(q\), and that tangent interval has length \(<\pi\). Consecutive flight arguments differ modulo \(2\pi\) by the positive exterior turn in \((0,\pi)\) (the complementary angle to the interior view cone at their common vertex). With the above lifts, their difference really is in \((0,\pi)\): the integer choice is continuous on the connected \(\Omega\), and near the inner boundary all four chord endpoints and their lifted tangent angles coalesce. Consequently the total turn of a periodic orbit is \(2\pi\) times its winding. Every winding-one periodic orbit is a strictly convex simple polygon. For an elementary proof, fix one of its directed edges as horizontal. Other flight directions strictly increase through a complete turn, so the vertical increments are first nonnegative and then nonpositive. The height starts and ends at zero and is strictly positive at vertices not on that edge (the first and last turns are strict and less than \(\pi\)). Each edge thus supports the convex hull only at its two endpoints.

Conversely, the oriented boundary of any minimizing polygon from §1 is an orbit. At each vertex both incident chords give different rays of (1), so it cannot be on \(\partial\widehat K\), where the support pair and ray are unique. The interior angle of the CCW convex polygon is the smaller angle traced counterclockwise from the outgoing ray to the reverse incoming ray; thus it always uses the clockwise ray. Its total turn is \(2\pi\), so it has winding one.

## 3. Exact action, twist, and the minimum

Let \(\lambda_v=\tfrac12\det(v,dv)\), so \(d\lambda\) is area. In (1) the mixed terms in \(\lambda_w-\lambda_v\) cancel, giving
\[
T^*\lambda-\lambda=d A,\qquad
A(v)=\frac{a+t}{2}\int_{\partial K[p,q]}\det(z,dz)
=\frac12\det(v,w)+(a+t)C(v,w), \tag{2}
\]
where \(\partial K[p,q]\) is the CCW arc and \(C(v,w)\) is the area of the \(K\)-cap on the right of the chord. The last equality is Green's theorem and \(\det(v,w)=(a+t)\det(p,q)\).

For a winding-one orbit polygon \(P\), the right-hand \(K\)-caps of different edges are disjoint up to their boundaries. Each cap arc's endpoints are in the relative interior of its edge of \(P\), so strictly inside the halfplanes of all other edges. Two such open circular arcs cannot overlap: neither contains an endpoint of the other. If two strict cap halfplanes met inside \(K\), their common open wedge contains a ray from that point to \(\partial K\) staying in both strict halfplanes, giving an overlap of the two arcs. Oppositely parallel boundaries cannot both be violated because \(P\) is nonempty. Thus the cap areas sum to \(|K\setminus P|\), and the polygon area formula and \(\alpha(a+t)=\alpha+\beta\) give
\[
\alpha\left(\sum_i A(v_i)-|K|\right)
=\alpha(|P|-|K|)+(\alpha+\beta)|K\setminus P|
=\alpha|P\setminus K|+\beta|K\setminus P|. \tag{3}
\]
By §2, minimizing the left over winding-one period-\(n\) orbits is exactly \(E_n\).

Here is a direct twist check, not just area preservation. Choose the origin in \(\operatorname{int}K\) and use polar angle and momentum \(I=|v|^2/2\). In the oriented basis \((u,z)\) of the two CCW unit tangents at \(p,q\), write
\[
p=(c-\Delta_1,-b),\qquad q=(c,-b+\Delta_2).
\]
Both \(c,b\) are positive because the two support lines strictly separate the origin from their outer halfplanes; \(\Delta_1,\Delta_2>0\) are the strict support gaps at the other chord endpoints. By (1),
\[
v=(c-a\Delta_1,-b-t\Delta_2),\qquad
w=(c+t\Delta_1,-b+a\Delta_2).
\]
In these tangent coordinates \(DT(v)\) on vectors is diagonal with entries \(-t/a,-a/t\) by differentiating separately in the two endpoint arclengths. Therefore
\[
\frac{\det(w,DT(v)v)}{\det(u,z)}
=\left(\frac at-\frac ta\right)cb+(a+t)(c\Delta_2+b\Delta_1)>0 .
\]
This is the sign of the derivative of the outgoing polar angle with respect to the incoming radius, hence strict positive twist.

## 4. A global variational normalization and strict Dowker

The preceding sections already give the all-\(n\) minimum periodic action formula. To put it in ordinary generating-function coordinates, use polar angle in turns, \(\theta\), and let \(B(\theta)\) be the lift of the outer boundary map. Then \(B\) is smooth increasing and \(B^2(\theta)=\theta+1\) by §2. The increasing change \(x=(\theta+B(\theta))/2\) makes this lift \(x\mapsto x+1/2\) and does not change the twist sign. Write \(\lambda=Y\,dx\). Subtract the incoming inner-boundary momentum \(Y_0(x)\) and set \(y=Y-Y_0(x)\); the outer momentum is now \(g(x)>0\). In the \((x,x')\)-coordinates supplied by the twist, the physical generating function is
\[
H(x,x')=A(v)-\int_x^{x'}Y_0(s)\,ds,\qquad 0<x'-x<\tfrac12 .
\]
Indeed \(dH=y'\,dx'-y\,dx\). Since \(\int_0^1Y_0(s)ds=|K|\), the action of a winding-one orbit is \(\sum A(v_i)-|K|\). The function and its first derivatives extend continuously to the closed strip: the angle/radius parametrization is a homeomorphism on compact strip quotients up to both boundaries, with the inverse given by strict monotonicity in the radial fiber, and \(dH\) is expressed by continuous incoming/outgoing momenta there. Thus \(H(x,x)=0\) with zero derivatives; at \(x'=x+1/2\) the partial derivatives are \(-g(x),g(x')\).

For a completely finite-period argument one may extend \(H\) to a diagonally periodic \(C^1\) function on all \((x,x')\). For \(d=x'-x\le0\) use \(d^2/2\), and for \(d\ge1/2\) use
\[
H(x,x+1/2)+\int_{x+1/2}^{x'}g(s)\,ds+\tfrac12(d-1/2)^2 .
\]
The indicated first derivatives agree at both seams. Outside the strip the mixed derivative is \(-1\); inside, \(H_{xx'}<0\) by twist. In particular \(H_x(x,x')\) is strictly decreasing in its second argument for every \(x\), and the analogous statement holds for \(H_{x'}\) in its first. The resulting global generating relation \(y=-H_x,y'=H_{x'}\) is unique in both directions; the quadratic tails give its full range. Below \(y=0\) it has constant \(y=d<0\); above \(y=g(x)\), the excess \(y-g(x)=d-1/2>0\) is constant. These nonphysical orbits have rotation outside \((0,1/2)\), and the two seam graphs are invariant with rotations \(0,1/2\).

Let \(T_{p,q}\) be the minimum of the sum of the extended generating function on \(x_{i+q}=x_i+p\). It exists modulo diagonal integer translation, by quadratic coercivity in increments. It is stationary by \(C^1\) regularity, hence an orbit, so for \(p/q\in(0,1/2)\) it is physical. This verifies the rational minimal-action interpretation with no regularity assumption on the twist map across the two boundary circles. Equations (2)–(3) give \(E_n=\alpha T_{1,n}=\alpha n\,b(1/n)\).

For completeness strict Dowker follows from two elementary crossing arguments. Strict submodularity of \(H\) follows by integrating the strict monotonicity of \(H_x\): when \(a<b,c<d\), \(H(a,c)+H(b,d)<H(a,d)+H(b,c)\). If \(x_i\) has period data \((2,2n)\), compare it with \(z_i=x_{i+n}-1\), of the same action. The pointwise minimum and maximum each satisfy period data \((1,n)\), and their combined action over \(2n\) steps is no greater than that of \(x,z\) by submodularity edge by edge. This gives \(T_{2,2n}\ge2T_{1,n}\), and repeating a minimizer gives equality.

Compare lifts \(x_i,y_i\) of the minimizing \((1,n-1),(1,n+1)\) orbits; their different average increments force their order to change. At a strict crossing between adjacent indices, swap the two outgoing edges and splice the two periods into one \((2,2n)\) configuration. Concretely, starting at \(x_i\) take the new link to \(y_{i+1}\), follow \(y\) to \(y_i+1\), take the new link to \(x_{i+1}+1\), and follow \(x\) to \(x_i+2\). Diagonal periodicity and strict submodularity make its action strictly less than the sum of the original two. If instead \(x_i=y_i\) at some index, concatenate the two periods at that point. The action then equals the original sum, but the spliced configuration is not stationary there: the incoming link from one original orbit and outgoing link from the other give a nonzero derivative by the strict monotonicity of \(H_x\). The successors cannot coincide because two consecutive positions determine a unique global orbit, whereas the two rotations are different. A small variation lowers its action. In both cases the sum exceeds \(T_{2,2n}=2T_{1,n}\), proving the stated strict inequality. \(\square\)