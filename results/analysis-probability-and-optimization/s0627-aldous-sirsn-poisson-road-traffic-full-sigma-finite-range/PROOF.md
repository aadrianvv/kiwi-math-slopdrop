# Finite traffic densities in the Poisson-road scale-invariant network

Let \(d\ge2\) and \(\gamma>d\). In the Kendall–Kahn Poisson-road metric in \(\mathbb R^d\), let \(R(x,y)\) be the travel-time geodesic between \(x,y\), and define, for ordered endpoints,
\[
 \nu_\beta(B)=\int_{\mathbb R^d}\int_{\mathbb R^d}
       |x-y|^{-\beta}\,\mathcal H^1(R(x,y)\cap B)\,dy\,dx .
\]
Then, almost surely, simultaneously for \(d<\beta<2d\), this measure is sigma-finite. It has finite density at length-almost every point of each Poisson road. If \(\sigma_c z=cz\), then
\[
  (\sigma_c)_*\nu_\beta\ \stackrel{\rm law}=\ c^{\beta-(2d+1)}\nu_\beta .
\]
In every dimension its restriction to each individual road is locally finite in the range
\[
 d<\beta<\beta_*(d,\gamma):=
  2d-\frac{d-1}{\gamma-1}(d+1-\gamma)_+ .                    \tag{1}
\]
In the plane, the restriction to **each major-road tier** \(E(\infty,s)\), \(s>0\), is locally finite in the range (1). In particular the entire \(2<\beta<4\) range of tier-local finiteness holds for the planar Poisson-road model when \(\gamma\ge3\), including \(\gamma=3\). For \(2<\gamma<3\) the planar sigma-finiteness range is still \(2<\beta<4\); we do not claim tier-local finiteness above (1), or in higher dimensions.

**Question and scope.** Aldous’s [published Open Problem 5, EJP 2014 §8.3, PDF p.37](https://emis.de/ft/43138#page=37) asks for sigma-finiteness and the scaling of the traffic measure for \(2<\beta<4\). His [preprint Open Problem 31, §8.3, PDF p.49](https://arxiv.org/pdf/1204.0817#page=49) asks explicitly for local finiteness on \(E(\infty,1)\), allowing regularity assumptions. The result here covers the entire published range in the canonical **Poisson-road model**, and the indicated stronger tier statement. It is not a universal SIRSN claim. The earlier Kiwi [general traffic note](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/aldous-sirsn-major-roads/TRAFFIC.md) already gives general finiteness for \(2<\beta\le3\), a universal-axioms counterexample for \(\beta>3\), and a bounded-stretch sufficient condition. Here stretch is not assumed bounded and no new moment theorem about the unit-separation geodesic is invoked. Inputs are [Kendall, *From random lines to metric spaces*](https://arxiv.org/abs/1403.1156), [Kahn, *Improper Poisson line process as SIRSN in any dimension*](https://arxiv.org/pdf/1503.03976) (Thms. 3.1, 4.8, 6.1–6.2), and, only for the planar tier conclusion, [Blanc–Curien–Kahn, *Geodesics in planar Poisson roads random metric*, Thm. 1](https://arxiv.org/pdf/2407.07887#page=3). These primary sources concern geometry, confluence, and the length intensity, rather than the weighted endpoint traffic integral.

## 1. Metric inputs, compact localization, and integration

Put \(g=\gamma-1\), \(b=(d-1)/g\), and \(a=1-b=(\gamma-d)/g>0\). The mean number of roads of speed at least \(v\) hitting a radius-\(u\) ball is \(C_d u^{d-1}v^{-g}\). On each compact there is almost surely a finite maximum speed. Driving paths are absolutely continuous with instantaneous speed bounded by that of the road at the current point (zero off all roads). The geodesics exist, are simple, and are unique for each specified pair almost surely by Kendall–Kahn. In particular, as a length measure, almost every point on a route lies on a road: by absolute continuity and the one-dimensional area formula the image of the times outside the union of roads has zero length. No nonpause theorem is needed for this particular assertion.

We use the jointly measurable geodesic mark, up to a Lebesgue-null set of endpoint pairs. For explicit measurability, enumerate the marked lines measurably; the resulting speed \(V_\Pi(z)\) is jointly Borel and upper semicontinuous in \(z\) for fixed environment, because on each compact its positive superlevel sets are finite unions of pieces of closed lines. A continuous curve \(\xi\) on \([0,1]\) contained in a closed ball, with its given parameter accelerated to run over time \([0,t]\), is speed-admissible exactly when
\[
 |\xi(v)-\xi(u)|\le t\int_u^v V_\Pi(\xi(w))\,dw
\]
for all rational \(u<v\). The converse follows by local boundedness and differentiation. The criterion is Borel and, for fixed \(\Pi,t\) with bounded speeds on the ball, defines a compact set of curves with prescribed endpoints (Arzelà–Ascoli and reverse Fatou). Countably many ball radii, compact-section projection and uniformization give a measurable time metric and minimizing curve selection. At almost every pair given the environment the minimizing curve is unique, by fixed-pair uniqueness and Fubini, so the choice of version does not affect the integral or its similarity law. Arclength integration on continuous rectifiable curves is measurable, by rational length partitions and the corresponding monotone arclength parametrization.

For any fixed compact ball \(K\), almost surely some finite \(L\) has the following property: for almost every pair whose route meets \(K\), at least one endpoint is in \(B(0,L)\). To see this first for sampled pairs in the dense cloud of independent space-time Poisson points defining the tiers, a route with both endpoints outside \(B(0,L)\) which visits \(K\subset B(0,R_0)\) supplies at least unit length in
\[
 K^+\cap E(\infty,L-R_0-2),
 \qquad K^+=B(0,R_0+2).
\]
Indeed follow a unit of arclength from a visiting point; both endpoints are far enough, and the subpath is simple. The tier intensity is \(p(s)=p(1)s^{1-d}\) by Kahn’s SIRSN bound and similarity, so Markov’s inequality bounds the probability by \(O_K(L^{1-d})\). The decreasing existence events therefore vanish eventually almost surely. Given the route environment, any positive-product-measure set of unsampled pairs with these properties contains such pairs in \(B(0,m)^2\) for some integer \(m\). In each pair of disjoint unit intervals of Poisson time, condition on there being exactly one point in this ball in each interval; the selected ordered pair is independent uniform there. Independent trials detect the positive-measure set almost surely. Use countably many \(L,m,K\). This gives a common excluded null set of endpoints for all \(z\in K\).

Write \(\mathcal L\) for the union of the countably many roads and set
\[
 h_\beta(z)=\int |x-y|^{-\beta}\,{\bf1}_{\{z\in R(x,y)\}}\,dx\,dy.
\]
By Tonelli and the length support above, \(\nu_\beta=h_\beta\,\mathcal H^1|_{\mathcal L}\). The \(|x-y|\ge1\) part of \(h_\beta\) on \(K\) is bounded by the finite random constant \(2|B(0,L)|\int_{|w|\ge1}|w|^{-\beta}dw\) for \(\beta>d\). The same compact localization works for all short pairs meeting \(K\); both endpoints are then in \(B(0,L+2)\).

A further probability-one statement from Kahn’s [Theorem 3.1, PDF pp.10–11](https://arxiv.org/pdf/1503.03976#page=10) is the uniform metric bound on each deterministic compact:
\[
 T(x,y)\le C_K |x-y|^a(1+\log(1/|x-y|))^{1/g},
 \qquad 0<|x-y|\le1/2.                                      \tag{2}
\]
For a direct derivation, apply the theorem with forbidden set empty and one covering ball of radius \(O(2^{-j})\), to \(O_K(2^{jd})\) deterministic balls covering all pairs at separation at most \(2^{-j}\); take the failure parameter \(2^{-(d+3)j}\) and sum over \(j\). Passing from dyadic shells changes only a constant. For routes of short separation meeting \(K\), the compact endpoint bound and (2) make their total driving times uniformly small. Such a route cannot exit \(K^+\): the portion before its first departure from \(K^+\) starting at a point in \(K\) would require a fixed positive time, because the speed in \(K^+\) is bounded. Indeed for any \(z\in R(x,y)\cap K\) and \(r\le |x-y|<2r\), for all sufficiently small \(r\),
\[
 M:=\max_{w\in R(x,y)}|w-z|
 \le C_K r^a(1+\log(1/r))^{1/g}.                             \tag{3}
\]
Here and below random compact constants can be bounded by an integer before making deterministic expectation estimates.

If desired, the traffic equals the increasing limit of its tier restrictions as \(s\downarrow0\), as in Aldous’s construction. For each fixed \(s>0\), bounded window and endpoint ball, obtain iid uniform endpoint pairs in the latter by accepting independent time slabs having exactly two Poisson points in it and ordering them by time. Given the road process, these pairs have the uniform product law. In the window let \(U_n\subset E(\infty,s)\) be the union of their first \(n\) trimmed routes, omitting the portions at distance less than \(s\) from either endpoint. The expectations of the newly added lengths tend to zero by the finite expected tier length. The conditional mean new length, given the environment and first \(n\) pairs, is the uniform endpoint integral of trimmed length missing from \(U_n\); these conditional integrals decrease to zero almost surely. Thus for almost every pair the trimmed length missing from \(E(\infty,s)\) in the window is zero. Countably many endpoint balls, windows, and \(s\downarrow0\) give the assertion since endpoint points have zero length.

## 2. Finite length-density through each typical road point

A deterministic fact is useful. Suppose a simple rectifiable curve from \(x\) to \(y\) passes through \(z\) on a line \(\ell\), and write \(D_{\rm off}\) for its length off \(\ell\). Then
\[
       \max_w |w-z|\le 2D_{\rm off}+|x-y|.                    \tag{4}
\]
To prove this, project onto \(\ell\). Each level between the minimum and maximum of this projection, other than its two extrema and the interval between the endpoint projections, is visited at least twice. At most one visit can be on \(\ell\), by simplicity. Consequently the projection of the off-line part has Lebesgue measure at least the full projection range minus \(|x-y|\), and cannot have measure exceeding \(D_{\rm off}\). Since \(z\) has its projection in that range, the longitudinal deviation from \(z\) is at most \(D_{\rm off}+|x-y|\). The transverse deviation of any point is at most \(D_{\rm off}\), by following the curve toward \(z\) until it touches \(\ell\). This proves (4), without any assumption about the number or continuity of the visits to \(\ell\).

Under the Palm law of a fixed marked road \((\ell,v)\), delete that road. For every fixed \(z\in\ell\) and each \(0<\delta<b\), a union bound gives
\[
 \Pr\bigl(V_{\Pi\setminus\{(\ell,v)\}}(B(z,2^{-j}))>
                  2^{-j(b-\delta)}\bigr)\le C\,2^{-jg\delta}.
\]
Thus, by Borel–Cantelli and dyadic comparison, the maximum speed on the other roads meeting \(B(z,M)\) is at most \(C_z M^{b-\delta}\) as \(M\downarrow0\). Applying Fubini in \(z\) under this Palm law and then Mecke, this holds almost surely at length-almost every \(z\) of **each** road, for every rational \(\delta\in(0,b)\). It need not hold uniformly along a road.

For any such \(z\), consider a route through it with separation in \([r,2r)\). If \(M\ge4r\), (4) makes the off-line length at least \(M/4\). By (3) the whole path lies in the ball where the Palm speed bound applies. Its time is at least \(c_z M^{1-b+\delta}=c_z M^{a+\delta}\), whereas (2) bounds the time above. Including the case \(M<4r\), we have
\[
 M\le C_z r^{a/(a+\delta)}(1+\log(1/r))^{1/[g(a+\delta)]}.
\]
The source therefore lies in the ball of this radius around \(z\) and the destination within \(2r\) of the source. It follows that the contribution of the shell to \(h_\beta(z)\) is bounded by
\[
 C_z r^{\,d+da/(a+\delta)-\beta}
             (1+\log(1/r))^{d/[g(a+\delta)]}.
\]
For \(\beta<2d\) choose a rational \(\delta>0\) small enough to make this summable over dyadic \(r\downarrow0\). Finite numbers of larger shells follow from the common compact bound in §1. The underlying \(\mathcal H^1|_{\mathcal L}\) is sigma-finite (cover by bounded pieces of the countably many lines), so a finite almost-everywhere density is enough for the asserted sigma-finiteness. Under dilation by \(c\), the speeds scale by \(c^b\) and the time metric by \(c^a\), preserving the law of the marked roads after the combined transformation. Route length scales by \(c\); endpoint volume by \(c^{2d}\) and the weight by \(c^{-\beta}\). This proves the claimed pushforward law with its stated direction.

## 3. Local integrability on each road

We first show a uniform local chord property of a *fixed* marked road of speed \(v>0\). On the compact part of a line \(\ell\), all sufficiently small balls centered there have the following property: a geodesic contained in such a ball meets \(\ell\) in a single segment, possibly a point or the empty set. In \(d\ge3\), the finitely many other roads of speed at least \(v/2\) in a fixed compact enlargement do not intersect \(\ell\) almost surely. Hence such a ball excludes them, and a direct segment on \(\ell\) between any two visits is fastest. In \(d=2\), the finitely many faster roads there are nonparallel to \(\ell\) almost surely. Let \(\theta_*>0\) have sine equal to the smallest absolute sine of their angles with \(\ell\) (use one if there are none). Choose a threshold \(0<v_0<v\sin\theta_*/4\). The larger finite set of roads of speed at least \(v_0\) has no triple intersections, so compactness ensures every sufficiently small ball centered on \(\ell\) meets at most one other such road \(\ell'\), uniformly in the center. If none or if it is not faster, no detour can improve on the direct segment. Otherwise, in any simple subpath between two visits to \(\ell\), the portion on \(\ell'\) of length \(u\) has perpendicular projection of measure \(u|\sin\theta|\), where \(\theta\) is the angle between the lines. For almost every such nonzero level the subpath must attain it again, off both lines, because its endpoints have perpendicular coordinate zero and \(\ell'\) has just one point at that level. Therefore the slow portion has length \(w\ge u|\sin\theta|\). Its time alone is at least \(w/v_0>(w+u)/v\) if \(w>0\). Including the time of any portions on \(\ell\), a genuine detour is slower than the direct segment on \(\ell\). This proves the property. The simplicity, absence of parallel or triple incidences in the planar finite lists, and absence of pair incidences in dimension at least three all hold simultaneously for actual roads by the diffuse Poisson intensity.

Here is a fixed-time variant of the speed-record estimate in [Kahn, proof of Theorem 5.1, PDF pp.25–27](https://arxiv.org/pdf/1503.03976#page=25). In an unaugmented Poisson environment, if a speed-admissible path from a specified point \(w\) travels length at least \(M\) by time \(T\), then for every \(0<u<M\) a line of speed at least \(u/T\) hits \(B(w,u)\). This holds whether the path stays inside \(B(w,u)\) or makes a first exit, since in either case its pre-exit length there is at least \(u\). Put \(h=T^{1/a}\) and consider \(u_i=2^i h\), \(i=0,\ldots,m\), all strictly below \(M\). A fastest road in the first ball can meet the subsequent speed thresholds up to some last index, at which point we choose a new faster road in the next ball. Iterating gives consecutive blocks \([i_j,i_{j+1}-1]\), with \(i_0=0\) and \(i_{\rm last+1}=m+1\), and distinct witnesses. For a fixed list of block starts, the Poisson factorial moment bounds its probability by the product of the road intensity bounds
\[
 C u_{i_j}^{d-1} (u_{i_{j+1}-1}/T)^{-g}
       = C'\,2^{-i_j(\gamma-d)}\,2^{-g(i_{j+1}-i_j)} .
\]
Summing over all subsets of additional starts gives at most
\(C'2^{-g(m+1)}\prod_{i\ge1}(1+C'2^{-i(\gamma-d)})\).
In particular, the probability of the necessary speed event, or of any such path, is at most
\[
                   C\min\{1,(h/M)^g\}.                     \tag{5}
\]
This derivation does not condition on the actual random travel time and remains valid in the remaining environment after deletion of a Palm road. No independence with a selected geodesic is required.

For a marked road and compact window, localize the bounds (2)–(3) to a deterministic integer constant \(J\). At each sufficiently small shell \(r\le |x-y|<2r\) let
\(T_r=Jr^a(1+\log(1/r))^{1/g}\), \(h=T_r^{1/a}\), and \(U=JT_r\).
For a route through \(z\in\ell\) we have \(M\le U\); the uniform local chord property applies for all small enough \(r\) on this compact. Then the off-\(\ell\) length is the sum of an initial and a terminal part. If \(M\ge4r\), (4) implies that at least one of these parts has length at least \(M/8\) and is traversed in time at most \(T_r\) using only the other roads (up to endpoints of zero length). For \(M\le C h\), bound the endpoint volume by \(C h^d r^d\). For \(M\in[m,2m)\), \(m=2^j C h\le U\), each endpoint is within \(2m\) of \(z\), the other within \(2r\), and one must satisfy the event in (5) for length \(m/8\). The choice of which endpoint is handled by a union bound. Under the Palm law of the road, integrate this necessary event over the deterministic endpoint domain. By (5) the expected shell upper bound per unit length on the reference line is at most
\[
 C r^{d-\beta}h^d
       \left(1+\sum_{j:\,2^j C h\le U}2^{j(d-g)}\right).      \tag{6}
\]
We apply (6) to the nonnegative majorant defined by the speed events themselves, not conditional on the localization or the chord event. The latter are used only to compare the actual pathwise integral with that majorant for all sufficiently small shells, with the finite random cutoff harmless by §1.

If \(g\ge d\), (6) is at most \(C r^{2d-\beta}\) times a fixed power of \(1+\log(1/r)\), including the log at equality \(g=d\). If \(g<d\), it is at most \(C r^{d-\beta} h^g U^{d-g}\), up to a constant and the same harmless logarithms, and the power of \(r\) is \(d+g+a(d-g)-\beta=\beta_*(d,\gamma)-\beta\). It follows by summation and Tonelli that the integrated majorant is finite on every compact piece of the fixed Palm road, for every deterministic \(J\) and \(\beta\) in (1). By Mecke the same probability-one property holds on every actual road. Use countably many integer compact windows and \(J\), and rational exponents with monotonicity on the short-distance part. The actual compact integrals are finite, proving (1).

## 4. The stronger tier conclusion in the plane

Kahn’s finite-path cover in [the proof of Theorem 6.1, PDF pp.29–32](https://arxiv.org/pdf/1503.03976#page=29) says that on a small ball every tier \(E(\infty,s)\) is contained in finitely many **interior subpaths** of sampled geodesics. To recall the argument, take concentric radii \(\rho,2\rho\) with \(3\rho<s\), and consider sampled routes visiting the open inner ball which contribute to the tier there. Their endpoints are outside the outer ball. The incoming crossing of the annulus before the first inner visit and the outgoing crossing after the last inner visit lie within the outer ball. The time between those two outer visits is bounded by the time diameter of the outer ball. Each crossing therefore uses length at least \(\rho/2\) on the finite union \(F\) of lines in that ball with speed at least \(\rho\) divided by twice the diameter. Products of the two fast portions have \(\mathcal H^1\otimes\mathcal H^1\) mass at least \(\rho^2/4\) in \(F\times F\). A maximal disjoint family of these pairs has bounded cardinality. Any other such route shares one incoming fast point and one outgoing fast point with some member of the family. By the uniqueness of both sampled routes (replacing the subroute between their two common points would otherwise give another geodesic), the route in the inner ball is contained in the corresponding representative’s subpath between its first and last inner visits. Those are interior times, not its endpoints. A finite cover by small balls gives this description in any fixed compact.

By Blanc–Curien–Kahn’s planar all-geodesic nonpause theorem, these finitely many closed interior subpaths have a strictly positive common minimum speed. Only finitely many roads of at least that speed meet the compact window. The road-by-road local integrability proved above thus gives \(\nu_\beta(E(\infty,s)\cap K)<\infty\) in (1). A countable exhaustion and monotonicity extend the conclusion to all \(s>0\). In higher dimensions, interior paths need not stay on finitely many roads; the statement here is only the sigma-finite and individual-road conclusions, not this stronger tier assertion.
