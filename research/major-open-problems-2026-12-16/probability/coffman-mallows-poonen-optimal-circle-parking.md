# Optimal voluntary rejection in the Coffman–Mallows–Poonen circle model

Research manuscript, 18 December 2026. Internally proof-checked, not externally refereed. This answers the voluntary-refusal question in §4 of [Coffman, Mallows and Poonen, *Parking Arcs on the Circle with Applications to One-Dimensional Communication Networks*, Ann. Appl. Probab. 4 (1994), 1098–1111](https://doi.org/10.1214/aoap/1177004905), [printed p.1110](https://scispace.com/pdf/parking-arcs-on-the-circle-with-applications-to-one-6worfuv0su.pdf#page=13). They ask for the optimal strategy when feasible requests may be refused, and how its accepted number compares to their process without voluntary refusals. We maximize the expected count for a known deterministic number of requests, the criterion at the start of their §4. This does not address the later problem in that paragraph where the system forgets the reserved arcs.

Requests are ordered pairs of independent uniform points on the unit circle, independent across requests. At each arrival the system may irrevocably reject or reserve either of the two arcs between the endpoints, provided it does not overlap any previously reserved arc. Endpoint ties have probability zero. Write \(C_n\) for the highest expected acceptance count in \(n\) requests with no future information. We give its exact optimal finite-horizon policy and prove
\[
C_n=\kappa\sqrt n+O(\sqrt{\log n}),\qquad 0<\kappa<\infty,
\]
with a one-dimensional value function specifying \(\kappa\) to arbitrarily small certified error. In contrast, [the original theorem, p.1098](https://scispace.com/pdf/parking-arcs-on-the-circle-with-applications-to-one-6worfuv0su.pdf#page=1) gives \(C_n^{\rm no\ refusal}\sim 0.98487\ldots\, n^{(\sqrt{17}-3)/4}\) when forced to accept feasible requests (and using the shorter first arc). Thus optimizing voluntary rejection changes the power of \(n\).

The closest subsequent analyses found were [Baryshnikov–Gnedin (2001)](https://doi.org/10.1214/aoap/1015345351) and [Coffman–Flatto–Jelenković–Poonen](https://www.ee.columbia.edu/~predrag/mypub/packingAlgorithmica.pdf), which analyze packing when admissible requests are accepted rather than optimizing rejection. The [Coffman–Flatto–Weber optimal selection problem](https://www.statslab.cam.ac.uk/~rrw1/publications/Coffman%20-%20Flatto-%20Weber%201987%20Optimal%20selection%20of%20stochastic%20intervals%20under%20a%20sum%20constraint.pdf) constrains the sum of lengths rather than geometric disjointness. Searches by the original question, title, author citations and stochastic online interval packing did not locate the result below.

## 1. Exact optimal policy for every finite horizon

Let \(H_j(l)\) be the value of one available interval of length \(l\in[0,1]\) with \(j\) future requests, each using the original uniform circle law. All other space is regarded as unavailable for this one-gap problem. Put \(H_0=0\). Then
\[
H_{j+1}(l)=H_j(l)+2\int_{\substack{a,b\ge0\\a+b\le l}}
       [1+H_j(a)+H_j(b)-H_j(l)]_+\,da\,db. \tag{1}
\]
Indeed the value in a finite family of nonempty available gaps is the sum of their \(H_j\)'s. This holds for \(j=0\). Given it for \(j\), a new offer can lie wholly in at most one gap, and accepting a feasible interval there changes the value from rejecting by \(1+H_j(a)+H_j(b)-H_j(l)\), where \(a,b\) are its left and right surviving gaps. Contributions in other gaps cancel. The unordered endpoints have joint density two in ordered spatial coordinates, and the change of variables to \(a,b\) has absolute Jacobian one. Thus (1) and the additive induction follow, without any claim of independent counts across gaps at fixed \(j\).

Whenever there is a nonempty set of already parked arcs, each feasible new request has just one admissible direction, since a competing direction would cover a parked arc. Accept it with \(j\) further requests exactly when the bracket in (1) is nonnegative, breaking ties arbitrarily. If the circle is still empty, use
\[
C_0=0,\qquad
C_{j+1}=C_j+2\int_0^{1/2}[1+H_j(1-s)-C_j]_+\,ds. \tag{2}
\]
The shorter available arc has length \(s\) of density two on \([0,1/2]\). On choosing to accept it leaves the larger possible free gap, and \(H_j\) is nondecreasing: when the initial gap is enlarged one can always use the old subinterval and ignore other proposals. Thus accept the shorter arc if the bracket in (2) is nonnegative, otherwise refuse. Finite backward induction makes these measurable deterministic rules optimal, including against randomized/history-dependent rules.

## 2. A Poisson value function and its spatial slope

On a line interval \([0,L]\) let offers \((t,x,y)\), \(0<x<y<L\), have rate measure \(2\,dt\,dx\,dy\) and start with no reserved intervals. Let \(W(t,L)\) be the optimal expected count when the time available is \(t\). Let \(v(L)=W(1,L)\). Then
\[
v(L)+v(M)\le v(L+M)\le v(L)+v(M)+1. \tag{3}
\]
For the lower bound reject offers crossing \(L\) and run nearly optimal policies separately on each side. For the upper bound consider any global policy, counting its acceptances wholly within either side and the acceptances crossing the cut. The latter count is at most one. For each side, a policy with access only to the side's input can simulate the whole policy using private independent Poisson streams for the other marks, revealed to the simulated policy at their proper times. This is valid since the sets of offer marks wholly inside that side and outside it are deterministic disjoint restrictions of the Poisson process. Instance by instance accept locally exactly the simulated policy's acceptances wholly inside the side. Those intervals are feasible after dropping all others, and the expected number is at most its standalone value. This proves the upper bound without using unjustified independence of the *decisions*.

For \(L\ge1\), \(v(L)\le3L\), since there are at most \(L\) accepted intervals of length greater than one and the mean total number of offers of length at most one is at most \(2L\). For \(0<L<1\), \(v(L)\le L^2\) by the mean total number of offers. Also \(v(1)\ge1-e^{-1}\) by accepting just the first offer, if any. For each \(s>0\), superadditivity gives \(v(L)\ge\lfloor L/s\rfloor v(s)\), so
\[
\kappa:=\lim_{L\to\infty}\frac{v(L)}L=\sup_{L>0}\frac{v(L)}L\in[1-e^{-1},3].
\]
The upper bound in (3) iterated at \(ks\) gives the companion formula and absolute enclosure
\[
 \kappa=\inf_{L>0}\frac{v(L)+1}{L},\qquad
                 \kappa L-1\le v(L)\le\kappa L. \tag{4}
\]

### Exact evaluation of \(v\)

There is a continuous value \(W\), uniquely specified on each bounded \(t,L\) rectangle by \(W(0,l)=0\) and
\[
\partial_t W(t,l)=2\int_{a+b\le l}
       [1+W(t,a)+W(t,b)-W(t,l)]_+\,da\,db,\quad a,b\ge0. \tag{5}
\]
To see this without taking formal differentiability of an optimal value on faith, fix a maximal length \(B>0\). The right-hand side is an operator \(\mathcal A\) on \(C([0,B])\) with Lipschitz constant \(3B^2\) in supremum norm. Its ODE with zero initial data has a unique \(C^1\) solution. For a packing state with free gaps \(\{l_i\}\), use the candidate potential \(\sum_i W(t,l_i)\) at remaining time \(t\). At an offer only its own gap can change; the time derivative with \(t\) decreasing compensates the supremum instantaneous expected increase in potential plus accepted reward, by (5). This gives a supermartingale for any policy and a martingale for the exact bracket-sign policy, by the compensated Poisson formula. On bounded time horizons the number of gaps is dominated by one plus the Poisson count, and the candidate and its derivative are bounded per gap; all expectations in verification are integrable. At terminal time the potential vanishes. This identifies the solution with the value and proves the claimed regularity. Spatial/time scaling of the pair intensity gives \(W(t,l)=v(\sqrt t\,l)\); equivalently, \(v(0)=0\) and for \(z>0\)
\[
\frac z2 v'(z)=2\int_{a+b\le z}[1+v(a)+v(b)-v(z)]_+\,da\,db,\quad a,b\ge0. \tag{6}
\]
The derivative exists by fixing \(l=1\) in (5).

Equations (4)–(5) give certified computation, without interpreting a numerical ODE as a proof. For fixed \(B\), Picard iteration \(W^{(0)}=0\), \(W^{(j+1)}(t)=\int_0^t\mathcal A(W^{(j)}(s))\,ds\) on \(t\in[0,1]\) has tail after \(J\) iterations bounded in supremum norm by \(\sum_{j\ge J}B^2(3B^2)^j/(j+1)!\). Each finite iterate can be integrated with explicit Riemann errors: the supremum norm is bounded recursively by \(\|\mathcal A(g)\|\le B^2(1+3\|g\|)\), and for a spatially Lipschitz input the output has spatial Lipschitz constant at most \(2B(1+3\|g\|)+B^2\operatorname{Lip}(g)\), by comparing nested triangles. Time Lipschitz bounds follow by the uniform integrand bound. Alternatively, one can truncate after the first \(M\) offers at expected cost at most \(E[N1_{\{N>M\}}]\) for \(N\sim{\rm Poi}(B^2)\), then discretize endpoints and integrate the finite-state, finite-arrival recursion. In the Picard route, an enclosure of \(v(B)\) of width \(\eta\) gives an enclosure of \(\kappa\) of width \((1+\eta)/B\) by (4).

## 3. Circle boundary and deterministic number of offers

Let \(P(\lambda)\) be the circular value when time available is one and requests occur at Poisson rate \(\lambda\), with future times and total count **not** revealed. Cut the circle at a deterministic point. Refusing all arcs containing the cut yields the line problem; rescaling lengths by \(\sqrt\lambda\) gives its value \(v(\sqrt\lambda)\). Conversely simulate any circular policy and physically omit its acceptances covering the cut. The other accepted arcs project to admissible line intervals, and at most one acceptance was omitted. Simulating uses the same endpoints and time history in both problems (and can keep omitted acceptances in the virtual state). Hence
\[
 v(\sqrt\lambda)\le P(\lambda)\le v(\sqrt\lambda)+1,\qquad
                     |P(\lambda)-\kappa\sqrt\lambda|\le1 . \tag{7}
\]
This argument uses both circle directions, not a rule which exogenously picks which of the two arcs requests can occupy.

For \(K\sim{\rm Poi}(\lambda)\), the two legal comparisons are
\[
 P(\lambda)\le C_n+E(K-n)_+,\qquad C_n\le P(\lambda)+E(n-K)_+. \tag{8}
\]
For the first, draw \(K\) and the sorted uniform time vector independently of the \(n\) actual endpoint pairs, then simulate the chosen Poisson policy with these times on the first \(\min(K,n)\) offers. Do not expose future times or \(K\) to the simulated policy. Ignoring surplus arrivals loses at most \((K-n)_+\) versus its full simulation with independent extra endpoint pairs. For the second, run the exact \(n\)-offer rule on the first \(\min(K,n)\) Poisson offers, ignoring times; it loses at most \((n-K)_+\) against its full run with independent endpoint pairs appended. These comparisons use no anticipation of future endpoint marks.

Take \(\lambda_\pm=n\pm 5\sqrt{n\log n}\) for all sufficiently large \(n\). Chernoff and Cauchy–Schwarz give \(E(K_--n)_+ + E(n-K_+)_+=o(1)\). Apply the two sides of (8) at \(\lambda_-,\lambda_+\), respectively, and use (7) and \(\sqrt{\lambda_\pm}=\sqrt n+O(\sqrt{\log n})\). This proves the asserted exact leading coefficient and the growth comparison. \(\square\)
