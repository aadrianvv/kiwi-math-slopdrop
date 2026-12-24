# The critical integrability exponent for SIRSN traffic is 3

D. Aldous, [*Scale-invariant random spatial networks*](https://emis.de/ft/43138#page=37), EJP **19** (2014), paper 15, §8.3, **Open Problem 5**, proposes that for every $2<\beta<4$ the road traffic measure induced by
$$
\psi(dx\,dy)=|x-y|^{-\beta}\,dx\,dy
$$
is sigma-finite and scales with exponent $\beta-5$. Here the points are in the plane and ordered. The [preprint, Open Problem 31](https://arxiv.org/pdf/1204.0817#page=49), allows the possibility of extra regularity assumptions. We address the published question under the SIRSN axioms of §2. There is a sharp change inside the proposed range.

Research draft. Proposed proofs, pending external review.

**Theorem.** For every SIRSN and $2<\beta\le3$, traffic restricted to each $E(\infty,r)$, $r>0$, is almost surely locally finite; the full traffic measure is sigma-finite and its pushforward under $z\mapsto cz$ has law $c^{\beta-5}$ times the original law. For every $3<\beta<4$, even simultaneously for all such $\beta$, there is a SIRSN with jointly measurable routes where the traffic density is infinite along a segment of positive length in $E(\infty,1)$, almost surely. Its traffic measure is not sigma-finite. The counterexample maintains finite expected unit-distance route length, not bounded stretch. With deterministic bounded stretch the full proposed range is valid.

We first describe the measure carefully, since the axioms use finite-dimensional distributions. Section 2 contains the integrability arguments including the endpoint $\beta=3$; §3 gives the counterexample.

## 1. Route integration and covariance

Write $E_r=E(\infty,r)$, the increasing union over Poisson sample intensities of route portions whose distances from both endpoint cities exceed $r$. It is a countable union of rectifiable sets. By the major-road intensity axiom and scaling its expected length in any window $B$ is $|B|p(1)/r$. Use length $\mathcal H^1$ with multiplicities removed, and denote length along a single simple route $\gamma$ by $\ell_\gamma$.

When the random route field $(x,y)\mapsto R(x,y)$ is jointly measurable, define the random measure $M$ on triples $(x,y,\gamma)$ by integrating $dx\,dy$ with the route mark $\gamma=R(x,y)$. Traffic in a set $B$ is
$$
\nu_\beta(B)=\int |x-y|^{-\beta}\,\ell_\gamma(B)\,M(dx\,dy\,d\gamma).
\tag{1}
$$
In particular on $E_r$ this has precisely the density in §8.3, by Tonelli. The arguments below use only the endpoint marginal, the joint similarity law with $E_r$ and the fact that almost all route length is supported on $\bigcup_{r>0} E_r$.

**An intrinsic interpretation under finite-dimensional distributions alone.** There is also a canonical random route-integration measure with the same properties without assuming a simultaneous sample function on the continuum. Here are the details. Use the independent space-time Poisson sample of Aldous §2 with its route marks, intensity $dx\,dt$ on the plane times $(0,\infty)$. For a strictly positive continuous probability density $w$ enumerate all its points in order of $t/w(x)$. The ordered locations $X_i$ are iid with density $w$, by the Poisson change of variables. Mark disjoint ordered pairs $(X_{2j-1},X_{2j})$ by their routes. The resulting sequence of triples is exchangeable by consistency of the laws given locations. Use de Finetti's theorem with directing probability $Q$. Routes here may be encoded by continuous curves in constant-speed parametrization, a standard Borel setting; length, evaluation and compact-image membership are measurable. For example length is a supremum over rational partitions and constant-speed evaluation is obtained from the successive segments using cumulative length. The endpoint marginal of $Q$ is $w(x)w(y)\,dx\,dy$ almost surely by the iid law of large numbers. Set
$$
M(dx\,dy\,d\gamma)=\frac{Q(dx\,dy\,d\gamma)}{w(x)w(y)}.
$$
It is locally finite in the endpoint coordinates and its mean is Lebesgue endpoint measure with the prescribed one-route mark law. With the jointly measurable field construction it agrees almost surely with the preceding definition by conditional iid sampling.

This $M$ does not depend, almost surely, on a change to any other fixed such density $w$. To see this, take a second independent space-time sample with all routes marked jointly across both clouds by the same finite-dimensional distributions. For a bounded test function $f$ supported on a bounded endpoint region, the two empirical integrals giving $M f$ in the two samples converge boundedly, as $1/w$ is bounded on compact sets. Their limiting cross moment equals either self second moment: in every cross term the two endpoint pairs are independent before marking, and after the density factors cancel the integral is
$$
\int \mathbb E\big[f(x,y,R(x,y))f(x',y',R(x',y'))\big]\,dx\,dy\,dx'\,dy'.
$$
The same holds for any two **distinct** pairs in one sample, and diagonal terms have vanishing weight. Thus the limits agree almost surely. Use a countable determining class and compare each proposed ordering of the first cloud to the same second cloud. This argument uses no independence assumption on route marks of disjoint pairs.

In particular the joint similarity law with the sampled roads holds. Under $(x,t)\mapsto(cx,t/c^2)$ use the transformed density $w_c(cx)=c^{-2}w(x)$ so that the ordering is unchanged. With all routes and endpoints dilated, $M$ becomes $c^4$ times its pushforward, $E_r$ becomes $c E_{r/c}$ at new radius $r$, and the transformed marked process has the original law. Translations work in the same way. Consequently (1) in the transformed realization assigns mass $c^{5-\beta}\nu_\beta(B)$ to $cB$, which gives the stated pushforward exponent.

**Support.** For a fixed $r>0$ and bounded window $B$, let $U_n$ be the union in $B$ of the first $n$ disjoint-pair sample routes trimmed at distance $r$ from both endpoints. These sets lie in $B\cap E_r$. The expected lengths added at each step are summable because $\mathbb E\mathcal H^1(B\cap E_r)<\infty$. Conditional on $Q$ and the first $n$ triples, the next triple has law $Q$. Thus the expected new length is the expectation of the $Q$-mean of the trimmed route length in $B\setminus U_n$. These nonnegative conditional integrals decrease to zero almost surely. It follows that for $M$-almost every triple the trimmed length in $B\setminus E_r$ is zero. Use all integer windows and positive dyadic $r$ simultaneously. Since endpoints have zero length, (1) is supported on $\bigcup_{m\in\mathbb Z}E_{2^m}$. For a non-field realization the corresponding traffic density on $E_r$ is the integral of $|x-y|^{-\beta}1_{\{z\in\gamma\}}$ against $M$. This interpretation concerns integrated traffic, not existence of a jointly measurable realization of an arbitrary route field.

## 2. Integrability

**Large separations.** In any fixed bounded window $B$, almost surely $E_R$ misses $B$ for all sufficiently large $R$. In fact, if an actual sampled route has a point in $E_R\cap B$ from its trimmed portion, for $R>2$ it contributes at least unit length to $E_{R/2}$ in the unit enlargement of $B$: follow it for one unit of arclength. Simplicity and the endpoint distance bounds give the assertion. Thus the probability of a hit is $O_B(1/R)$ and we can use dyadic $R$. By the support assertion, for almost every triple contributing positive length to $B$ at least one endpoint must lie in the $R$-enlargement of $B$ for some common, almost surely finite $R$. For each $r>0$ every such route contributes at most $\mathcal H^1(B\cap E_r)$ length on $B\cap E_r$, by simplicity. This bound is finite almost surely. The endpoint measure of pairs with one endpoint in a fixed bounded enlargement, separation at least 1, and weight $|x-y|^{-\beta}$ is finite exactly when $\beta>2$. This proves the required large-distance bound, allowing the enlargement to be random by taking integer choices.

**Small separations below the critical exponent.** Let $D_1$ be unit-separation route length. In a bounded window, the expected traffic from separations in $[a,b)$ with $0<a<b$ is
$$
|B|\,2\pi\,\mathbb E D_1\int_a^b s^{2-\beta}\,ds .
\tag{2}
$$
Indeed, the one-route mark law is stationary and isotropic, and integration over all translations of the route length contributed to $B$ gives $|B|$ times the total route length, of mean $s\mathbb E D_1$. This proves the bound as $a\downarrow0$ for $\beta<3$.

**The endpoint $\beta=3$.** Let $F_m=E_{2^m}\setminus E_{2^{m+1}}$ for $m\in\mathbb Z$. Let $\nu^{(j)}$ be the traffic in (1) at $\beta=3$ from separations in $[2^j,2^{j+1})$. For a unit-area window $B$, joint covariance and stationarity imply
$$
\mathbb E\,\nu^{(j)}(B\cap F_m)
=\mathbb E\,\nu^{(0)}(B\cap F_{m-j}).
\tag{3}
$$
Indeed, dilation by $2^j$ changes both indices by $j$ and multiplies mass by $2^{(5-3)j}$, precisely the change in area. Expectations of each shell are finite by (2). For each fixed $m$, sum (3) over every integer $j$. The rank bands on the right are disjoint, so
$$
\mathbb E\,\nu_3(B\cap F_m)\le 2\pi \mathbb E D_1\log 2 .
$$
Each band has almost surely finite traffic in bounded windows. By the large-radius avoidance proved above, $B\cap E_r$ is contained almost surely in only finitely many of the bands for each $r>0$. This gives local finiteness at the critical exponent even though (2) alone is logarithmically divergent.

The assertions hold simultaneously for all positive $r$ by monotonicity and a countable exhaustion. Together with the support property this gives sigma-finiteness.

**Under bounded stretch.** If the stretch is bounded by $C$, all points of a route of separation $s$ lie within $Cs$ of its source. We record a direct additional argument for $3<\beta<4$. The probability that $E_r$ meets a disk of radius $d<r/4$ at a fixed location is $O(d/r)$: such a hit supplies length at least $d$ in the doubled disk on $E_{r/2}$. To apply this to integrated sources one must not assume independence of a sampled route and the roads. Instead note that for a separation shell $s\in[d,2d]$ a contribution to $B\cap E_r$ requires the source to be in the $2Cd$-neighborhood of $E_r$ in the $2Cd$-enlargement of $B$. The expected area of these sources is $O_{B,C}(d/r)$ for all sufficiently small $d$. For each such source the weighted endpoint mass in the shell is $O_\beta(d^{2-\beta})$ and each route contributes at most $2Cd$. The endpoint marginal of $M$ is Lebesgue, hence expected traffic is $O_{B,C,\beta}(d^{4-\beta}/r)$, dyadically summable. This proves the stated sufficient condition.

## 3. A compatible long-route exception that destroys sigma-finiteness

Use the paired-tree hierarchy and the two lifts of each ordinary endpoint in [the construction for Open Problem 7](PROOF.md), §§1–2. In particular this uses the finite triangle geometry of [Bikeev–Kupavskii–Turevskii](https://arxiv.org/pdf/2508.16875#page=5). For any pair we may choose **either** tree as a symmetric function of the pair and the hierarchy. Pairwise route compatibility still holds: same-color paths agree between any two meetings by tree uniqueness, and opposite-color paths can only meet at shared endpoints. The anchor estimates and closed-submesh argument in (1), (3)–(4) of that construction did not use the pair selection rule. Thus the finite sampled length intensity and $p(1)<\infty$ hold uniformly for all such selections. We need to verify finite mean route length for the new selection.

Use the finest common triangle $T$ of the two cities. Write $C$ for its right vertex and $M$ for the midpoint of the opposite side. Call the color of $CM$ the median color, and the other the leg color. Write $m=|CM|$, and inside the triangle use coordinates
$$
C=(0,0),\qquad M=(m,0),\qquad A=(m,m),\qquad B=(m,-m).
$$
The pair lies on opposite sides of the median. Let $d$ be the pair distance and $v$ the longitudinal coordinate of its midpoint. Put $b_j=1/(64j^2)$. Normally take the median color as in the other construction. Instead take the **leg color** when for some integer $j\ge12$,
$$
2^{-j-1}<d/m\le2^{-j},\qquad
3/4<v/m<3/4+b_j .
\tag{4}
$$
This criterion is symmetric, measurable and similarity equivariant. It gives jointly measurable routes as in that construction; on the null exceptions involving mesh endpoints one may use the direct segment. The finite-dimensional distributions and Lebesgue endpoint integrals are unaffected.

For a fixed pair at distance $d$, conditional on scale and rotation there are at most three possible levels for each index $j$ in (4), because sizes change by the factor $\sqrt 2$. At any such level the probability over the uniform mesh shift is at most $C b_jd/m$: the midpoint must be within transverse distance $d$ of the median, in the specified longitudinal interval of length $b_jm$. This tests area at most $2b_jmd$ per triangle of area $m^2$. Both anchors in the common triangle are the same in the chosen color, so the exceptional length is at most $C m$. The expected contribution of (4) is at most $Cd\sum_{j\ge12} b_j<\infty$. Normally the length is $O(d)$ by the uniform estimate in §3 of [the other construction](PROOF.md). The mean is strictly greater than $d$ by the random direction argument there. All SIRSN conditions are therefore satisfied.

Now fix any triangle with $m>10$. Consider $P=(m/2,m/2)$ and $N=(m/2,0)$. In the subdivision on the upper side of the median, the child $CAM$ is split by $MP$, and then $CMP$ by $PN$. The triangle $PMN$ has leg-color boundary along $PM$ (its hypotenuse), with $P$ included and $M$ excluded. In particular the leg-color path from a point inside $PMN$ to $C$ contains the full segment $PC$. Indeed, it can first be joined to the midpoint of $PM$ inside this subtriangle by its lift, then along $MP$ to $P$ and along $PC$ to $C$. The part in the subtriangle is disjoint from $PC$ except possibly at $P$, so the simple tree arc retains all of $PC$. The reflected lower-side path similarly reaches $C$ via the other leg. Their upper and lower portions can only meet at $C$ because the median, apart from $C$, has the other color. Hence a leg-color pair from these two subtriangles routes through $PC$.

For every sufficiently large $j$ set $t=2^{-j}m$ and consider ordered pairs $x=(x_1,x_2),y=(y_1,y_2)$ with
$$
\begin{gathered}
 3/4+b_j/4<x_1/m<3/4+b_j/2,\qquad
 |y_1-x_1|<t/10,\\
 t/4<x_2<3t/10,\qquad -3t/10<y_2<-t/4 .
\end{gathered}
$$
As $2^{-j}=o(b_j)$, these lie in the two indicated subtriangles, have finest common triangle $T$, and satisfy (4) with $t/2<d<t$. Both endpoints have distance greater than $m/3>1$ from all of $PC$ by the displayed coordinates. Their four-dimensional volume is at least $c b_j m t^3$. The countably dense Poisson sample used to define $E_1$ realizes such pairs since these are nonempty open conditions and all its cities are ordinary almost surely. Thus $PC\subset E_1$.

At **each** point of $PC$ the traffic density from this shell is at least
$$
c b_j m\,t^{3-\beta}.
$$
The shells are disjoint in distance. For $\beta>3$ the displayed bound tends to infinity. Consequently every positive-length measurable subset of $PC$ has infinite traffic, so no countable cover by finite-traffic sets exists. Such triangles occur at arbitrarily large levels of every realization. This disproves the proposed universal range and, with §2, identifies the exact valid part of $2<\beta<4$.

