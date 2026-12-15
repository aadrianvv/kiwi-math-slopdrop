# The smallest Poisson–Voronoi cells: volume, shape and a marked Poisson limit

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r472.md). This is not peer review or formal verification.

Research manuscript, 14 December 2026. A complete argument is given below; it has not been independently refereed. See [source and scope notes](../../../review/reports/r472.md#5-prior-work).

## 1. Result and scope

Let $X$ be a unit intensity Poisson process on $\mathbb R^d$, $d\ge2$ fixed,
and let $C_X(x)$ be the entire Euclidean Voronoi cell of $x\in X$,
not its intersection with the observation window. Write $C=C_{X\cup\{0\}}(0)$
for the typical (nucleus Palm) cell, $V=|C|$ for its volume, $N$ for
its number of facets, and $m=d+1$. Set
$$
 g(v)=
 \begin{cases}
 v&d=2,\\
 v\log(e/v)&d=3,\\
 v^{2/(d-1)}&d\ge4
 \end{cases}
 \qquad(0<v\le1).
$$
For nonzero sites $z_i$ put
$$
 K(z_1,\ldots,z_k)=\{p:2p\cdot z_i\le |z_i|^2,\ 1\le i\le k\}.
$$
Define a measure on convex bodies containing the origin in their interiors
(with the Hausdorff Borel structure) by
$$
 \mu(B)=\frac{1}{m!}\int_{(\mathbb R^d)^m}
 {\bf1}\{K(z)\text{ bounded},\ K(z)\in B\}\,dz.
$$
It is supported on simplices. Write $c_d=\mu\{K:|K|\le1\}$.

**Theorem.** The constant $c_d$ is finite and strictly positive. In fact,
$$
 c_d=\frac{2^{dm+1}(d!)^m\pi^{(d-1)m/2}\Gamma(m/2)}
 {(dm)!\,m!\,\Gamma(m)}
 \prod_{j=2}^{m}\frac{\Gamma((j+m)/2)}{\Gamma(j/2)} ,
 \qquad c_2=\frac{8\pi^2}{45}.                                      \tag{1}
$$

1. As $v\downarrow0$,
$$
 \Pr(V\le v)=c_d v^m(1+O(g(v))),\qquad
 f_V(v)=mc_d v^{m-1}(1+O(g(v))),
 \qquad \mathbb E[N;V\le v,N>m]=O(v^m g(v)).                        \tag{2}
$$
Here $f_V$ is a continuous density on $(0,\infty)$. More precisely the
finite measures $v^{-m}\Pr(v^{-1/d} C\in\cdot,\ V\le v)$ converge to
$\mu$ restricted to $|K|\le1$ in total variation, with error $O(g(v))$.

2. Let $W$ be bounded Borel of volume one, $W_\rho=\rho^{1/d}W$ and
$b=\rho^{-1/m}$. On any fixed volume range $0<|K|\le L<\infty$ the
random point measure
$$
 \sum_{x\in X\cap W_\rho}
 \delta_{(\rho^{-1/d}x,\ b^{-1/d}(C_X(x)-x))}
                                                                        \tag{3}
$$
restricted to that range converges **in total variation** to the Poisson
process of intensity $du\,\mu(dK)$ on $W$ times that range. The error is
$O_{d,L}(g(b))$. This statement keeps the centered cells themselves,
including their orientations. In particular the volume coordinate has
intensity $mc_d s^{m-1}\,ds$; the mark $K/|K|^{1/d}$ has a common
probability law independent of volume. These claims follow from
$\mu(aB)=a^{dm}\mu(B)$, by the dilation $z_i\mapsto a z_i$.

3. If $A_\rho$ is the minimum volume over nuclei in $W_\rho$ (infinity
for an empty window), then, for each fixed $t\ge0$,
$$
 \Pr\{(c_d\rho)^{1/m} A_\rho\ge t\}
       = e^{-t^m}+O_{d,t}(g(b)).                                     \tag{4}
$$
With probability tending to one the minimum is attained by a simplex.
Indeed the probability of a minimum exceeding $Lb$ tends to
$e^{-c_d L^m}$, and on the complementary range nonsimplex marks disappear
by part 2; now let $L$ increase. All cell volumes in the process are
almost surely distinct (§7).

For $d=2$, $W=[0,1]^2$, this gives both parts of
[N. Chenavier, 2013 thesis, §4.1, Conjecture 1](https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf#page=113),
reading the limit as $\rho\to\infty$ at fixed $t$, as specified in the
definition and surrounding text. His $I_3=6c_2=16\pi^2/15$; Proposition
4.1.1 there already proves finiteness and the triangular Palm contribution.
Section 6 proves the local pair estimate asked for in Question 2.
Neither part of the conjecture requires interchanging an unweighted
series of all facet integrals.

The results concern **cell volume**. [Calka–Chenavier](https://arxiv.org/abs/1304.0170)
prove the simplex conclusion for minimum circumradius.
[Chenavier, §§3–4](https://arxiv.org/pdf/1310.5675#page=5) treats planar
Delaunay areas and, on the Voronoi side, flower volumes and farthest
neighbors. The flower volume of a thin cell can be much larger than its
own volume. [Shi–Xia, Proposition 5 and Remark 4](https://arxiv.org/pdf/2607.20680#page=21)
give a density limit under an inverse-volume integrability and a higher-facet
summability assumption. Our proof of (2) uses neither assumption as input.
The configuration and flower representations are standard. The candidate-process comparison in §5 is a direct insertion argument in the spirit of [Decreusefond–Schulte–Thäle](https://arxiv.org/abs/1406.5484); the geometric overlap estimate and the approximation of actual cells by candidate tuples are separate steps.

## 2. Controlling long thin cells

List other sites around a fixed nucleus at $0$ by nondecreasing distances
$r_1,\ldots,r_m,\ldots$; they need **not** be facet neighbors. Let $D$
be the cell and $h=\sup_{p\in D}|p|$. For a bounded cell,
$$
 2^d d!\,|D|\ \ge\
 \max(r_m,h)\prod_{i=2}^{d}r_i .                                    \tag{5}
$$
To see this, choose mutually orthogonal unit vectors backwards,
$e_d,e_{d-1},\ldots,e_1$. In the $k$-dimensional orthogonal complement of
those already chosen, choose $e_k$ with nonpositive dot products against
the first $k$ sites. One can be perpendicular to the first $k-1$ and choose
the sign for the last. Then $(r_{k+1}/2)e_k\in D$, since every remaining
site has distance at least $r_{k+1}$. The simplex spanned by these points
and zero gives the first bound. Starting instead with a point of norm $h$
in $D$ and taking $k=d-1,\ldots,1$ gives the other bound, even with a
factor two to spare.

Hereafter measure lengths in units for which the small-volume cutoff is
one. For the nearest $m$ sites, set
$$
 t_i=r_i^d,\quad \alpha=\frac1{d-1},\quad
 M=\frac{(2^d d!)^d}{t_2\cdots t_d}.
$$
Thus $t_m\le M$ and $h^d\le M$ on $|D|\le1$.
One further necessary test improves the rates. Write $U$ for the matrix
whose rows are the unit directions of the first $d$ sites, and $\sigma$
for its smallest singular value. If $\sigma>0$, the unit vector
$-U^{-1}{\bf1}/|U^{-1}{\bf1}|$ has all row products at most
$-\sigma/\sqrt d$. The spherical cap of chord radius $\sigma/(2\sqrt d)$
about it, extended radially to distance $r_m/2$, lies in $D$. Its volume
is at least $c\,t_m\sigma^{d-1}$, since $\sigma\le1$ and the cap has
surface measure at least a constant times its radius to power $d-1$.
Consequently
$$
 \sigma\le C_d t_m^{-\alpha}\quad\text{on } |D|\le1.                 \tag{6}
$$
For independent uniform directions, $\Pr(\sigma\le s)\le C_d s$:
take a unit left singular vector, choose a coordinate of modulus at least
$1/\sqrt d$, and deduce that the corresponding row has distance at most
$\sqrt d\,s$ from the span of the other rows. Conditional on the others
the spherical belt has probability $O_d(s)$, and there are $d$ choices.

Let $\nu$ be Lebesgue measure on the $m$ sites restricted to ordered
radii and the two tests $t_m\le M$, (6), with a fixed large enough
constant in (6). It majorizes the possibilities for the first $m$ sites
**even if there are arbitrarily many additional sites beyond them**.
In polar coordinates each site has volume element a constant times
$dt_i$ times uniform angular probability. We record the key estimates
$$
 \nu(\text{all})<\infty,\qquad
 \int\min(1,vM)\,d\nu=O_d(g(v)).                                    \tag{7}
$$
In detail, integrating out $t_1$ gives $t_2$ and integrating $t_m$ and
the directions costs at most
$$
 C_d\int_0^M\min(1,t^{-\alpha})\,dt.
$$
Even replacing this by $C_d M$, the mass on $M>T\ge1$ is at most
$$
 C_d\int_{\substack{0<t_2\le\cdots\le t_d\\t_2\cdots t_d<(2^d d!)^d/T}}
             t_2 M\,dt_2\cdots dt_d
 \ \le\ C'_d T^{-\alpha}.                                           \tag{8}
$$
Indeed in $u_i=\log t_i$ the integrand including differentials becomes
a constant times $e^{u_2}du_2\cdots du_d$. With gaps
$w_j=u_{j+1}-u_j\ge0$, the upper bound on $(d-1)u_2$ is
$\log((2^d d!)^d/T)-\sum_{j=2}^{d-1}(d-j)w_j$, giving convergent
exponential integrals. On $M\le1$ all radii are at most one.
Restoring (6) improves the tail in (8) by a factor $O(T^{-\alpha})$
for $d\ge3$ and $O(\log(eT)/T)$ for $d=2$, by comparing the last
one-dimensional integral with $M$. Integration up to $1/v$ now gives
(7), including the logarithm in dimension three. In particular these
are uniform bounds on long cells, not an assertion that small volume
forces a small radius on every configuration.

## 3. The Palm estimate and its density

Under the dilation $v^{-1/d}$ about the nucleus the remaining process has
intensity $v$. In such scaled coordinates denote its origin cell by
$D$. Standard Poisson insertion (the multivariate Mecke identity) will
be used below: summing over ordered distinct points is equivalent to
inserting their locations into an independent process and integrating
with the product intensity. Cells are almost surely bounded with finitely
many facets. In fact for any $a>0$
$$
 \Pr(h(D)\ge a)\le C_d e^{-c v a^d}.                                 \tag{9}
$$
A ray reaching distance $a$ yields an empty open ball of radius $a$
centered at $a$ times its direction. A fixed finite $1/4$-net of
directions gives a ball of radius $a/2$ inside it, proving (9).
All facet sites are within $2h(D)$ and general position holds almost
surely by absolute continuity.

First bound **all** higher facet counts together. On $|D|\le1,\ N>m$
the number of active sites beyond the first $m$ is at least
$N-m\ge N/(m+1)$. Insert the first $m$ in radial order and one extra
active site $y$, then drop the absence condition on the other points.
The first $m$ must satisfy the tests defining $\nu$, and
$|y|\le2M^{1/d}$. Activity requires a cell point at distance at least
$|y|/2$, hence also in the larger cell formed after deleting all inserted
sites. By (9),
$$
 \begin{aligned}
 \mathbb E[N; |D|\le1,N>m]
 &\le C v^{m+1}\int d\nu
       \int_{|y|\le2M^{1/d}} e^{-c v |y|^d}\,dy\\
 &\le C' v^m\int\min(1,vM)\,d\nu=O(v^m g(v)).                       \tag{10}
 \end{aligned}
$$
Here and below constants may change with $d$. This bound does not
assume that the extra site is independent of the cell.

For $k\ge m$ let $G_k$ consist of the $k$-tuples generating a bounded
$K=K(z)$ of volume at most one with all $k$ facets effective. Define
$F(K)=|\bigcup_{p\in K} B^\circ(p,|p|)|$. Another site cuts $K$ precisely
when it is in this open flower. Thus
$$
 P_k(v):=\Pr(V\le v,N=k)
    =\frac{v^k}{k!}\int_{G_k}e^{-v F(K)}\,dz .                       \tag{11}
$$
Indeed insert the unordered active sites and forbid any other site from
cutting their intersection. The same formula permits arbitrary measurable
restrictions on the scaled cell. For $k=m$ the integration measure after
ordering is bounded by $\nu$, and $F(K)\le C h(K)^d\le C M$.
Ignoring the exponential therefore costs only $O(v^m g(v))$ by (7).
This proves the measure convergence and the first and third assertions of
(2). Positivity follows by perturbing sites giving a regular simplex of
volume less than one.

To obtain the density one must not just differentiate a leading
equivalence. For each fixed $k$, differentiation of (11) on compact
subintervals of $v>0$ is justified by (11) at half the lower endpoint,
absorbing the extra factor $F(K)$ into the exponential. In particular
$$
 0\le P'_k(v)\le kP_k(v)/v.
$$
The first inequality follows from the event defining $P_k$, in original
units. The differentiated series converges locally uniformly since
$\mathbb E N<\infty$: for instance (9) at intensity one and the Poisson
count within radius $2a$ with $a^d$ a sufficiently small multiple of $k$
give an exponential tail in $k$. The derivative sum for $k>m$ is bounded
by (10) divided by $v$. For $k=m$ the differentiated integrand, after
taking out $v^{m-1}$, differs from $m$ by at most $C\min(1,vM)$, by
the bound on $F(K)$. This proves the rest of (2).

## 4. Evaluation of the simplex integral

Write $z_i=2a_i u_i$, $a_i>0$, $|u_i|=1$, and $\Delta_i$ for the absolute
determinant of the $d$ directions other than $u_i$. Except on a null set
all these determinants are positive. Boundedness is equivalent to the
directions positively spanning $\mathbb R^d$; then their unique dependence
up to scaling has coefficients $\Delta_i$. If $H=\sum_i\Delta_i a_i$,
$$
 |K|=\frac{H^d}{d!\prod_i\Delta_i}.
$$
In fact the first $d$ slacks $q_i=a_i-u_i\cdot p$ have Jacobian
$\Delta_m$ and range over $q_i\ge0,\ \sum_{i=1}^d\Delta_i q_i\le H$.
Using $dz_i=2^d a_i^{d-1}da_i\,dS(u_i)$ with ordinary surface measure,
the radial Dirichlet integral on $H\le(d!\prod_i\Delta_i)^{1/d}$ gives
$$
 c_d=\frac{2^{dm}(d!)^m\Gamma(d)^m}{m!\,(dm)!}
 \int_{\text{positive span}}\prod_i\Delta_i\ \prod_i dS(u_i).        \tag{12}
$$
The signs of independent directions can be chosen independently;
exactly two of $2^m$ sign choices give positive span, and absolute minors
are invariant. Hence the angular integral is $2^{-d}|S^{d-1}|^m$ times
the unrestricted expectation of the product for uniform directions.

To evaluate that expectation take a $d$ by $m$ standard independent
Gaussian matrix $G$. Its vector of signed maximal minors has norm
$\det(GG^\top)^{1/2}$ by Cauchy–Binet; its direction is uniform on
$S^{m-1}$ independent of the norm by right rotation invariance.
The expected product of the absolute coordinates of that direction is
$\Gamma(m/2)/(\pi^{m/2}\Gamma(m))$, by the Dirichlet law of its squared
coordinates. Row Gram–Schmidt gives independent squared residual lengths
$\chi^2_j$, $j=m,m-1,\ldots,2$: conditionally on the previous rows the
distribution is that of a standard Gaussian projected on a $j$-space.
Therefore
$$
 \mathbb E[\det(GG^\top)^{m/2}]
    =2^{dm/2}\prod_{j=2}^{m}\frac{\Gamma((j+m)/2)}{\Gamma(j/2)} .
$$
On normalizing the independent columns, the product of absolute minors
loses the factor given by each column length to power $d$. Those lengths
are independent of directions with $d$-th moment
$2^{d/2}\Gamma(d)/\Gamma(d/2)$. Dividing out their moments and using
$|S^{d-1}|=2\pi^{d/2}/\Gamma(d/2)$ in (12) gives (1).

## 5. From typical small cells to the marked process

We prove part 2 first at cutoff $L=1$, writing $v=b$, so
$\rho v^m=1$. All estimates below also apply to any bounded observation
set $A$ in original coordinates: the error bounds before normalizing
are proportional to $|A|v^m$. For general fixed $L>0$ take $v=Lb$ in
the proof, and multiply each $v^{-1/d}$-scaled cell by $L^{1/d}$ at the
end; the intensity factor $L^m$ is canceled by homogeneity of $\mu$.

A candidate consists of a nucleus $x\in X\cap A$ and $m$ unordered other
points such that, with $z_i=v^{-1/d}(x_i-x)$, we have $z\in G_m$.
Temporarily forget the rest of $X$. Retain only candidates with
$h(K)^d\le v^{-1}$, where $h(K)=\max_{p\in K}|p|$ in the scaled units.
Give such a tuple the point mark $(\rho^{-1/d}x,K)$. Let $Z_A$ be this
candidate point measure. By Mecke its mean measure before the radius
truncation is the image of
$$
 {\bf1}_A(x)\,v^m\,dx\,{\bf1}_{\{|K|\le1\}}\mu(dK)
$$
under the position scaling above. The omitted mass is
$O(|A|v^m g(v))$ by $h(K)^d\le M$ and (7).

Denote the true marked process at cutoff $v$ and scale $v^{-1/d}$ by
$H_A$. Outside of its nonsimplex cells and its omitted large-radius
simplices, all true marks occur among the candidates, using their
actual facet sites. The mean number of these missing marks is
$O(|A|v^m g(v))$, by (10), (11) and the truncation bound.
A retained candidate fails to be its true cell only if another point
cuts it. Its conditional failure probability under insertion is
$1-e^{-vF(K)}$, so by (7) the expected total number of such spurious
candidates is also $O(|A|v^m g(v))$. Consequently $H_A$ and $Z_A$
coincide with probability at least $1-O(|A|v^m g(v))$. This is a coupling
of whole marks, not an approximation to the volumes alone.

**Overlaps.** Each unordered set of $m+1=d+2$ points supports at most
one candidate: its distinguished nucleus must be strictly interior to
the convex hull of the others. A full-dimensional hull requires at
least $d+1$ vertices. Thus two different candidates sharing sites require
at least one additional point. Charge each overlapping pair to the
candidate with larger scaled radius $h$ (either on ties). All its sites
lie within $2v^{1/d}h$ of its nucleus. Via a shared site, every site of
the second candidate is then within $6v^{1/d}h$ of that nucleus. Given
the inserted first tuple, the count $J$ of additional process points in
this ball is Poisson of mean $C_d v h^d\le C_d$. The number of possible
second tuples is at most
$C_d(1+J)^{m+1}{\bf1}_{\{J\ge1\}}$, whose expectation is at most
$C'_d v h^d$. By (7), integrating over the first tuple gives
$$
 \mathbb E[\#\{\text{ordered distinct overlapping pairs in }Z_A\}]
       \le C |A|v^m g(v).                                            \tag{13}
$$
The radius cutoff prevents any unbounded-mean count in this argument.

**Poisson comparison.** We include the short insertion proof to cover
arbitrary measurable mark events. Let $\Lambda=\mathbb E Z_A$, let
$T_s$ denote independent thinning of the candidate atoms with probability
$s$, and let $\Pi_{1-s}$ be independent Poisson with mean
$(1-s)\Lambda$. For an indicator $f$ on point measures put
$D_p f(\xi)=f(\xi+\delta_p)-f(\xi)$. Differentiate
$\mathbb E f(T_s Z_A+\Pi_{1-s})$ in $s$. The thinning derivative is
$$
 \mathbb E\sum_{p\in Z_A}
 D_p f\big(T_s(Z_A-\delta_p)+\Pi_{1-s}\big)
$$
and the Poisson derivative is
$$
 -\int \mathbb E D_p f(T_s Z_A+\Pi_{1-s})\,\Lambda(dp).
$$
The formulas follow by conditioning on the finite candidate list and
differentiating the Bernoulli product and the Poisson series; the bounds
for interchange are respectively the candidate count and the finite
total mean. Apply Mecke to the first sum over its defining tuples. In
the resulting integral the underlying process is the same as in the
second formula except that a chosen tuple has been inserted. After
removing this tuple's own mark, all preexisting candidates are untouched
and every extra candidate overlaps the inserted tuple. Couple the
thinnings of common atoms identically. The absolute derivative is thus
at most twice the expected number of ordered distinct overlapping pairs,
again by Mecke. Integration from $0$ to $1$ proves the required
total-variation estimate for $Z_A$ versus Poisson with mean $\Lambda$.

Adding an independent Poisson process for the omitted mass and using
the coupling to $H_A$ proves part 2 when $A=W_\rho$. Formula (4) is
the corresponding void probability; individual volumes have a density
by (2) and §3, so endpoint conventions at a fixed positive threshold
do not matter.

## 6. Local pair condition

Here counts are denoted by the same letters as their point measures.
Let $A$ be the cube of Question 2 in the thesis, of area $O(\log\rho)$;
the same reasoning works for $|A|=O(\log\rho)$ in any fixed dimension.
Take $v$ a fixed positive multiple of $\rho^{-1/m}$. Disjoint candidate
tuples contribute exactly $(\mathbb E Z_A)^2$ to the second factorial
moment by Mecke, and (13) handles the rest. If $B_A$ counts true marks
missing from $Z_A$, we have
$$
 \mathbb E[H_A(H_A-1)]
 \le (\mathbb E Z_A)^2+C|A|v^m g(v)
                 +2\mathbb E[B_A\,\#(X\cap A)] .
$$
Here $\mathbb E B_A=O(|A|v^m g(v))$. Truncate the Poisson count in
the last term at a large constant times $\log\rho$; its discarded second
moment is $O(\rho^{-3})$ by the exponential moment formula. Since
$\mathbb E Z_A\le c_d |A|v^m$, multiplication by $\rho/\log\rho$ gives
a bound tending to zero. This proves the stated condition, including
the threshold $v=t(c_2\rho)^{-1/3}$ in dimension two (zero is trivial).

## 7. Ties, including nuclei outside the window

We show that almost surely no two cells anywhere have equal volumes.
This also handles the literal quantifier over all $x\in X$ in the
thesis. First consider a finite sample with a joint density, on the
event that two specified cells $i,j$ are bounded. Off the finite
general-position exceptional sets, their combinatorial types are
locally constant and the volumes are smooth functions of the sites:
vertices solve nonsingular linear systems and incidences are strict
away from their defining sites. Choose a facet neighbor $k\ne j$ of
$i$. For its facet $F_{ik}$ with centroid $p_{ik}$, the gradient with
respect to site $x_k$ is
$$
 \nabla_{x_k}|C_i|=
 \frac{|F_{ik}|_{d-1}}{|x_k-x_i|}(x_k-p_{ik}).
$$
Indeed, differentiating the bisector equation at a facet point $p$
gives outward normal speed $(x_k-p)\cdot\dot x_k/|x_k-x_i|$.
Integrating gives the formula: away from the edges this is the
first-order swept volume, while a strip of width $O(|\delta x_k|)$
near the edges contributes only $O(|\delta x_k|^2)$ by local smooth
motion of the vertices. The gradient for cell $j$ is zero if $k$ is
not its neighbor. Otherwise the two gradients cannot coincide:
the two centroids are in the relative interiors of distinct facets of
cell $k$, so cannot lie on the same ray from its interior point $x_k$.
Thus equality is a regular level of the volume difference and has
Lebesgue measure zero.

Apply this finite argument to the Poisson sample in every integer-radius
ball, conditioning on the count. Every pair of full cells is eventually
bounded and exactly determined in such a ball: each is bounded by (9)
and Mecke, and its finitely many active facet sites suffice. Taking
the countable union proves the claim.
