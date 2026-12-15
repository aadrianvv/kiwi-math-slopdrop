# The logarithmic correction for the infinite-volume planar FA-1f model

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r491.md). This is not peer review or formal verification.

**Proposed solution to [Hartarsky and Toninelli, Conjecture 4.3, p. 29](https://arxiv.org/pdf/2412.13634#page=39)**, also [Fabio Martinelli, ICM 2026, Conjecture 2.10](https://epubs.siam.org/doi/full/10.1137/25M180425X) and anticipated in [Shapira, Remark 1.3](https://assafshap.github.io/papers/FA1f_gap.pdf#page=2). In the infinite lattice $\mathbb Z^2$, as the equilibrium density $q$ of facilitating sites tends to zero,
$$
                  T_{\rm rel}=\Theta\!\left(q^{-2}\log(1/q)\right).
$$
The upper bound on relaxation time is known from [Cancrini–Martinelli–Roberto–Toninelli, Theorem 6.4](https://arxiv.org/pdf/math/0610106#page=20), as recorded immediately before Conjecture 4.3. The missing direction is the **lower bound on relaxation time**, i.e. an upper bound on the infinite-volume spectral gap. We give a local variational proof, independent of any finite-system mixing result. The distinction from a box conditioned nonempty is important. Even the small fraction of sites in a boundary layer cannot simply be neglected on the scale of a vanishing gap without an estimate.

## 1. Convention and a quantitative version

Call a facilitating site a particle (in the vacancy convention of FA-1f these are the vacancies). Use the product Bernoulli($q$) law $\mu$. At a site with $j$ particle neighbors, refresh occupation to Bernoulli($q$) at rate $c_j$. The standard FA-1f rule has $c_0=0$ and $c_j=1$ for $j\ge1$; throughout allow fixed $c_0=0,c_1=1,0<c_j\le j$ for $j\ge2$. We prove on $\mathbb Z^d$, $d\ge2$,
$$
 \limsup_{q\downarrow0}\ \frac{F_q\operatorname{gap}(q)}{q^2}\le e_d,
 \qquad F_q=\begin{cases}\log(1/q)&d=2,\\1&d\ge3,\end{cases}
 \qquad e_2=2\pi .                                                   \tag{I1}
$$
The gap is the infimum of energy over variance on nonconstant local functions. Write $A$ for the random particle set, $j(A,y)$ for the number of its neighbors at $y$. In birth-edge notation the energy equals
$$
             \mathcal D(f)=q\,\mathbb E_\mu\sum_{y\notin A}
                        c_{j(A,y)}(f(A+y)-f(A))^2.                    \tag{I2}
$$

Define $\mathcal E=\{z\in\mathbb Z^d:|z|_1\ge2\}$, let $\nu(z)$ count common neighbors of $0,z$, and put $\beta=c_2/(2+c_2)$, $b=2\beta$. Define
$$
 \mathcal C(g)=\sum_{\{z,z'\}\subset\mathcal E:\,z\sim z'}(g(z)-g(z'))^2+
                        b\sum_{z\in\mathcal E}\nu(z)g(z)^2 ,
$$
each unordered nearest-neighbor edge counted once. For $d\ge3$ set $e_d=\frac12\inf\mathcal C(g)$ over profiles with $g=1$ outside a finite set. We only use the infimum here. The shunt term is the cost of the birth and death transitions on a three-site path.

Take $M=\lfloor q^{-1/d}/\log^2(1/q)\rfloor$. Choose an even $g$ on $\mathcal E$, $0\le g\le1$, equal to one beyond distance $M$ in sup-norm, with
$$
             F_q\mathcal C(g)\longrightarrow 2e_d.                    \tag{I3}
$$
For $d\ge3$ this follows by minimization on increasing cubes (average reflections and clip). In the plane take $g(z)=\min(1,\log |z|/\log M)$ with Euclidean norm. The shunt sum is $O(1/\log^2 M)$. Outside a fixed disk the positive coordinate differences of $\log |z|$ differ from the corresponding derivatives by $O(|z|^{-2})$. The squared-sum error is summable; comparing the derivative squares to the integral of $|x|^{-2}$ between radii 1 and $M$ also has bounded error. Edges at the cutoff contribute bounded error before scaling. Hence the edge sum is $(2\pi\log M+O(1))/\log^2 M$, giving (I3). Put $h=1-g$.

## 2. A corrected particle count

In a large cube $\Lambda$ consider the occupied nearest-neighbor components **inside the cube**. A component $C$ has mass $\psi(C)$ and site weights $a_C(x)$ as follows:

* A singleton has mass and weight 1.
* A dimer (one edge) has mass 1 and weight $1/2$ at each endpoint.
* A three-site path with endpoints of relative displacement $z$ has mass $1+\beta g(z)$ and weight $1/2$ at each endpoint, zero at the middle.
* All other components have mass and weights zero.

Use the local function
$$
 f_\Lambda=\sum_C\psi(C)-
       \sum_{\{C,C'\}}\ \sum_{x\in C,\,y\in C'}a_C(x)a_{C'}(y)h(y-x),   \tag{I4}
$$
with unordered **distinct** components only. The component-size cutoff makes the weights and the masses local: one can detect the size up to four by looking a bounded distance away. An added site affects only components touching it. In particular an increment in absolute value is bounded by $C_d(1+Z)$, where $Z$ is the number of other particles within sup-distance $M+10$ of that site; only a bounded number of sites in the affected components can carry nonzero weights before or after addition. This bound has uniformly bounded second moment, even conditioning on any fixed pattern in a fixed-radius ball, since $qM^d=o(1)$.

Let $Y=|A\cap\Lambda|$. The product covariance identity gives
$$
 \operatorname{Cov}(f_\Lambda,Y)=q(1-q)\sum_{y\in\Lambda}
                    \mathbb E[f_\Lambda(A+y)-f_\Lambda(A-y)].
$$
Each expectation is $1+o(1)$ uniformly: with no neighbor the increment is 1 up to interactions whose total expected absolute value is $O(qM^d)$; the chance of any neighbor is $O(q)$ with bounded conditional increment. By Cauchy–Schwarz,
$$
             \operatorname{Var}(f_\Lambda)\ge(1-o(1))q|\Lambda|.        \tag{I5}
$$

## 3. Birth energy per unit volume

At **fixed $q$** let the cube grow first. Only sites inside can affect the function, and the layer within $M+10$ of the boundary gives vanishing energy per unit volume by the increment bound. We compute the bulk energy using the full product law. If at least three particles are within graph distance 4 of a proposed vacant birth site before the birth, the total contribution per site is $O(q^4)$, by (I2) and the conditional moment bound. With fewer, all births of positive rate have the following forms.

**An isolated site $x$ gives birth at $y=x+v$ with no other parent.** The mass is unchanged. For every external weighted site $z$ the correction changes by half the difference between $h(z-x)$ and $h(z-y)$, times that site's weight. Both arguments belong to $\mathcal E$. More generally this formula holds whenever $x$ is isolated and $y$ has no other neighbor. Conditional on $x$ present and the required vacancies, every other non-forced site is still independent Bernoulli($q$). Drop any additional restriction on nearby sites for this upper estimate. Since weights are at most the occupation indicators, writing $d_z=h(z-x)-h(z-y)$ on the indicated arguments gives
$$
 \mathbb E\big[(\Delta f_\Lambda)^2\mid x,\text{required vacancies}\big]
       \le\tfrac14\left(q\sum_z d_z^2+
                           q^2\left(\sum_z|d_z|\right)^2\right)
       \le\tfrac q4(1+CqM^d)\sum_z d_z^2 .
$$
Use the factor at most $q$ for the starting pattern and $q$ for the birth rate. Summing over directions counts each relative edge twice, so the contribution per site is at most
$$
       \frac{q^3}{2}(1+o(1))\!
       \sum_{\{z,z'\}\subset\mathcal E:\,z\sim z'}(g(z)-g(z'))^2.        \tag{I6}
$$

**A three-site path is formed.** There are three precursors to a path of endpoint displacement $z$: the pair of endpoints, with birth-rate multiplier $c_2$, and either adjacent pair, with multiplier 1 each. With no other particles nearby, the endpoint-pair mass after the pair correction is $2-h(z)=1+g(z)$ and each dimer mass is 1. Thus the weighted squared change to the new path mass $1+\beta g(z)$ is, summed over the three precursors,
$$
                [c_2(1-\beta)^2+2\beta^2]g(z)^2=b g(z)^2 .
$$
More precisely the contribution of each precursor is bounded above by using its probability bound $q^2$ and this isolated calculation for the increment squared, plus an error $O(q^2 qM^d)$ before multiplying by birth rate. Indeed, conditional on the local pattern, remote components contribute only when there is an additional particle within $M+10$, and the expectation of $(1+Z)^2$ on this event is $O(qM^d)$ by the binomial moments of the additional count. There are boundedly many such patterns per site. Index the resulting paths by a translated endpoint, relative displacement and choice of common neighbor, dividing by two for interchanging endpoints. Thus this part per unit volume is at most
$$
                      \frac{q^3}{2}b\sum_z\nu(z)g(z)^2+O(q^4 M^d).     \tag{I7}
$$

Since $F_q qM^d=o(1)$, combining (I3), (I5)–(I7) and taking the variational quotient proves (I1). In particular for ordinary planar FA-1f,
$$
                  T_{\rm rel}\ \ge\ (1/(2\pi)-o(1))\,q^{-2}\log(1/q).
$$
Together with the known upper order this resolves the stated order question. The coefficient $2\pi$ bounds only the normalized gap's limit superior; there is no matching limit inferior here. Equivalently $1/(2\pi)$ bounds only the normalized relaxation time's limit inferior.
