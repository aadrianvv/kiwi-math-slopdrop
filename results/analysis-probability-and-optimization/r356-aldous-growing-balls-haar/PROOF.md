# The sharp asymptotic price of Haar seeding for growing random balls

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

David Aldous, [*Covering a compact space by fixed-radius or growing random balls*](https://alea.impa.br/articles/v19/19-29.pdf#page=11), ALEA **19** (2022), 755–767, §7.1, asks whether Haar measure minimizes the expected cover time on compact groups with invariant metric, and suggests an asymptotic version if exact optimality fails. We consider his **growth** model (§3), not the fixed-radius comparison mentioned after the question.

Let $G$ be a compact group with a compatible left-invariant metric $d$ and normalized Haar measure $\lambda$. With seed law $\mu$, pairs $(u,z)$ arrive according to a Poisson process of intensity $du\,\mu(dz)$ on $[0,\infty)\times G$. At time $t$ a seed born at $u\le t$ covers the closed ball of radius $t-u$ about $z$. Let $C$ be the first time all of $G$ is covered and write
$$
T=\chi(G)=\min_\mu \mathbb E_\mu C,\qquad
R=\frac{\mathbb E_\lambda C}{T}.
$$
The minimum exists: only the seeds through the first arrival plus the diameter $\Delta$ need be considered, and for fixed arrival times the cover time is continuous in this finite list of locations. Indeed it is the supremum over $x$ of the minimum of $u+d(x,z)$ over the list, hence is 1-Lipschitz in the maximum location displacement. Conditioning on the arrival times and using the integrable upper bound $\tau_1+\Delta$ gives weak continuity, and the space of laws is compact.

**Theorem.** Uniformly as $T\to\infty$,
$$
R\le 2+o(1).
$$
There are compatible invariant metrics on the circle group $\mathbb R/\mathbb Z$ for which $\Delta\to\infty$, $T\to\infty$, and $R\to2$. In particular exact and asymptotic Haar optimality both fail, even on connected compact abelian groups. The metrics in this example are not length metrics. No assertion about a circle with its usual arc-length metric is intended.

On connected compact spaces, $\Delta\to\infty$ forces $T\to\infty$. To see this, take a distance coordinate from a diameter endpoint. Its image is $[0,\Delta]$, and a radius-$a$ ball projects into an interval of length at most $2a$. For an optimal law the probability of cover by $2T$ is at least $1/2$, and the expected number of seeds by then is $2T$. Thus $\Delta/2\le 4T\cdot 2T$. The restriction to growing $T$ in the upper bound is meaningful for disconnected spaces.

## 1. Universal upper bound

Write $v(s)=\lambda(B(x,s))$, independent of $x$, and $H(a)=\int_0^a v(s)\,ds$. For Haar seeds, a single point is uncovered at time $a$ with probability $e^{-H(a)}$ by the Poisson void formula.

Fix $0<\epsilon<1$ and put $a=(1+\epsilon)T$. Work first with an optimizing law $\mu$, so that all points are covered by time $a$ with probability at least $c=\epsilon/(1+\epsilon)$. Let $U$ be the Haar measure of the uncovered set at that time, $q=\mathbb E_\mu U$, and
$$
\phi(x)=\int_0^a \mu(B(x,s))\,ds,\qquad
\gamma(x,y)=\int_0^a \mu(B(x,s)\cap B(y,s))\,ds .
$$
Here $\gamma$ is the intensity of seeds covering both $x,y$. The void formula and Fubini give
$$
q=\int e^{-\phi(x)}\,d\lambda(x),\qquad \int\phi\,d\lambda=H(a).
$$
The covariance of the two uncovered indicators is
$$
e^{-\phi(x)-\phi(y)}(e^{\gamma(x,y)}-1)
   \le e^{-\phi(x)}\gamma(x,y)
$$
since $\gamma(x,y)\le\phi(y)$. Also
$$
\int\gamma(x,y)\,d\lambda(y)
 =\int_0^a \mu(B(x,s))v(s)\,ds\le v(a)\phi(x).
$$
Consequently
$$
c q^2\le\operatorname{Var}_\mu U
 \le v(a)\int \phi(x)e^{-\phi(x)}\,d\lambda(x)
 \le v(a) q\log(1/q).
\tag{1}
$$
The first bound uses $U=0$ on full coverage, and the last uses concavity of $-u\log u$. Jensen also gives $\log(1/q)\le H(a)$.

Put $b=(1+\epsilon)a$. We claim that for sufficiently large $T$ depending only on $\epsilon$,
$$
H(b)\ge(1+\epsilon/2)\log T.
\tag{2}
$$
If $v(a)\ge 2\log T/(\epsilon a)$ then the increment alone is at least $2\log T$. Otherwise, if $H(a)<\log T$, (1) gives $q\le 2(\log T)^2/(c\epsilon a)$, so $H(a)\ge\log T-O_\epsilon(\log\log T)$. This lower bound holds also if $H(a)\ge\log T$. Use $H(b)\ge (b/a)H(a)$ by monotonicity of $v$.

There is a deterministic radius-$a$ cover with at most $\lceil 2a/c\rceil$ centers: the event of cover at time $a$ for $\mu$ has probability at least $c$, and by Markov the chance of more than this many arrivals is at most $c/2$. Fix such centers. Run the Haar process. The probability that some center is still uncovered at $b$ is at most
$$
p=\lceil 2a/c\rceil e^{-H(b)}=o_\epsilon(1).
$$
If they are all covered, growth for another $a$ covers the entire group by the triangle inequality. Independent successive intervals of length $a+b$ each have probability at least $1-p$ of full coverage using only the seeds from that interval. Thus
$$
\mathbb E_\lambda C\le\frac{a+b}{1-p}.
$$
Taking first $T\to\infty$ and then $\epsilon\downarrow0$ proves the upper bound. This proof uses only transitivity of ball volumes, not a concentration theorem for the optimizing law.

## 2. A symmetric tiling with small translate intersections

For integers $m\to\infty$ put $h=2m^m+1$, $n=hm$. In the circle $\mathbb T=\mathbb R/\mathbb Z$, the $n$-point grid $D$ is identified with $\mathbb Z_h\times\mathbb Z_m$ by
$$
(i,j)\mapsto i/h+j/m\pmod1,
$$
since $(h,m)=1$. There is an odd $g:\mathbb Z_h\to\mathbb Z_m$ with $g(0)=0$ whose graph $P$ satisfies
$$
|P\cap(P+d)|\le 2h/m\qquad(0\ne d\in D).
\tag{3}
$$
Indeed, choose one value independently and uniformly for each two-element pair $\{i,-i\}$, and the other by oddness. A nonzero vertical shift gives zero intersection. For $d=(u,v)$ with $u\ne0$, count the $i$ with $g(i+u)-g(i)=v$. Each equation holds with probability $1/m$ unless $i+u=-i$, which occurs at only one index because $h$ is odd. This includes the case in which one index is zero and the other is uniform. The expectation is at most $h/m+1$. Changing one independent input affects at most four summands. The bounded-differences inequality bounds the probability of exceeding $2h/m$ by $\exp(-c_0 h/m^2)$ for an absolute $c_0>0$ and all large $m$. A union bound over $n-1$ shifts proves (3). Fix any such graph.

Use the usual arc metric $\rho$ of the unit circle for the auxiliary set
$$
A=\bigcup_{z\in P}\{x:\rho(x,z)\le 1/(2n)\}.
$$
It is closed and symmetric, contains $0$, and its $m$ translates by $j/m$ cover the circle, since the translated graphs partition $D$. Distinct grid cells have disjoint interiors. In particular
$$
\lambda(A)=1/m,\qquad
\lambda(A\cap(A+d))\le 2/m^2\quad(0\ne d\in D).
\tag{4}
$$

## 3. The metrics and their cover times

Let $r=m(\log m)^2$, $K=rn^3$, and set
$$
f(x)=\min\{2r,\ K\rho(x,0),\ r+K\rho(x,A)\},\qquad
d(x,y)=f(x-y).
$$
This defines a compatible invariant metric. Symmetry and positivity away from zero are immediate. For subadditivity, if $f(x),f(y)\ge r$, use the cap $2r$. If $f(x)<r$, then $f(x)=K\rho(x,0)$ and $f(x+y)\le f(y)+K\rho(x,0)$ by the $K$-Lipschitz property of $f$. The other case is symmetric. Near zero the metric agrees with $K\rho$.

Every $d$-ball about zero of radius strictly less than $2r$ is contained in
$$
W=\{x:\rho(x,A)\le 2r/K\},
$$
using $0\in A$. Since $A$ is a union of $h$ arcs,
$$
\lambda(W\setminus A)\le 4h/n^3.
$$
It follows that the diameter is exactly $2r$ for large $m$ and that
$$
\lambda(W)\le 1/m+4h/n^3,\qquad
\lambda(W\cap(W+d))\le 2/m^2+8h/n^3
\quad(0\ne d\in D).
\tag{5}
$$

For the uniform law on the $m$ centers $j/m$, all centers receive a seed in expected time $m\sum_{j=1}^m1/j$ by the coupon collector formula. Another $r$ suffices for coverage because $A\subset B_d(0,r)$. Thus $T\le r+O(m\log m)$. Conversely for every law, by time $r$ the expected total Haar volume of the balls is at most $r(2r/K)$, since a seed arriving strictly after time zero has radius strictly less than $r$ and then ball volume at most $2r/K$. Hence $\mathbb P_\mu(C\le r)=o(1)$ uniformly, proving $T\sim r$.

Finally run Haar seeds. Count by $Z$ the points $x\in D$ for which **no** seed through time $2r$ has location in $x-W$. Every such point is uncovered at $2r$ almost surely, since the Poisson process has no arrival at zero. By (5),
$$
\mathbb E_\lambda Z=n\exp(-2r\lambda(W))\longrightarrow\infty,
$$
as $\log n\ge m\log m$ and $2r\lambda(W)=O((\log m)^2)$. For different grid points the two void events have joint probability divided by their product at most
$$
\exp\!\left(2r(2/m^2+8h/n^3)\right)=1+o(1)
$$
uniformly. Therefore $\operatorname{Var}Z/(\mathbb E Z)^2\to0$, and $\mathbb P_\lambda(C>2r)\to1$. Since $\mathbb E_\lambda C\le 1+2r$, this gives $\mathbb E_\lambda C\sim 2r$ and completes the proof.
