# The restricted Johnson–Mehl cover-time law on cubes

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Consider a Poisson process of intensity $\rho\,dz\,du$ on $[0,1]^d\times[0,\infty)$. A seed at $z$ born at $u$ covers the Euclidean ball of radius $t-u$ at $t\ge u$. Let $T_\rho$ be the full cover time of the unit cube. In this **restricted** model no seeds outside the cube are permitted.

Penrose and Higgs, [*Random coverage from within with variable radii, and Johnson-Mehl cover times*](https://link.springer.com/article/10.1007/s10687-026-00529-8), Extremes **29** (2026), 445–494 ([2024 preprint](https://arxiv.org/pdf/2405.17687v1#page=3)), explain in §1 why Chiu's unrestricted result cannot simply be used for restricted seeds. They obtain the planar polygon and smooth-domain laws, leaving the detailed cube distribution for $d\ge3$ untreated. We obtain that law. The proof uses their unrestricted Boolean coverage lemma, and the same general strategy of projection onto boundary strata. In the cube exactly the one- and two-dimensional faces contribute, even when the ambient dimension is large.

Write $\omega_j$ for the volume of the Euclidean unit $j$-ball, with $\omega_0=1$, and put
$$
b_d=\frac{(d+1)\omega_{d-1}}{d\omega_d},\quad
n_j=2^{d-j}\binom dj,\quad
A(t)=\frac{\omega_d\rho t^{d+1}}{(d+1)2^{d-1}} .
$$

**Theorem.** Fix an integer $d\ge2$ and $x\in\mathbb R$. Define $t=t_\rho(x)\in(0,1)$ by
$$
A(t)=\log(1/t)+\log\log(1/t)+x.
\tag{1}
$$
This has a unique solution, tending to zero as $\rho\to\infty$. Then
$$
\lim_{\rho\to\infty}\mathbb P(T_\rho\le t_\rho(x))
=\exp\{-n_1 b_d e^{-x}- n_2\pi b_d^2 e^{-2x}\}.
\tag{2}
$$
For $d=2$ this recovers Penrose–Higgs Theorem 2.2 for the square; the new case addressed here is $d\ge3$. The choice (1) is only a deterministic way of writing the centering and scale.

To convert to the cube of side $L$ with seed intensity one per unit volume and unit time, divide both space and time by $L$ and take $\rho=L^{d+1}$. For total arrival rate one and uniform locations on that cube, take $\rho=L$. In the latter normalization the mean cover time is
$$
(1+o(1))\left(\frac{2^{d-1} L^d\log L}{\omega_d}\right)^{1/(d+1)}.
\tag{3}
$$

**Rectangular boxes.** More generally, for a fixed box $\prod_{i=1}^d[0,\ell_i]$ with every $\ell_i>0$, use (1) without change and replace $n_1,n_2$ in (2) by the total lengths of the edges and total areas of the two-dimensional faces. The proof below applies with free-coordinate intervals $[3t,\ell_i-3t]$, and the unrestricted Boolean formula retains the actual volume of each face. All face-separation, covering and counting estimates are unchanged up to constants depending on the side lengths.

## 1. Independent face cores

Throughout write $A=A(t)$, $R=1/t$; then $A\sim\log R$. In every $j$-face $F$ for $j=1,2$ take its core $F^*$, where the $j$ free coordinates belong to $[3t,1-3t]$. These $n_1+n_2$ cores are at pairwise distance at least $3t$: distinct faces differ in some fixed-coordinate constraint. Thus their coverage events at any common time $s\le t$ are independent, since they depend on disjoint spatial regions of the Poisson process.

We will evaluate their probabilities for any $s\le t$ with $t-s=o(t/A)$. To test one core, seeds can be extended in its free directions to all of $\mathbb R^j$, and in the remaining $q=d-j$ coordinates to the inward orthant of $\mathbb R^q$, since the added locations cannot affect the core by time $s$. Project the balls intersecting the face plane onto that plane by taking their sections. In these $j$ coordinates the result is an unrestricted spherical Poisson Boolean model of center intensity
$$
\lambda=\frac{2^{-q}\omega_q}{q+1}\rho s^{q+1}
$$
and independent radii $sY$. Indeed, for age $a\in[0,s]$ the orthant offsets $w$ that contribute are precisely $\|w\|\le a$, and the section radius is $\sqrt{a^2-\|w\|^2}$. Integrating over $(a,w)$ gives $\lambda$, and division of these variables by $s$ shows that the mark law $Y$ is fixed, bounded by one and positive almost surely. When $q=0$ the offset is zero. For $0\le i\le j$ the same integration, using $i$ additional free coordinates, gives
$$
\omega_i\lambda s^i\mathbb E Y^i
 =\frac{2^{-q}\omega_{q+i}}{q+i+1}\rho s^{q+i+1}.
\tag{4}
$$
Consequently for
$$
c_j=\frac{2^{j-1}(d+1)\omega_{d-j}}{(d-j+1)\omega_d}
$$
we have
$$
\lambda\sim c_j A R^j,\qquad
\omega_j\lambda s^j\mathbb E Y^j =2^{j-1}A(s)=j A+o(1).
$$
Here $2^{j-1}=j$ for $j=1,2$. Hence
$$
\omega_j\lambda s^j\mathbb E Y^j-\log\lambda-(j-1)\log\log\lambda
 \longrightarrow \beta_j=jx-\log c_j-(j-1)\log j .
\tag{5}
$$

We apply [Penrose–Higgs Lemma 3.1](https://arxiv.org/pdf/2405.17687#page=13), with single coverage, in dimension $j$. For an unrestricted Poisson model with fixed bounded positive mark law as here, (5) gives limiting coverage probability of a fixed compact box $B$ equal to
$$
\exp\left(-|B|\frac{(\mathbb E Y^{j-1})^j}{(\mathbb E Y^j)^{j-1}} e^{-\beta_j}\right),
$$
since the geometric constants in their equation (1) are both 1 for dimensions 1 and 2. For the shrinking trim defining the core one may squeeze between $[\epsilon,1-\epsilon]^j$ and $[0,1]^j$ in this extended model and then send $\epsilon\downarrow0$. Thus $|B|$ is replaced by 1. For $j=1$ the exponent's coefficient of $e^{-x}$ is $c_1=b_d$. For $j=2$ that of $e^{-2x}$ is
$$
2c_2\frac{(\mathbb E Y)^2}{\mathbb E Y^2}=\pi b_d^2
$$
by (4). Independence gives the right side of (2) for the probability of covering every core at $s$. In particular $s=t$ supplies the upper bound in (2).

## 2. All but thin layers are harmless

Set
$$
w=B t\log A/A,\qquad a=t/A
$$
where $B$ is a sufficiently large constant depending only on $d$. For each coordinate of a point in the cube, classify its distance to the nearer endpoint of $[0,1]$ as near ($\le w$), middle ($>w$ and $<3t$), or far ($\ge3t$). Record the nearer side also for near and middle coordinates. For each of the finitely many classes of points let $j$ be the number of far coordinates. There is a Euclidean $a$-net **within** the class of cardinality at most $C_d R^j A^d$, by subdividing its coordinate intervals into pieces of length at most $a/\sqrt d$. Empty classes are ignored.

A net point $z$ is uncovered at time $t-a$ with probability $\exp(-H(z))$, where
$$
H(z)=\rho\int_0^{t-a}|B(z,r)\cap[0,1]^d|\,dr.
$$
For each of the $d-j$ non-far coordinates keep the inward half of the ball and for the far coordinates impose no cut. This gives
$$
H(z)\ge 2^{j-1} A(t-a)\ge 2^{j-1}A-O_d(1).
\tag{6}
$$
If at least one coordinate is middle, there is an additional contribution at least $c_d\rho t^d w$ for a constant $c_d>0$ depending only on $d$. Indeed for $t/2\le r\le 3t/4$ take displacement between $-w$ and $0$ in that middle coordinate, measured positively inward, and displacements of size at most $t/(8\sqrt d)$ in the remaining coordinates with the same inward restrictions as before. This box lies inside the cube and ball and is disjoint up to measure zero from the portion used in (6). The gain is at least $c'_d B\log A$.

Now $2^{j-1}\ge j$ for every integer $j\ge0$, with equality only at 1 and 2. Thus the union bound
$$
C_d R^j A^d \exp(-2^{j-1}A+O_d(1))
$$
tends to zero whenever $j\ne1,2$. For classes with a middle coordinate, the additional factor $A^{-c'_d B}$ makes it tend to zero in all dimensions upon choosing $B$ large. Growth for time $a$ covers the entire corresponding net classes. Therefore, with probability tending to one, at time $t$ all that could remain is in classes with no middle coordinate and $j=1,2$. Each such point $p$ projects orthogonally to a point $z$ of an appropriate core by setting all near coordinates to their nearest endpoints, with $\|p-z\|\le\sqrt d\,w$.

## 3. Transferring coverage from the cores

Put
$$
\epsilon=A^{-1/2},\qquad \delta=\frac{d w^2}{\epsilon t},\qquad s=t-\delta .
$$
Then $\delta=o(t/A)$, as required in §1. With probability tending to one, **every** core point covered at time $s$ is covered then by some seed of age at least $\epsilon t$. To prove this take an $a$-net in each $j$-core with at most $C_d R^j A^j$ points. If a point is covered only by younger seeds, its nearest net point has both of the following properties:
1. Some young seed of age $u<\epsilon t$ at time $s$ lies within $u+a$ of the net point.
2. No older seed of age $u\ge\epsilon t$ at time $s$ lies within $u-a$ of that point.

These conditions refer to disjoint Poisson age intervals, hence are independent for a given net point. The first has probability at most $C_d\rho(\epsilon t)^{d+1}=O_d(A\epsilon^{d+1})=o(1)$, since $d\ge2$. For the second, the intensity excluded is
$$
2^{j-d}\omega_d\rho\int_{\epsilon t}^{s}(u-a)^d\,du
 =jA-O_d(1).
$$
This uses the exact orthant fraction on a core, the time loss $\delta=o(t/A)$, $a=t/A$ and $A\epsilon^{d+1}=o(1)$. Since $R^j A^j e^{-jA}=O_x(1)$, the union bound over all net points proves the assertion.

If $z$ is the projection of $p$ as in §2, and $y$ is any seed center in the cube, then $(p-z)\cdot(y-z)\ge0$ coordinate by coordinate. Hence for a seed covering $z$ at $s$ with age $u\ge\epsilon t$,
$$
\|p-y\|^2\le \|z-y\|^2+\|p-z\|^2
 \le u^2+d w^2\le(u+\delta)^2.
$$
Thus the seed covers $p$ at $t$. Outside events of probability $o(1)$, coverage of every core at $s$ implies full coverage at $t$. Together with §1 this proves (2).

Finally (1) gives $t_\rho(x)\sim(2^{d-1}\log\rho/(\omega_d\rho))^{1/(d+1)}$ for every fixed $x$. Taking $x$ large of either sign in (2) yields convergence in probability after division by this scale. The mean has the same asymptotic: for all large $\rho$ the probability of failure by twice this scale is below $1/2$, and the tail at successive multiples of that time is bounded geometrically by ignoring all seeds from previous intervals. This proves uniform integrability and, on rescaling, (3).
