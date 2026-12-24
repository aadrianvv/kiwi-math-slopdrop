# No residual deficient values in the near-maximal Edrei–Fuchs regime

Research draft. This uses the [single-crossing estimate](../eremenko-single-crossing/PROOF.md), in a signed planar version explained below. We give the passage to meromorphic functions explicitly. For a version without a designated deficiency near one, see the [general meromorphic draft](MEROMORPHIC.md).

## 1. Statement and prior scope

Write $T=T(r,f)$ for the Nevanlinna characteristic, $N(r,a;f)$ for the integrated count with multiplicities, and
$$
 \delta(a)=1-\limsup_{r\to\infty} N(r,a;f)/T(r,f),\qquad
 \mu=\liminf_{r\to\infty}\frac{\log T(r,f)}{\log r},\qquad
 \rho=\limsup_{r\to\infty}\frac{\log T(r,f)}{\log r}.
$$
Sums of deficiencies include $\infty$ unless indicated otherwise.

**Theorem.** Given $B<\infty$ and $\eta>0$ there is $\varepsilon>0$ such that every transcendental meromorphic function in the plane with
$$
 \mu\le B,\qquad \delta(\infty)>1-\varepsilon,\qquad
 \sum_a\delta(a)>2-\varepsilon
 \tag{1}
$$
has the following properties.

* There is a positive integer $m$ with $|\mu-m|+|\rho-m|<\eta$. We may take $\eta<1/4$, so that $m$ is the nearest integer to either order.
* There are **at most $m$ finite deficient values, and all deficient values are asymptotic**, including $\infty$.
* In fact there is a list $a_1,\ldots,a_m\in\mathbb C$, repetitions allowed, whose distinct entries are exactly the finite deficient values, with
$$
 \left|\delta(a)-\frac{\#\{i:a_i=a\}}m\right|<\eta\qquad(a\in\mathbb C).
$$

In particular, for entire functions of bounded lower order a sufficiently large sum of finite deficiencies (sufficiently close to one) precludes infinitely many deficient values. No threshold uniform over unbounded orders is asserted. By a fractional linear change of range, the assumption on $\infty$ could instead be imposed on any one value, counting the others in its complement.

[Edrei and Fuchs, *Comment. Math. Helv.* **33** (1959), 258–295](https://doi.org/10.5169/seals-26021), especially [§3, Theorems 1–3, pp. 261–264](https://www.e-periodica.ch/cntmng?pid=com-001%3A1959%3A33%3A%3A23#page=8), already obtained growth restrictions and a finite set of asymptotic deficient values carrying almost all the mass. The problem here is to **exclude any additional values, however small their deficiencies**. See [Fuchs (1982), p. 41, after Theorem 14](https://www.acadsci.fi/mathematica/Vol07/vol07pp033-048.pdf#page=9) for the non-asymptotic question and [Eremenko (2008), Problem 2](https://www.math.purdue.edu/~eremenko/dvi/potvd.pdf#page=1) for the finiteness question in the entire case. The extremal equality case is classical. Eremenko and Zhang's [2026 counterexample to a different Fuchs conjecture](https://arxiv.org/abs/2609.28443) concerns the zero deficiency of the logarithmic derivative in order below one half (Problem 1 in the 2008 note), not the deficient values of the original function addressed here. The argument includes a compactness proof of the growth and sector estimates so that the uniformity needed for the last step is transparent.

## 2. A normalized derivative limit

We use standard elementary facts of Nevanlinna theory: the first main theorem, Jensen's formula, monotonicity of $T$, $T(r)/\log r\to\infty$ for transcendental functions, and the defect relation $\sum_a\delta(a)\le2$. Use $T=m(r,f)+N(r,\infty;f)$, where $m(r,g)$ is the circular mean of $\log^+|g|$. In formulas involving counts an origin of multiplicity $q$ contributes $q\log r$.

We record the logarithmic derivative estimate in the needed form to avoid exceptional radii. For fixed $a\in\mathbb C$ and fixed $A>0$, put $M=T(4AR,f)+C_{f,a,A}$, with the constant large enough. For $|z|\le AR$ and $R$ large,
$$
 \left|\frac{f'(z)}{f(z)-a}\right|
 \le C_A M/R+\sum_b |z-b|^{-1},
 \tag{2}
$$
off the divisor, with at most $C_A M$ points $b$ counted with multiplicity. In fact differentiate Poisson–Jensen for $\log|f-a|$ on a circle of radius in $[2AR,3AR]$ avoiding zeros and poles. The mean absolute boundary log is $O(M)$ by the first main theorem; the derivative of the Poisson kernel is $O_A(1/R)$. Each interior zero or pole costs $|z-b|^{-1}+O_A(1/R)$ by the Green function formula, and their number is $O(M)$ by the integrated counts at $4AR$. This gives (2). For $cR\le r\le AR$ with fixed $c>0$ it implies
$$
 m(r,f'/(f-a))\le C_{c,A}\log(2+M).
 \tag{3}
$$
Indeed the circular mean of $|z-b|^{-1/2}$ is $O_c(R^{-1/2})$ uniformly in $b$ by integrating the angular singularity, and one applies Jensen's inequality to the logarithm of one plus the square root.

Consider any sequence $f_j$ satisfying (1) with $\varepsilon_j\downarrow0$; use subscript $j$ for its parameters. Choose finite sets $E_j\subset\mathbb C$ with $\sum_{a\in E_j}\delta_j(a)>1-2\varepsilon_j$. Take lower cutoffs $b_j\to\infty$ in **logarithmic radius**, as large as needed for the following conclusions:

* For $r\ge e^{b_j}$, $N(r,\infty;f_j)\le 2\varepsilon_j T_j(r)$ and $\sum_{a\in E_j} m(r,1/(f_j-a))\ge(1-3\varepsilon_j)T_j(r)$.
* Constants depending on $f_j,E_j$ in Jensen's formula for $f_j'$, in (2)–(3) for $a\in E_j\cup\{0\}$, and in the finite-set separation bound below are negligible as specified next. Namely, whenever $R_j\ge e^{b_j}$ and $T_j(sR_j)/T_j(R_j)$ stays bounded for each fixed $s>0$, all the logarithmic derivative errors (3), **summed over these values**, and the fixed additive constants are $o(T_j(R_j))$, uniformly for $r/R_j$ in any fixed compact subinterval of $(0,\infty)$.

Such cutoffs exist by monotonicity and divergence of $T_j$: for each $j$ one may first include the intervals $[1/k,k]$, $k\le j$, and require the indicated error ratios below $1/j$ whenever $T_j(4kR_j)\le j T_j(R_j)$.

Call a sequence $R_j$ regular for this argument if $\log R_j-b_j\to\infty$ and the indicated bounded ratios hold. Subsequence versions are understood. For a regular sequence put $L_j=T_j(R_j)$. Uniformly for $r/R_j$ in compact subintervals of $(0,\infty)$ we have
$$
 \begin{aligned}
 m(r,f_j')&=T_j(r)+o(L_j),&
 m(r,1/f_j')&=T_j(r)+o(L_j),\\
 N(r,0;f_j')+N(r,\infty;f_j')&=o(L_j).
 \end{aligned}
 \tag{4}
$$
To see this, $m(r,f_j')\le T_j(r)+o(L_j)$ by (3), and the pole count of the derivative is at most twice the pole count of the function. Also
$$
 \sum_{a\in E_j}\log^+\frac1{|f_j-a|}
 \le C(E_j)+\log^+\frac1{|f_j'|}
       +\sum_{a\in E_j}\log^+\left|\frac{f_j'}{f_j-a}\right|
$$
almost everywhere, since at most one value can be closer than half the minimum separation (use any positive cutoff for a singleton). Thus $m(r,1/f_j')\ge T_j(r)-o(L_j)$. Jensen's formula for $f_j'$ now gives (4).

The functions
$$
 U_j(z)=L_j^{-1}\log|f_j'(R_j z)|
$$
have a subsequential harmonic limit $H$ on the whole plane, in local $L^1$. Indeed their absolute circular means are uniformly bounded on compact subintervals of positive radii by (4). For smaller radii the same local area bound follows by decomposing on a fixed disk of radius $D>1$: Poisson–Jensen from a boundary radius in $[2D,3D]$ has bounded harmonic term on $|z|\le D$ and uniformly integrable Green kernels there with total coefficient $o(1)$ by (4) at $4DR_j$. Passing to subsequences on increasing disks gives the assertion. More explicitly, on any fixed smaller disk,
$$
 U_j=H_j+\int\log|z-a|\,d\sigma_j(a),\qquad
 H_j\to H \text{ locally smoothly},\quad \|\sigma_j\|\to0,
 \tag{5}
$$
with $\sigma_j$ signed atomic of uniformly bounded support: take the scaled signed divisor inside a slightly larger disk divided by $L_j$ and absorb the rest in the harmonic part, using local $L^1$ convergence. The same convergence holds in angular $L^1$ on each circle, uniformly for radii in compact subintervals of $(0,\infty)$, since the angular integral of $|\log|se^{i\theta}-a||$ is then uniformly bounded for bounded $a$.

Consequently for each $s>0$, writing angular average as $\langle\cdot\rangle$,
$$
 \langle H(se^{i\theta})\rangle=0,\qquad
 \langle H^+(se^{i\theta})\rangle
 =\lim_j T_j(sR_j)/L_j,\qquad \langle H^+(e^{i\theta})\rangle=1 .
 \tag{6}
$$
In particular $H(0)=0$ and $H\not\equiv0$.

## 3. Control on every late annulus

Take a subsequence so $\mu_j\to\lambda\in[0,B]$. We explain why **every** sufficiently late scale admits the limit analysis, not only an isolated sequence of peaks. Put $D_j(x)=\log T_j(e^x)$.

For fixed nonintegral $p>\lambda$ there is a constant $C$ such that, for all sufficiently large $j$,
$$
 D_j(y)-D_j(x)\le p(y-x)+C\qquad(y\ge x\ge b_j+j).
 \tag{7}
$$
Otherwise take violations with excess tending to infinity, say at $x_j<y_j$, and write $G_j(t)=D_j(t)-pt$. By the lower order choose $z_j>y_j$ with $G_j(z_j)<G_j(x_j)-j$. Maximize $G_j$ on $[x_j,z_j]$ at $u_j$. Then $z_j-u_j\ge j/p$ by monotonicity of $D_j$. At scale $R_j=e^{u_j}$ every fixed ratio $T_j(sR_j)/T_j(R_j)$ is bounded above by $s^p$ if $u_j+\log s$ lies in the interval. For points to the left it is at most $\exp(G_j(x_j)-G_j(u_j))=o(1)$. This is a regular sequence with limit satisfying $\langle |H(se^{i\theta})|\rangle\le2s^p$ for every $s>0$. Each harmonic mode of degree $k$ has coefficient bounded by $O(s^{p-k})$; sending $s$ either to zero or infinity kills every mode since $p$ is nonintegral. This contradicts (6).

For fixed nonintegral $0<p<\lambda$ we similarly have
$$
 D_j(y)-D_j(x)\ge p(y-x)-C\qquad (y\ge x\ge b'_j)
 \tag{8}
$$
after increasing the cutoffs. Indeed $G_j(t)\to+\infty$ as $t\to\infty$ for each sufficiently large $j$, so take $b'_j>b_j+j$ such that $G_j(x)>\max_{[b_j,b_j+j]}G_j$ thereafter. At hypothetical violations of unbounded size maximize $G_j$ on $[b_j,y_j]$. Now $u_j-b_j\ge j$, and $y_j-u_j\to\infty$ by monotonicity and the deficit at $y_j$. This gives the same impossible limit.

Choose $p_+>\lambda$ and, if $\lambda>0$, $0<p_-<\lambda$, nonintegral, so close that the only possible integer between them is $\lambda$ itself. For all sequences of radii beyond the corresponding cutoffs by at least $j$ in logarithmic radius, (7) gives regularity and
$$
 \langle |H(se^{i\theta})|\rangle\le
 \begin{cases}
  2e^C s^{p_+}&(s\ge1),\\
  2e^C s^{p_-}&(0<s\le1,\ \lambda>0)
 \end{cases}
$$
by (6)–(8). For $\lambda=0$, $p_+<1$ already gives a contradiction. In the other cases the same mode argument forces $\lambda=m$ a positive integer, and
$$
 H(z)=\pi\operatorname{Re}(\beta z^m),\qquad |\beta|=1 .
 \tag{9}
$$
Here the mean positive part of a cosine is $1/\pi$. Also $\rho_j\to m$, since (7) applies to every fixed nonintegral $p>m$.

We spell out a uniform consequence. Beyond the last cutoffs just described, for **all** $R$ we may choose a phase $\beta_R$ so that, with $T=T_j$, $f=f_j$, $L_R=T(R)$ and
$$
 U_R(t,\theta)=L_R^{-1}\log|f'(Re^{t+i\theta})|,
 \qquad P_R(t,\theta)=\pi e^{mt}\Re(\beta_R e^{im\theta}),
$$
the following errors tend to zero as $j\to\infty$, uniformly in $R$:

1. $T(sR)/L_R-s^m$ on $1/4\le s\le 10$;
2. the angular $L^1$ error of $U_R-P_R$ uniformly for $|t|\le1/2$, and the total variation of the distributional Laplacian of $U_R$ on that cylinder;
3. $\displaystyle\int_{-1/2}^{1/2}\sup_\theta|U_R-P_R|\,dt$ and $\displaystyle\int_0^{2\pi}\sup_{|t|\le1/2}|U_R-P_R|\,d\theta$.

Indeed any failure along a sequence contradicts (4)–(6) and (9), taking $\beta_R$ equal to the limiting phase along that subsequence. For item 3 use (5): the negative logarithm near a pole or zero is bounded above, after truncation to its positive part, by $\log^-(|e^t-|a||)$ on circles, or by $C+\log^-|\sin(\theta-\arg a)|$ on rays ($a=0$ is harmless). Both bounds have uniformly bounded integrals in the remaining parameter. We use $\log^-u=\max(0,-\log u)$. In particular
$$
 \beta_{sR}-\beta_R=o(1)\qquad (1\le s\le e^{1/4}),
 \tag{10}
$$
by comparing the angular profiles on the common circle of radius $sR$ using items 1–2.

## 4. Cutting out the residual values

Fix $h>0$ sufficiently small in terms of $m$, and take $j$ sufficiently large in terms of $m,h$. Keep this function $f=f_j$ fixed. Work at the geometric sequence $R_n=e^{nh}$, for all sufficiently large $n$. At scale $R=R_n$ abbreviate $L=L_R$, $\tau=L^{-1/2}$ and $P=P_R$. We claim we can choose $0<t_n<h/4$ such that on the full circle of radius $r_n=R e^{t_n}$

* $|U_R(t_n,\theta)-P(t_n,\theta)|\le h^2$;
* $\{\,\theta:U_R(t_n,\theta)<-\tau\,\}$ consists of exactly $m$ open arcs, one about each angular minimum of $P$;
* $|f'/f|\le C_m L^3$ there, away from any divisor, and in fact the circle avoids zeros and poles of $f$.

The first property fails on a set of $t$ of length $o_j(1)$ for fixed $h$ by item 3. For the last, use (2) with $a=0$, $A=2$, and item 1. For large $n$, $M=O_m(L)$; excluding disks of radius $R/L^2$ about the $O_m(L)$ divisor points costs $O_m(1/L)$ in either the $t$ or angular projection on $|t|\le 1/2$. This gives the asserted bound off these disks.

The middle property is where the single-crossing argument is needed. We use the following precise variant of [the local estimate, §§2–4](../eremenko-single-crossing/PROOF.md). In the planar square $Q_1$, for a function $w$ harmonic plus finitely many signed log singularities, if
$$
 E=\|w-x\|_{L^1(Q_1)}+\|\Delta w\|(Q_1)
$$
is small, the single-crossing conclusion (1) there holds except on a transverse set of outer length $O(E)$. Indeed use the signed Laplacian in the representation and the field, its total variation for projected densities and all absolute estimates, and split into positive and negative parts for the weak bound. The assumed variation bound replaces the subharmonic cutoff argument, and all identities hold on admissible rows, which meet no singularities in the smaller square. No other step uses positivity.

At each angular zero $\theta_0$ of $P$ use the square
$$
 t=4h\,y,\qquad \theta=\theta_0\pm4h\,x,\qquad
 w(x,y)=\frac{U_R(t,\theta)+\tau}{4\pi mh}.
$$
Choose the sign giving positive $x$ derivative of the model. By Taylor expansion its normalized profile is $x+O_m(h)$ on $Q_1$. By item 2 and the smallness of $\tau$, for fixed $h$ and sufficiently large $j,n$ the remaining errors in $E$ are at most $h$ (area rescaling costs a fixed power of $1/h$; planar Laplacian mass is invariant under domain dilation before dividing by $4\pi mh$). Thus each of the $2m$ crossings costs only $O_m(h^2)$ in exceptional **$t$-length**. On the rest of the circle, outside the angular intervals $|\theta-\theta_0|\le2h$, $|P|\ge c_m h$ for $0<t<h/4$. The first property and $\tau=o(1)$ give the correct signs there. The intervals are disjoint for small $h$. Choosing $h$ so the total $O_m(h^2)$ is below $h/8$, then $j,n$ large, proves the claim.

Label the negative centers (angular minima) $\alpha_{n,i}$, $1\le i\le m$, matching consecutive generations by closest angles. By (10) the angular change is less than $h$; use the same matching for the positive centers. Join the center on $r_n$ to its successor on $r_{n+1}$ by an arc, a radial segment, and an arc, using a ray within $h$ of the first center on which
$$
 \sup_{|t|\le1/2}|U_R(t,\theta)-P(t,\theta)|\le h^2 .
$$
Such a ray exists for each center by item 3, and we can also exclude the divisor disks used for $f'/f$ at scale $R$. Both circular pieces have angular length at most $2h$, and all the connecting paths have length $O_m(R_n)$.

On the paths about the negative centers we have
$$
 |f'|\le \exp[-(\pi-C_m h)L_{R_n}]
 \tag{11}
$$
by the angular and radial estimates (use the next profile on the second circle, and $L_{R_{n+1}}\ge L_{R_n}$). On the positive paths the reverse bound with positive exponent holds. There $|f'/f|\le C_m L_{R_n}^3$ since the next characteristic is comparable. Thus $|f|\to\infty$ along the concatenation of any such sequence of positive paths.

The negative paths give limits $a_i\in\mathbb C$ satisfying
$$
 |f(r_n e^{i\alpha_{n,i}})-a_i|
 \le C_{m,h}R_n\exp[-(\pi-C_m h)L_{R_n}].
 \tag{12}
$$
Indeed by item 1, $L_{R_{n+1}}/L_{R_n}\ge1+h/2$ for $j$ sufficiently large. Hence the successive length times bound estimates from (11) sum to at most a constant times the first, proving convergence along the full paths. Recall also that $\mu_j>1/2$ now, so $\sqrt L/\log R\to\infty$.

**No other finite value can be deficient.** Fix any finite deficient $a$. On every sufficiently late chosen circle, $m(r_n,1/(f-a))\ge c_a L$ by the first main theorem. But $m(r_n,f'/(f-a))=o(L)$ by (3) and item 1 for the fixed $f,a$. Consequently some point on the circle has simultaneously
$$
 |f-a|\le e^{-c_a L/2},\qquad |f'|< e^{-\sqrt L}.
$$
Otherwise the mean of $\log^+(1/|f-a|)$ would be at most $c_a L/2+\sqrt L+m(r_n,f'/(f-a))$. By the middle property of the chosen circle, this point can be joined to a negative center **on the circle** with $|f'|\le e^{-\sqrt L}$ all the way. Thus the distance from $a$ to the fixed list of limits is at most
$$
 e^{-c_a L/2}+2\pi r_n e^{-\sqrt L}+
 C_{m,h}R_n e^{-(\pi-C_m h)L}=o(1).
$$
This proves exact inclusion. The circles and limits were chosen independently of $a$, with no lower bound on its deficiency.

## 5. Mass of the centers

For completeness, the same paths give the approximate multiplicities. On the model negative half-wave $|\theta-\alpha_{n,i}|\le\pi/(2m)$, write $q=\cos(m(\theta-\alpha_{n,i}))$. From the first property of the chosen circle, every point of the angular arc from $\theta$ to $\alpha_{n,i}$ has
$$
 \log|f'|\le (-\pi q+h^2)L.
$$
Combining the integral along this arc with (12) gives
$$
 \log^+\frac{1}{|f(r_ne^{i\theta})-a_i|}
 \ge (\pi q-C_m h)L-O_{m,h}(\log R_n+1).
$$
The half-waves are disjoint up to endpoints, and the normalized integral of $\pi q$ over one is $1/m$. If $a$ occurs $k$ times this gives
$$
 \frac{m(r_n,1/(f-a))}{T(r_n)}
 \ge \frac{k}{m}-O_m(h)-o_n(1)
$$
since $T(r_n)/L\le1+O_m(h)$ for $j$ sufficiently large. Between consecutive chosen radii use monotonicity of $N(r,a;f)$, the first main theorem, and $T(r_{n+1})/T(r_n)\le1+O_m(h)$ to obtain $\delta(a)\ge k/m-O_m(h)$. Thus each entry is deficient for small enough $h$, and the reverse estimate with error $O_m(h)+\varepsilon_j$ follows from the defect relation and $\delta(\infty)>1-\varepsilon_j$.

Finally, if the theorem failed for fixed $B,\eta$, start with counterexamples with $\varepsilon_j\downarrow0$ and pass to the subsequence in §3. Choose $h$ small enough for the argument and the prescribed accuracy, then $j$ sufficiently large and finally all large $n$. The conclusions above contradict the choice of the counterexamples.
