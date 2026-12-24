# A positive small-ramification threshold

Research draft, companion to [the near-maximal-sum theorem](MEROMORPHIC.md). We replace the hypothesis on the sum of deficiencies by a geometric one. Notation for the characteristic, orders and ramification count is as in that note.

**Theorem.** Given $B<\infty$ and $\eta>0$, there is $\varepsilon>0$ such that for every transcendental meromorphic $f$ on the plane
$$
 \mu\le B,\qquad \limsup_{r\to\infty}\frac{N_{\rm ram}(r)}{T(r,f)}<\varepsilon
 \quad\Longrightarrow\quad
 \sum_a\delta(a,f)>2-\eta .
 \tag{1}
$$
By choosing $\varepsilon$ still smaller, one obtains **all** the conclusions of the near-maximal-sum theorem: in particular at most $n$ deficient values, all asymptotic, with $n$ the nearest integer to twice the lower order, and approximate multiplicities on a cyclic list of length $n$.

[Eremenko, *Meromorphic functions with small ramification* (1993)](https://www.math.purdue.edu/~eremenko/dvi/smallram.pdf) proved the exact zero-limsup case and the equivalence with deficiency sum two under finite lower order. See also [Drasin's 1994 ICM survey, Theorem 3](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1994.2/ICM1994.2.ocr.pdf#page=128) and, on growth with a vanishing relative inflection count, [Eremenko–Zhang](https://arxiv.org/abs/2609.38032). Our claim is about a **fixed positive** threshold, with the lower order bounded in advance. It does not follow by applying the zero-limsup theorem to the individual functions.

We adapt Eremenko's §§2–3 limit argument, using the spherical metric and moving targets, and retaining his potential-theoretic Lemmas 4 and 6. We detail how the limiting harmonic sectors arise, including the connectedness and saturation steps; there is no given large collection of deficient targets. The final step turns approximate sectors into genuine deficiencies using paths in the original functions.

## 1. Regular sequences and arbitrary moving targets

Assume counterexamples $f_j$ to (1) with $\varepsilon_j\downarrow0$, and pass to $\mu_j\to\lambda\in[0,B]$. Use the definitions of $F=-\log f^\#$, $p_a=-\log[f,a]$, spherical area measure $\sigma$ and $\mathcal L=\Delta/(2\pi)$ from [the companion, §2](MEROMORPHIC.md). In particular
$$
 \mathcal L F=2\sigma-\nu_{\rm ram},\qquad
 \mathcal L p_a=\sigma-\nu_a,\qquad
 \langle F\rangle_r=2T(r)-N_{\rm ram}(r)+O_f(1),
$$
where $\langle\cdot\rangle_r$ is angular mean. Take regular sequences as there: log radii $\log R_j$ exceeding suitable cutoffs $b_j$ by amounts tending to infinity, with $T_j(sR_j)/L_j$ bounded for each fixed $s>0$, $L_j=T_j(R_j)$. The cutoffs ensure $\log R_j=o(L_j)$, $N_{\rm ram}(r)\le2\varepsilon_j T_j(r)$ for $r\ge e^{b_j}$, and the fixed-function constants below are $o(L_j)$.

Here we need estimates **uniform in every spherical target** $a$, allowed to depend even on $R_j$. For $r=sR_j$ with $s$ in a fixed compact subinterval of $(0,\infty)$,
$$
 \langle p_a\rangle_r\le T_j(r)+o(L_j),\qquad
 \nu_a(\overline B_r)=O(L_j),\qquad
 \langle(p_a-F_j)^+\rangle_r=o(L_j).
 \tag{2}
$$
To prove this, choose two fixed domain points with distinct images for $f_j$. At one of them, denoted by $w$, $p_a(w)\le C_j$ independently of $a$. In Poisson–Jensen about the origin evaluated at $w$ we have
$$
 \langle P_{r,w} p_a\rangle_r+
 \int_{B_r} G_r(w,z)\,d\nu_a(z)
 =
 p_a(w)+\int_{B_r}G_r(w,z)\,d\sigma_j(z),
 \quad
 G_r(w,z)=\log\left|\frac{r^2-\bar w z}{r(z-w)}\right|.
$$
The boundary kernel is $1+O(|w|/r)$. The right side is at most $T_j(r)+o(L_j)$: subtract $\log(r/|z|)$ in the area integral. For $|z|\ge j(1+|w|)$ the difference costs $O(1/j)$ per unit mass, and $\sigma_j(B_r)=O(L_j)$ by the integrated area formula at $2r$. On the smaller disk the difference costs a fixed constant depending on $j,f_j,w$ after integration since spherical area has smooth density there. In choosing $b_j$ absorb those constants and require both domain points to have modulus $\le e^{b_j}/j^2$. This proves the first bound. Applying the same argument at $2r$ gives the second since its Green kernel is bounded below on $\overline B_r$ for large $j$.

For the last bound rotate the sphere so $a$ becomes zero, writing $g$ for the rotated function. Then $f_j^\#/[f_j,a]\le |g'/g|$ and $|\log|g||\le p_a+p_{a^*}$, $a^*$ the antipode. The first two bounds control the absolute boundary log and the number of zeros and poles on every needed surrounding scale. Thus differentiated Poisson–Jensen as in [(2)–(3) of the near-∞ proof](PROOF.md) gives $m(r,g'/g)=O(\log(2+L_j))$. This proves (2), including at radii containing divisor points by the integrable bounds or continuity of circular means.

Set $U_j(z)=F_j(R_jz)/L_j$. Along any regular sequence there is a subsequence on which $U_j\to U$ locally in $L^1$, with the stronger projected convergence (5) of the companion. The proof there uses just uniform local variation of the charges and bounded absolute circular means on fixed surrounding circles. Both hold here: the normalized ramification term tends to zero on compact disks, the normalized area mass is bounded, and $\langle F_j^-\rangle_r=o(L_j)$ by (2). Thus $U$ is nonnegative subharmonic and
$$
 \langle U\rangle_s=2\lim_j T_j(sR_j)/L_j,\qquad \langle U\rangle_1=2 .
 \tag{3}
$$
For any sequence of targets $a_j$, we can extract further so $p_{a_j}(R_jz)/L_j\to w_*$ in the same senses. We have pointwise, taking the subharmonic representatives as in the companion,
$$
 0\le w_*\le U,\qquad U-2w_* \text{ subharmonic},\qquad
 \langle w_*\rangle_s\le\tfrac12\langle U\rangle_s .
 \tag{4}
$$
Indeed (2) gives the inequalities and the signed charge formula leaves only a nonnegative limit for $\mathcal L(U-2w_*)$.

Necessarily $U(0)=0$. Otherwise let $c=U(0)>0$. For sufficiently small $s$ the angular mean of $U$ is at most $1.1c$, and on some such circle $U_j\ge0.9c$ everywhere for all large $j$, after subselection. To see the latter, on small disks centered at zero the mean absolute deviation of $U$ from $c$ tends to zero by upper semicontinuity and submean. Its Riesz mass tends to zero too, as $U$ is finite. After rescaling and subtracting the log potential on twice the unit disk, the harmonic part is uniformly close to $c$ on the unit disk; on radii $[1/2,1]$ the integral of the supremum of the absolute potential is at most a constant times that mass by the projected log estimate in the companion. This gives a positive-measure choice of circles with $U>0.95c$, and projected convergence gives the assertion. The image of such a circle by $f_j(R_j z)$ has chordal diameter at most $2\pi sR_j e^{-0.9c L_j}$. Taking $a_j$ on that image gives $\langle w_*\rangle_s\ge0.9c$, contrary to (4).

## 2. Components and transporting a target

We will be considering limits with $\langle U\rangle_s=O(s^{p_+})$ at infinity, $p_+>0$. Then $U(z)=O(|z|^{p_+})$ there by submean. It is nonconstant by (3) and $U(0)=0$. For $t\ge0$ let $E_t=\{U>t\}$, using ordinary connected components. This set is not yet known to be open.

Pass to a subsequence for which on almost every horizontal and almost every vertical line $U_j\to U$ uniformly on compact line segments. This follows by the same truncated-potential proof as the projected convergence in the companion: in a fixed box the omitted kernel $\log^+(d/|z-a|)$ costs $O(d)$ in integral of supremum in either coordinate order. Most lines in either direction are also uniformly close to $U(z_0)$ in small squares centered at any fixed $z_0$, by the small local mass and mean deviation argument above using lines in place of circles. More precisely the fraction of lines where the supremum deviation exceeds any fixed positive tolerance tends to zero. Thus each $z_0\in E_t$ is inside arbitrarily small axis-parallel rectangles on whose **boundaries** $U$ is uniformly above $t$ and $U_j$ converges uniformly. Call these good rectangles. Their sides may be chosen on lines from any prescribed sets of full measure.

We give some details on connectivity.

* Each $z_0\in E_t$ belongs to a compact connected subset of $E_t$ reaching the boundary of any sufficiently large disk about the origin. Indeed for $t<t'<U(z_0)$ consider the compact set $\{U\ge t'\}$ in the closed disk. If the component of $z_0$ misses the boundary, the component–quasicomponent theorem for compact spaces gives a relatively clopen neighborhood of that component missing the boundary. Surround that compact neighborhood by an open set compactly in the disk with boundary disjoint from $\{U\ge t'\}$, contradicting the maximum principle.
* In particular all points of $E_t$ inside a good rectangle belong to the component containing its boundary. Hence components are relatively open in $E_t$. Also **all good rectangles enclosing a given point of $E_t$ have their boundaries linked by a finite chain of intersecting good boundaries**. Indeed take the compact connected set just constructed extending beyond both rectangles. Cover it by the interiors of finitely many good rectangles of diameter less than half the smaller of the two original diameters. Discard contained rectangles. The remaining cover has connected intersection graph, taking only rectangles meeting the connected set. If two interiors meet and neither rectangle contains the other, their boundaries meet. The cover also links to both original boundaries, since the connected set crosses them and no small rectangle contains either original boundary. This proves the chain assertion.
* The boundary-chain class of a point, defined using any good rectangle enclosing it, is therefore locally constant relative to $E_t$, hence constant on each component. In particular any two points in one component remain in a common component of $E_{t'}$ for **some** $t'>t$: use the strict margin on the finitely many boundaries of a chain and at the two points, and the preceding compact-connected-set argument to link the points to those boundaries.

For each component $E$ of $E_t$, $(U-t)^+$ on $E$ and zero elsewhere defines a nonnegative subharmonic function. Near each point of $E_t$ this is either $(U-t)^+$ or zero by relative openness; at other points use upper semicontinuity and nonnegativity. This function is unbounded by Liouville since it vanishes at zero. Thus each component contains at least one component at any higher level.

The number $q(t)$ of components is consequently nondecreasing and
$$
 q(t)\le \max(1,2p_+).
 \tag{5}
$$
Here the disjoint component energy proof of [§4 of the companion](MEROMORPHIC.md) works for nonnegative locally bounded subharmonic functions even without continuity: apply the cutoff energy estimate first to smooth nonnegative subharmonic mollifications (the Laplacian term has favorable sign), obtaining local $W^{1,2}$. By strong local $W^{1,2}$ convergence the inequality $I(r)\le\int_{\partial B_r}v\,\partial_r v$ then holds at almost every radius by subselection and Fubini. For any finite collection of at least two components, each energy $I(r)$ is positive for large $r$, hence on almost every such circle each trace is nonzero. Their continuous angular Sobolev representatives have disjoint positive arcs by almost-everywhere disjointness. The same interval Dirichlet inequality and logarithmic integration give (5).

For some $t_0>0$ we have $q(t_0)=q(0)=q$. Indeed $q(t)$ is constant for small strictly positive $t$. If that constant exceeded $q(0)$, two components at one such level would lie in the same component of $E_0$. By the last chain property they would merge at a smaller positive level, impossible since all components there have higher-level descendants.

Write $E^1,\ldots,E^q$ for the components of $E_0$. Fix an index $i$. Choose a good rectangle at level $t_0$ with boundary in $E^i$, and a point $z_*$ on that boundary. Take $a_j=f_j(R_j z_*)$ and extract as in (4), writing $w_i$ for the limit. We claim
$$
 w_i(z)=U(z)\quad (z\in E^i,\ U(z)<t_0).
 \tag{6}
$$
Indeed for any $0<t<U(z)$ this point and $z_*$ belong to the same component of $E_t$, by equality of the counts. The boundary of any good enclosing rectangle at level $t$ is linked to the anchor boundary by a finite chain (at $z_*$ first take a small good rectangle containing that point and crossing the anchor boundary). Along the chain the spherical speed of $f_j(R_j\cdot)$ is eventually bounded by $R_j e^{-tL_j}$, so the normalized proximity to $a_j$ on the linked boundary has lower limit at least $t$. To pass to $z$, choose the enclosing rectangles using also lines with uniform convergence of the proximities (after subselection), and with $w_i$ uniformly close to $w_i(z)$ on their boundaries. This is possible by the same projected estimates for the two locally bounded subharmonic functions $U$ and $U-2w_i$. The anchor remains good for $U$ and does not need convergence of the proximities there. Hence $w_i(z)\ge t$, proving (6). The argument works for every $i$ and for **any** $t_0$ with $q(t_0)=q$.


## 3. The exponent constraint near zero

Write $v_i=U{\bf1}_{E^i}$, so each $v_i$ is subharmonic by §2. Let $O=\{U<t_0\}$, an open set. On $O$ the functions
$$
 s_i=U-2v_i
$$
are subharmonic. At a point of $E^i\cap O$, by relative openness and (4), (6), we have $s_i=U-2w_i$ throughout a neighborhood. At a point of another component in $O$ we have $s_i=U$ locally. Finally, at a zero of $U$, $s_i$ is continuous there because $|s_i|\le U$, and satisfies the submean inequality since in $O$ we have $s_i\ge U-2w_i$ with equality at that zero. Thus $E^i\cap O=\{s_i<0\}\cap O$ is open, $U$ is harmonic on it and $U$ is continuous on $O$.

Consider the component $D$ of $O$ containing zero. It is simply connected by the maximum principle inside Jordan curves. The function $U$ cannot vanish identically in $D$. This is clear if $D=\mathbb C$; otherwise a finite boundary point $y$ has $U(y)\ge t_0$ and there is a small rectangle around $y$ whose boundary misses zero and has $U>t_0/2$, with zero outside the rectangle. That boundary must meet $D$ by connectedness. At least two of the $v_i$ are nonzero on $D$, since otherwise $U,-U$ are subharmonic on $D$, impossible by $U\ge0$ and $U(0)=0$.

The sets $D_i=E^i\cap D$ when nonempty are **connected**, by [Eremenko, Lemma 4, p. 1202](https://www.math.purdue.edu/~eremenko/dvi/smallram.pdf#page=10): precisely an ordinary component of the strict positivity set of a plane subharmonic function intersected with a component of a positive sublevel set. These are the disjoint supports in his sense (nonzero sets) of the nontrivial $v_i|_D$. Their Riesz measures $\mu_i=\mathcal L v_i$ on $D$ satisfy
$$
 \sum_i\mu_i=\mathcal L U\ge 2\bigvee_i\mu_i
$$
by subharmonicity of $s_i$. This is (42) in [Eremenko, Lemma 6, p. 1208](https://www.math.purdue.edu/~eremenko/dvi/smallram.pdf#page=16). That lemma gives $U\circ p=|H|$ on a two-sheeted branched cover $p$ of $D$, with $H$ harmonic, finitely many branch points and vanishing order at least three at each ramification point.

Consequently on a small disk centered at zero
$$
 U(\zeta^2)=|H_0(\zeta)|,
$$
with $H_0$ nontrivial harmonic vanishing to order $m\ge2$ at zero. If the cover is unramified there take one local lift and precompose by squaring; in the ramified case take the local parameter of the covering. Nontriviality follows by uniqueness of harmonic continuation and the fact that each component of the finite branched cover projects onto $D$. By the leading harmonic term, $\langle U\rangle_s\asymp s^{m/2}$ near zero, and there are $m$ local positive sectors separated by analytic nodal arcs through zero (the $2m$ sectors upstairs are paired by $\zeta\mapsto-\zeta$).

Distinct sectors have distinct labels $i$. Otherwise take a short radial segment from zero inside each of two such sectors. Connect the outer ends by a simple arc in the connected open set $D_i$. Trimming to the last contact with the first segment before the first meeting with the second gives a Jordan curve in $D_i\cup\{0\}$ using subsegments starting at zero. Its interior lies in $D$ by simple connectivity. Some point of a separating nodal arc other than zero lies inside: either angular gap between the two radial segments contains such a nodal direction, and the connecting arc stays a positive distance from zero. But $s_i$ is nonpositive on the boundary, zero at that interior point, and strictly negative on the boundary except at zero, contradicting the strong maximum principle and continuity.

Hence whenever also $\langle U\rangle_s=O(s^{p_-})$ at zero we have
$$
 2p_-\ \le\ m\ \le\ q\ \le\ 2p_+,\qquad m\in\mathbb Z,\quad m\ge2 .
 \tag{7}
$$
The last two inequalities and $m\ge2$ require only the bound at infinity.

## 4. Saturation and uniform sector profiles

There is no regular sequence with limiting ratios $\lim_j T_j(sR_j)/L_j\le s^p$ at all fixed $s>0$ if $p>0$ and $2p\notin\mathbb Z$, by (3), (7) with $p_-=p_+=p$. This is exactly the obstruction needed for the elementary peak selection in [§4, (9)–(10) of the companion](MEROMORPHIC.md). Thus, for fixed non-half-integral $p_+>\lambda$ and, if $\lambda>0$, $0<p_-<\lambda$ also non-half-integral, on all sufficiently late radii $y\ge x$ in log coordinates,
$$
 p_-(y-x)-C\le \log T_j(e^y)-\log T_j(e^x)\le p_+(y-x)+C,
$$
omitting the lower bound for $\lambda=0$. Here $C$ is uniform in $j$ large enough and the lower cutoffs may depend on $j$. Every sequence of log radii exceeding those cutoffs by at least $j$ is regular, and (3) gives the growth bounds required for (7). In particular $\lambda=0$ is impossible by taking $p_+<1$. Taking both exponents sufficiently close to $\lambda$ shows
$$
 \lambda=m/2\ge1,\qquad q=m .
$$
Take $p_+-p_-<1/4$. Since $q(t)$ is nondecreasing and $q(t)\le 2p_+<m+1$, it is constant for **all** $t\ge0$. Thus (6) can be used with arbitrarily large $t_0$, possibly changing targets. Since $s_i=U-2v_i$ does not depend on those choices, §3 proves that $s_i$ is subharmonic on the whole plane.

Now $U$ is continuous everywhere, the $m$ positive components are open and simply connected (use $s_i<0$ and the maximum principle inside Jordan curves), and $\sum\mathcal L v_i\ge2\bigvee\mathcal L v_i$ globally. As in [§4 of the companion](MEROMORPHIC.md), [Eremenko–Sodin, Theorem 2 and Lemma 1](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf#page=2) give first equality of these measures and then, using the two growth bounds and normalization (3),
$$
 U(se^{i\theta})=\pi s^\lambda |\cos(\lambda(\theta-\theta_0))|.
$$

By the same subsequence contradiction as in [§5 of the companion](MEROMORPHIC.md), at every sufficiently late radius $R$ for $f=f_j$, $L=T_j(R)$, we can choose a phase $\theta_R$ such that, in $z=e^{t+i\theta}$, $|t|\le 1/2$,
$$
 \frac{F_j(Rz)}{L}= P_R(t,\theta)+o_j(1),
 \qquad P_R(t,\theta)=\pi e^{\lambda t}|\cos(\lambda(\theta-\theta_R))|,
 \tag{8}
$$
where the error tends to zero uniformly in $R$ in each of the three projected norms (5) there. Also $T_j(sR)/L=s^\lambda+o_j(1)$ uniformly on $1/4\le s\le 10$. For $1\le s\le e^{1/4}$ the $m$ centers (angles of maxima) for $R$ and $sR$ match up to $o_j(1)$ uniformly, by angular $L^1$ comparison on the common circle of radius $sR$. Only the unlabelled profiles are being used.

## 5. Returning to actual deficiencies

Fix $0<h\ll_m1$ and then $j$ sufficiently large, keeping $f=f_j$ fixed. For all sufficiently large integers $\ell$ write $R_\ell=e^{\ell h}$, $L_\ell=T_j(R_\ell)$. Choose circles
$$
 r_\ell=R_\ell e^{t_\ell},\qquad 0<t_\ell<h/4,
$$
on which the error in (8) is uniformly at most $h^2$, by the second projected norm. Match the centers $\alpha_{\ell i}$, $1\le i\le m$, to their successors with angular displacement at most $h$. For each such center the third projected norm gives a ray within angular distance $h$ of it on which (8) has error at most $h^2$ throughout $0\le t\le2h$.

Connect $r_\ell e^{i\alpha_{\ell i}}$ to $r_{\ell+1} e^{i\alpha_{\ell+1,i}}$ along short arcs of the two good circles and the intervening segment on that ray. The path has length $O(R_\ell)$ and on all of it
$$
 f^\#\le \exp[-(\pi-C_m h)L_\ell].
$$
Indeed the ray and first arc use the $\ell$-th profile; the final arc uses the next profile and $L_{\ell+1}\ge L_\ell$. By the uniform ratios, $L_{\ell+1}/L_\ell\ge 1+h/2$. Consequently the concatenated paths have asymptotic values $a_i$ in the sphere, allowing repetitions, and the chordal distance from the $\ell$-th center image to $a_i$ is at most
$$
 C_{m,h} R_\ell \exp[-(\pi-C_m h)L_\ell],
$$
by summing the path bounds (the ratio of successive bounds tends to zero).

On the angular interval about $\alpha_{\ell i}$ of length $\pi/\lambda$, put $b=\cos(\lambda(\theta-\alpha_{\ell i}))\ge0$. From $\theta$ to the center along this good circle $f^\#\le\exp[-(\pi b-h^2)L_\ell]$. Hence by the triangle inequality
$$
 p_{a_i}(r_\ell e^{i\theta})\ge (\pi b-C_m h)L_\ell-O_{m,h}(\log R_\ell).
$$
The $m$ intervals have disjoint interiors. The normalized angular integral of $\pi b$ over one is $1/\lambda=2/m$. Thus if a value $a$ occurs $k$ times, $\langle p_a\rangle_{r_\ell}\ge(2k/m-O_m(h))L_\ell$ for all large $\ell$ since $\log R_\ell=o(L_\ell)$ for this fixed transcendental function. The uniform ratios give $T_j(r_{\ell+1})/L_\ell\le1+C_m h$. Applying the first main theorem and using monotonicity of $N(r,a;f)$ between $r_\ell$ and $r_{\ell+1}$ gives
$$
 \delta(a,f)\ge 2k/m-O_m(h).
$$
The first main theorem's additive constant here need not be uniform in the limiting value or in $j$; those are fixed before $\ell\to\infty$. Summing over the distinct values gives total deficiency at least $2-O_m(h)$, contradicting the counterexamples for sufficiently small $h$. This proves (1). All residual-exclusion assertions then follow by the separate near-maximal-sum theorem.
