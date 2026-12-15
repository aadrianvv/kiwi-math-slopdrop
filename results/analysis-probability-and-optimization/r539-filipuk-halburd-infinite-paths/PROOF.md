# Algebraic branch points accumulating at every time along paths of infinite length

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r539.md). This is not peer review or formal verification.

[Filipuk and Halburd, Theorem 2(4) and the end of §5](https://arxiv.org/pdf/0804.2859#page=20) ask whether the accumulation in that theorem can actually occur for $y''$ polynomial in $y$. [Shimomura, p. 582](https://www.jstage.jst.go.jp/article/tmj/60/4/60_4_581/_pdf#page=2) asks about non-algebraic movable singularities defined by infinite-length curves for two specific families. We give an affirmative answer in both families in their higher-degree quasi-Painlevé ranges. Smith already constructed infinite-path accumulation for $y''+4y^3y'+y=0$ [as described in Filipuk–Halburd, (4) and §4](https://arxiv.org/pdf/0804.2859#page=18). That equation contains $y'$ and lies outside the polynomial-acceleration class here. We claim no first example across all equations.

## 1. Result

On a connected open set $\Omega\subset\mathbb C$ consider
$$
 y''=L y^n+\sum_{i=0}^{n-1} a_i(z)y^i,\qquad L\ne0 \text{ constant},\quad n\ge4,\quad n\ne5 .
 \tag{1}
$$
The coefficients are analytic. Assume at least one is nonconstant, and write $j$ for the largest such index. Assume
$$
 j+1<\frac{n-1}{2}.
 \tag{2}
$$

**Theorem.** At any initial time there is a nonempty open set of initial data with the following property, shared also by all data $y=0$, $|y'|$ sufficiently large there. For each such germ and **every** $T\in\Omega$:

* There is analytic continuation along a continuous curve tending to $T$, piecewise analytic on compact initial parts, of infinite length. Its terminal cluster set of $y$ is the whole Riemann sphere. In particular this is not a regular or algebraic endpoint of that continuation.
* Along that same curve there are points arbitrarily far along it from which a straight segment ends at an actual movable algebraic branch point. The segments tend to $T$ and the branch points can be taken pairwise distinct, different from $T$.
* The germ also has an unbounded set of **regular** continuation values at $T$ itself, via finite-length paths.

Curves of continuation need not be simple. The path in the first assertion may be taken to avoid $T$ except for a possible initial occurrence. The branch followed at any marked point is specified by the preceding part of the path. There is no claim that all these singularities lie on one single-valued branch on a plane domain.

In particular take $\Omega=\mathbb C$ and either of Shimomura's equations
$$
 y''=\frac{2(2k+1)}{(2k-1)^2}y^{2k}+z,\qquad k\ge2,
 \qquad\text{or}\qquad
 y''=\frac{k+1}{k^2}y^{2k+1}+zy+\alpha,\qquad k\ge3,\quad\alpha\in\mathbb C.
$$
These are (1.3) and $(E_k)$ in the cited article. We do not include the classical first and second Painlevé equations or the logarithmic case $(E_2)$. [Shimomura (2007), Theorem 2.5](https://link.springer.com/content/pdf/10.1007/s10231-006-0004-3.pdf#page=5) for the even degree family and [Shimomura (2008), Theorem 1.4](https://www.jstage.jst.go.jp/article/tmj/60/4/60_4_581/_pdf#page=3) for the odd degree family already give, for each prescribed finite multiplicity, a family having at least that multiplicity. Here a single germ works for all targets and gives the infinite-path phenomenon as well. We use the hyperelliptic scaling behind that work but repeatedly return to a section, controlling both time and velocity.

## 2. The regular chart and the section

Put
$$
 M=n+1,\quad p=2/\gcd(2,n-1),\quad e=p(n-1)/2,\quad
 m=p+e,\quad D=2m=pM,\quad C=2L/M,\quad b_i=2a_i/(i+1).
$$
Writing $v=y'$ we have
$$
 E=v^2-Cy^M-\sum b_i(z)y^{i+1},\qquad E'=-\sum_{i=0}^j b_i'(z)y^{i+1}.
$$
At infinity use $y=h^{-p},\ \eta=h^m v$. Then
$$
 \eta^2=C+\sum b_i(z)h^{p(n-i)}+h^D E,\qquad
 \frac{dz}{dh}=-\frac{p h^{e-1}}{\eta},\qquad
 \frac{dE}{dh}=\frac p\eta\sum_{i=0}^j b_i'(z)h^{e-1-p(i+1)} .
 \tag{3}
$$
By (2) this system is analytic at $h=0$ for arbitrary initial center and finite initial $E$, on either square-root determination. Thus $z-z_*=h^e$ times an analytic unit with value $-p/(e\eta(0))$. Each such chart gives a convergent algebraic pole with ramification index $e>1$ since $\gcd(p,e)=1$. Together the charts give all leading coefficients in (6) of Filipuk–Halburd: the leading coefficient $c$ of $y$ has $c^e=(-p/(e\eta(0)))^p$, giving precisely $n-1$ choices as the sign and roots vary. These convergent series in powers of $(z-z_*)^{1/e}$ in particular satisfy their Theorem 2 hypotheses. Their finite-length conclusion is entirely consistent with what follows.

Use the section $y=0,\ v=s^{-m}$ at time $z$, with $s\ne0$ small. During one transport hold $s$ fixed and write
$$
 t=z+s^e X,\qquad U=s^p y,\quad V=s^m v,\quad K=s^D E.
$$
Initially $X=U=0,\ K=V=1$. We have
$$
 \begin{aligned}
 V^2&=K+C U^M+\sum b_i(t)s^{p(n-i)}U^{i+1},\\
 dX&=dU/V,\qquad
 dK=-\sum_{i=0}^j s^{e+p(n-i)} b_i'(t) U^{i+1}\,dX .
 \end{aligned}\tag{4}
$$
On the smooth compactification of $V_0^2=1+C U^M$ choose piecewise analytic closed paths based at $(0,1)$ avoiding infinity and $V_0=0$, and set
$$
 P=\oint \omega,\qquad Q=\oint U^{j+1}\omega,\qquad \omega=dU/V_0 .
$$
The projection of each arc may be taken regular. Integrate (4) along the prescribed $U$-projection. Existence near the limiting lift and analytic dependence follow by the analytic ODE theorem on finitely many compact arcs, since $V_0\ne0$ there. In particular $dX/dU\ne0$, so these really are analytic continuations in time, ending back on $y=0$ with $s'=sK_{\rm end}^{-1/D}$ (root near one). For $d=p(n-j)$, $a=e+d$ one obtains
$$
 z'=z+s^e(P+o(1)),\qquad
 s'=s\big(1+s^a(c(z)Q+o(1))\big),\qquad c=b_j'/D .
 \tag{5}
$$
Indeed $K_{\rm end}=1-s^a(b'_j(z)Q+o(1))$. The time path has diameter and length $O(|s|^e)$, with length at least a positive multiple of $|s|^e$ for a nonconstant path by integrating $|dU/V|$. All estimates are uniform for $z$ in compact subsets and for any **fixed finite list** of paths, including fixed words of paths. Reversal negates both limiting periods.

## 3. Periods and transport to a target

The pairs $(P,Q)$ span $\mathbb C^2$ over $\mathbb R$. Indeed the two differentials are linearly independent and holomorphic: at infinity in $U=w^{-p}$ the respective initial powers of $w$ are $e-1$ and $e-1-p(j+1)$. A real linear relation would give a nontrivial complex combination whose real part has all periods zero, since cycles can avoid the forbidden finite set. Its real primitive on the compact surface would be harmonic and hence constant, impossible.

The subgroup of time periods $P$ alone is **dense** in $\mathbb C$. It is invariant under multiplication by $\xi=\exp(2\pi i/M)$ by rotation of $U$, so contains independent real directions. Were it discrete it would be a planar lattice, and rotation acting on this lattice would have integral trace $2\cos(2\pi/M)$, impossible for $M=5$ or $M\ge7$. Arbitrarily small periods and their rotations therefore give arbitrarily fine planar meshes.

Choose a finite list of horizontal paths (two with real-linearly independent $P$ and their reversals suffice). For a target $W$ and
$$
 |z-W|>A|s|^e
 \tag{6}
$$
one of these moves decreases the distance to $W$ by $\ge c_0|s|^e$, for fixed $c_0>0$, $A$ sufficiently large and $s$ small. Indeed some rotated vector $s^e P$ has projection at least a fixed positive multiple of $|s|^e$ toward the target, and the quadratic error in distance is $O(|s|^{2e}/|z-W|)$. Each move costs at most $C_0|s|^a$ in absolute log modulus change.

Consequently one can transport a sufficiently small section parameter along any fixed finite polygonal route inside $\Omega$, ending within $A|s|^e$ of its last vertex in terms of the **final** parameter. More precisely one uses (6) successively for the vertices; choose the route subdivided so that closed balls about each next vertex of radius twice the preceding step length lie in the required open set. The estimates then apply on a fixed compact neighborhood, including the $O(|s|^e)$ excursions. For a trip of bounded length and fixed number of legs, $O(|s_{\rm start}|^{-e})$ moves suffice while $|s|$ stays between half and twice its starting size. Their total log cost is $O(|s_{\rm start}|^{a-e})=o(1)$, so this temporary restriction holds by a first-exit argument. A starting point sufficiently close to the first vertex is harmless, by the same argument. In particular a section with $s$ arbitrarily small near one point can be moved into any prescribed neighborhood of another, with arbitrarily small final parameter. The same statements apply inside a punctured disk or any connected subdomain.

## 4. Shrinking while staying near one point

Fix $W$ with $c(W)\ne0$ and a compact disk neighborhood where $|c|$ is bounded above and below by positive constants. Starting with $|z-W|\le A|s|^e$ and $s$ sufficiently small, we construct indefinitely many stages, each returning to that bound, with
$$
 c_1 |s|^a\ \le\ \log |s|-\log |s_{\rm next}|\ \le\ C_1 |s|^a .
 \tag{7}
$$
For any large fixed $R$ there are four closed paths with
$$
 |P|\le B,\qquad Q\in\{R,-R,iR,-iR\}+\overline{B(0,B)}
$$
(one per choice), where $B$ is independent of $R$. Express the four desired pairs $(0,Q_{\rm desired})$ in a fixed real basis of period pairs and round coefficients to integers, using concatenation and reversal. Choose the path so that $\operatorname{Re}(s^a c(z)Q)$ is at most $-c_2R|s|^a$, with $c_2>0$ independent of large $R$. For this fixed list, (5) gives log modulus decrease at least $(c_2/2)R|s|^a$ for $s$ sufficiently small. The displacement of its **endpoint** is at most $(B+1)|s|^e$.

Now use horizontal moves until (6) fails. At most a fixed number $H$ are needed independently of $R$: the initial distance is at most $(A+B+1)|s|^e$, and each reset reduces it by at least $2^{-e}c_0|s|^e$ while parameters stay within the factor two. For any such fixed $H$, this comparability follows from (5) by decreasing the smallness threshold after fixing $R$. The total reset cost is at most $H C_0 2^a|s|^a$. Thus first choose $R$ large enough to dominate this bound and then $|s|$ small enough for all estimates. This proves (7), the upper bound there also following from the fixed finite list. Excursions throughout each full stage are at most $C_R|s|^e$.

In particular $|s_\ell|^{-a}$ grows by amounts bounded above and below by positive constants at successive stages. Thus $s_\ell\to0$, $z_\ell\to W$. The lengths of the stages sum to infinity, since each includes a nonconstant move of length at least $c_R|s_\ell|^e$ and $e/a<1$. We can stay in any designated neighborhood of $W$ by making the initial parameter small. Hence one can spend any desired **finite** length or more there and still obtain arbitrarily small parameters at sections approaching $W$.

At any given initial time a finite transport as in §3 to some fixed $W$ with $c(W)\ne0$ therefore permits arbitrary reduction of a sufficiently small starting $|s|$. This works uniformly for nearby initial section times. It applies to an open set of initial data at the given time: nearby data to any such simple zero with sufficiently large velocity have a nearby simple zero with still sufficiently large velocity by analytic dependence and the implicit function theorem.

## 5. Actual algebraic singularities and a single path

From each small section we can reach a branch point within time distance $O(|s|^e)$, the final approach being a straight segment. To see this, choose a fixed limiting path from $(0,1)$ to infinity, avoiding $V_0=0$ and entering the $w=U^{-1/p}$ chart. The finite part lifts by (4); near $w=0$ put $\eta=w^m V$. Here
$$
 \begin{aligned}
 \eta^2&=C+\sum b_i(t)s^{p(n-i)}w^{p(n-i)}+w^D K,\\
 dX/dw&=-p w^{e-1}/\eta,\quad
 dK/dw=(p/\eta)\sum_{i=0}^j s^{e+p(n-i)} b_i'(t)w^{e-1-p(i+1)} .
 \end{aligned}
$$
This system is regular on a fixed small disk for the nearby lifts by analytic dependence, since $\eta(0)\ne0$ at the limit. Thus $X-X(0)$ is $w^e$ times a unit. In a coordinate absorbing its $e$-th root, a radial segment maps to a straight time segment. The path can be completed within the chart by a regular arc to the beginning of such a segment and then by that segment to the algebraic pole. The entire approach is in a bounded scaled time region and of finite length. At the **beginning** of the segment we may instead reverse our approach to restore the initial section; this gives a regular excursion from which the singularity is accessible in exactly the straight-segment sense of Filipuk–Halburd.

Fix now any prescribed $T\in\Omega$. Take nested punctured disks about $T$ shrinking to it, and choose centers $W_\ell$ with $c(W_\ell)\ne0$ approaching $T$ so that $W_\ell$ lies in both the $\ell$-th and the next punctured disk. This is possible since $c$ is analytic and not identically zero. Use §§3–4 first to reach a sufficiently small section near $W_1$. Within the $\ell$-th punctured disk:

1. Apply §4 near $W_\ell$, staying also in the next punctured disk, for a finite length at least one. Continue to a section as close as needed to $W_\ell$ with as small a parameter as needed.
2. Make the regular out-and-back excursion just described, marking the point where the straight segment to the singularity would start. Also visit a prescribed finite value $u_\ell$ and return: in (4) simply follow the short path from $U=0$ to $s^p u_\ell$ and back, choosing $s$ sufficiently small for this fixed value. Take $u_\ell$ to have every sphere point as a subsequential limit.
3. Transfer to $W_{\ell+1}$ by §3 within the next punctured disk, ending ready to apply §4 there.

All requirements at each step require just a **positive** smallness threshold for the current $|s|$, which can be met by taking sufficiently many stages in step 1. In particular the excursions and straight segments fit in small balls about $W_\ell$ avoiding $T$, and the finitely many thresholds needed for the next transfer and start can be imposed before leaving. The initial finite route, if necessary, may be detoured around $T$ at regular visits: it consists of finitely many analytic arcs with regular local solution disks, and small replacements within these disks preserve its terminal germ. The construction can thus avoid $T$ apart from a possible initial point.

Concatenate these finite paths on successive parameter intervals tending to the endpoint. The paths tend to $T$, have infinite total length, and give every sphere value as a cluster value. The marked straight segments shrink toward $T$ and reach actual algebraic branch points different from $T$, necessarily distinct upon passing to a subsequence. This proves the first two assertions, without needing any general converse from a non-algebraic endpoint to accumulation.

## 6. Values at the target itself

Take a sequence of separate **finite** continuations from the original germ by §§3–4 to sections with $s\to0$ and $|z-T|\le A|s|^e$. The scaled time still required is $X_*=(T-z)/s^e$ in a fixed compact disk. At the limiting section the small-time flow has $U(\chi)=\chi+O(\chi^2)$. Fix a small $\chi\ne0$ and a small disk about it on which this flow is regular with $|U|$ bounded below by a positive constant. By density of $P$ and compactness choose a **finite** list of cycles so that for every $X_*$ some $X_*-P$ lies in the concentric half disk. Follow that cycle in (4). In the original scaled variables it ends at $U=0,V=1+o(1), X=P+o(1)$. Complete the remaining time to $X_*$ by the regular short flow. By uniform analytic dependence, $|U|$ is still bounded below there, so $|y(T)|\gtrsim |s|^{-p}\to\infty$. This proves the last assertion.

The repeated returns, rather than the existence of many independent periods at a single scale, produce an infinite path with a non-algebraic endpoint. In the autonomous case the same basic period calculation may be available but (7) is absent.
