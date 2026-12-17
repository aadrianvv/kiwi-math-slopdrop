# Exact logarithmic tails and shrinking-threshold deviations for random boundary hulls

This supplements the [flag theorem](random-polytope-wall-fluctuations.md) and its [lower-intrinsic-volume companion](random-polytope-wall-kubota.md). Let $K$ be any full-dimensional polytope in $\mathbb R^d$, $d\ge3$. We sample on its boundary as in that companion (continuous positive density up to the boundary of each facet, possibly different between facets), at fixed size $n$ or Poisson size of mean $n$. Write $\Delta_k=V_k(K)-V_k(Q_n)$. Let $D_k$ be the limiting variable for $n^{1/(d-k)}\Delta_k$, $1\le k\le d-2$, and $Y$ the limiting variable for $n^{d/(d-1)}\Delta_d$.

**Theorem.** There are finite strictly positive constants $I_k$ with
$$
 \lim_{t\to\infty}\frac{\log\Pr(D_k>t)}{t^{d-k}}=-I_k\quad(1\le k\le d-2),
 \qquad
 \lim_{t\to\infty}\frac{\log\Pr(Y>t^d)}{t^{d-1}}=-I_d.
 \tag{1}
$$
In either sampling model the **same constants** satisfy
$$
 \lim_{n\to\infty}\frac{\log\Pr(\Delta_k>s)}{n s^{d-k}}=-I_k
 \quad(1\le k\le d-2),\qquad
 \lim_{n\to\infty}\frac{\log\Pr(\Delta_d>s^d)}{n s^{d-1}}=-I_d,
 \tag{2}
$$
along **every** $s=s_n\to0$ positive with the respective denominator tending to infinity. In particular there is no lower cutoff involving $\log n$. No assertion here concerns surface area. Below we give geometric variational formulas, explicit for $I_d$ when $K$ is simple.

[Reitzner–Schütt–Werner, Theorem 1.2](https://arxiv.org/abs/1911.05917) gives the expected missed volume for simple polytopes; it is not a deviation theorem. The closest repository antecedents are [R550 MODERATE](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/MODERATE.md) and its [limiting-tail companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/TAIL.md), for power-law densities **in the interior** and indices below ordinary volume. Here the local measure lives on the boundary of the normal cone, and the theorem also handles ordinary volume with a different allocation law.

The constants have different composition laws. A large volume loss is governed by the cheapest single vertex. For each lower intrinsic volume the cheapest allocations have positive contributions from **all** the relevant faces.

## 1. Volume: the cost and its evaluation

At vertex $v$, let $C=C_v$ be its translated tangent cone and $\lambda_v$ the measure on $\partial C$ with each wall weighted by its limiting sampling density there. A cap is $\{x\in C:\ell(x)<1\}$ with $\ell$ linear and strictly positive on $C\setminus\{0\}$. Define
$$
 I_v=\inf_{A}\frac{\lambda_v(A)}{|A|^{(d-1)/d}},
 \qquad I_d=\min_v I_v,                                      \tag{3}
$$
where $A$ ranges over nonempty finite unions of caps; $|\cdot|$ here is ordinary $d$-volume.

An exact evaluation is available when some $u\in\operatorname{int}C$ satisfies
$$
          n_H\cdot u=g_H(v)\quad\text{for all incident walls},
$$
where $n_H$ are the unit **inward** normals. Put $c_u=\inf_{\ell(u)=1}|\{\ell<1\}\cap C|$, using strictly positive functionals. Then
$$
                        I_v=d\,c_u^{1/d}.                     \tag{4}
$$
Indeed $U=C\setminus A$ is a closed convex upper set and let $\tau>0$ be the first parameter with $\tau u\in U$. One defining plane of $U$ is tight there, so $|A|\ge c_u\tau^d$. Apply the divergence theorem on $A$ to $x-\tau u$. Along a cone wall the outward flux density is $\tau g_H(v)$; on the interior boundary of $U$ the outward normal **from $A$** points into a supporting half-space containing $\tau u$, so the flux is nonpositive. This is a finite polyhedral calculation, ignoring lower-dimensional boundaries. Thus $d|A|\le\tau\lambda_v(A)$, giving the lower bound. On a single cap whose functional has $\ell(u)=1$ there is equality in the flux identity and $\tau=1$; taking infima proves (4). Here $c_u>0$: a ball about $u$ inside $C$ bounds the norms of the normalized functionals, giving a common neighborhood of the vertex in their caps. For arbitrary weights comparison with those from any interior $u$ by a fixed positive factor proves $I_v>0$ as well.

At every simple vertex there exists such $u$ since the normals form a basis. For any independent extreme ray generators $e_i$ write $u=\sum_i u_i e_i$, $u_i>0$. Then
$$
 c_u=\frac{d^d}{d!}\,|\det(e_1,\ldots,e_d)|\prod_i u_i,
$$
by maximizing $\prod_i\ell(e_i)$ under $\sum u_i\ell(e_i)=1$.

## 2. Volume: exact logarithmic cost

We give one argument for both limits. In the limiting model divide the vertex coordinates of the independent Poisson clouds by $t$. Their intensities are $N\lambda_v$, $N=t^{d-1}$, and the scaled volume loss $Y/t^d$ is the sum at the vertices of the volumes of the unions of all empty caps, by (20) of the flag theorem. In the finite model use $(x-v)/s$ at each vertex and $N=ns^{d-1}$. An empty cap gives an exterior region of the hull inside the body, and all missed points are covered by such caps: strict separation from the finite data may be perturbed to a direction with a unique minimizing vertex and normalized to cut at level one. For no data the covering is immediate. The scaled loss $\Delta_d/s^d$ is therefore bounded above by summing the volumes of these unions restricted to the scaled bodies.

For any fixed finite unions $A_v$ the probability of their simultaneous vacancy is
$$
                \exp\{-N(\textstyle\sum_v\lambda_v(A_v)+o(1))\}. \tag{5}
$$
In the finite model this follows from disjoint vertex windows, the conical geometry there and density convergence, with $\log(1-p)=-p+O(p^2)$ for the binomial model where $p=O(s^{d-1})$. These fixed bounded regions are entirely in the scaled bodies for large $n$. Dilation at one vertex to volume just above one, followed by approximation of (3), gives the lower rate bound $-I_d$.

Here is the exponential localization for the upper bound. Use complete flags at $v$ and a frame $a_1,\ldots,a_d$ of vectors from $v$ to relative interior points of the successive faces of dimensions $1,\ldots,d$ (including $K$). For every $\ell$ some flag satisfies, with $r_i=\ell(a_i)$ and uniform $C$,
$$
 r_i\le C r_j\ (i<j),\qquad
 \sum_i |b_i(e)|r_i\le C\ell(e)\quad\text{on all extreme generators }e,
$$
where $b_i$ are its frame coordinates. This is the complete-flag version of (4) in the flag theorem: in a barycentric subdivision of the dual cone write $\ell$ as a nonnegative combination of functionals vanishing exactly on the successive faces of dimensions $0,\ldots,d-1$. Then $r_j$ is comparable to the sum of the first $j$ coefficients; the same holds for any edge ray whose last nonzero coordinate is $j$, by intersection of a face's span with the cone.

Take integer labels $t_i=\lfloor\log\max(s,r_i)\rfloor$, using $s=0$ in the limit model. Set
$$
  T=\sum_{i<d}t_i,\qquad h=t_d-T/(d-1).
$$
By near ordering, $h\ge-C$. At fixed labels **all** possible caps in the body lie in one frame box $|b_i|\le C e^{-t_i}$: expand in extreme rays and apply the frame bound, using boundedness by $C/s$ in the finite model. They contain a common small positive box on the wall spanned by $a_1,\ldots,a_{d-1}$, of side lengths $c e^{-t_i}$ for $i<d$. Indeed $r_i< e^{t_i+1}$, and $s e^{-t_i}\le e$ in the finite model ensures the small box is in the physical wall. Consequently at each flag and label the total possible scaled volume is bounded by
$$
 C\exp[-dT/(d-1)-h],
$$
and the probability of any empty cap with these data is at most $\exp(-cN e^{-T})$ by vacancy of that one box. At fixed $T$ and unit bin for $h$ there are only $O((1+h_+)^d)$ lists, since every earlier label is at most $t_d+C$ and their sum is $T$.

Given $\delta>0$ and $B>0$, discard $T>L$ and $h>L+a|T|$ with $a>d/(d-1)$, taking $L$ large. Their total possible volume is less than $\delta$, by the displayed deterministic bound and geometric summation. The remaining labels with $T<-L$ have total vacancy probability at most
$$
  \sum_{j>L} C(1+L+j)^{d+1}e^{-cN e^j}\le e^{-BN}
$$
for large $L,N$. The surviving finite labels force the $\ell$ into a fixed compact subset of strictly positive functionals: $r_i$ are bounded above and away from zero for all sufficiently small $s$, and the frame bound supplies positivity uniformly on the extreme rays.

Approximate all remaining empty caps simultaneously by a finite directed net. For any small $\zeta>0$ take finitely many functionals so each $\ell$ in this compact set has an approximant $\ell'$ with $\ell\le\ell'\le(1+\zeta)\ell$ on $C$ (a fine norm net followed by a small upward scaling works by uniform positivity). Thus a union of empty net caps contains the $(1+\zeta)^{-1}$ dilation of the retained union and is still empty. If the total scaled loss exceeds one outside the exceptional event, some such net unions have volumes summing to at least $(1-\delta)/(1+\zeta)^d$. By (3), subadditivity of the power $(d-1)/d$, and (5), their logarithmic upper bound after division by $N$ is
$$
               -I_d\big[(1-\delta)/(1+\zeta)^d\big]^{(d-1)/d}+o(1).
$$
The number of possible unions is fixed independently of $N$. Taking $B>I_d$, then sending $\delta,\zeta$ to zero proves the volume assertions.

## 3. Lower intrinsic volumes: the variational problem

Fix $1\le k\le d-2$, $r=d-k$. Use the notation of (A)–(D) in the lower-intrinsic-volume companion. In particular at a $(k-1)$-face $F$ let $\lambda_F$ be (B) on $F\times\partial C_F$. A cut is
$$
 \{(u,z)\in F\times\partial C_F:\ell(z)<a(u)\}
$$
where $\ell$ is linear and strictly positive on $C_F\setminus\{0\}$ and $a$ is affine on $\operatorname{aff} F$. For any finite union $A$ of cuts, possibly empty, define $H_A(E,y)$ by (C) using **all** points of $(F\times\partial C_F)\setminus A$ in place of the random cloud. Put
$$
 \Phi_F(A)=c_{d,k}\int_{E:F\text{ visible}} J\int_F H_A(E,y)\,dy\,dE,\qquad
 I_F=\inf_{\Phi_F(A)>0}\frac{\lambda_F(A)}{\Phi_F(A)^r}.
$$
The inner $dy$ denotes face volume (counting measure in dimension zero). The cost is finite for fixed $A$: all heights beyond some fixed normal radius are allowed, and the constraint can be met by using tangent coordinate $u=y$. Measurability follows as in (C) by truncating to compact normal windows and testing finite convex combinations; by Carathéodory at most $k+1$ entries suffice for any combination's mean location and cost. Define
$$
 I_k=\inf_{\sum_F\Phi_F(A_F)>1}\sum_F\lambda_F(A_F)
     =\left(\sum_{\dim F=k-1} I_F^{-1/(r-1)}\right)^{-(r-1)}.
 \tag{6}
$$
Indeed dilation in $z$ by $b$ multiplies $\Phi_F$ by $b$ and cost by $b^r$. Every face can supply a positive contribution: exclude a fixed neighborhood of zero in its normal coordinates by a cut and restrict the integral to a positive-measure family of uniformly exposing normals as in §3 of the companion. Positivity of $I_F$ follows from the limiting-model lower bound just below and the companion's upper Weibull bound (also immediate from (F) there by integrating its tail). The equality in (6) now follows by Hölder, with optimal relative contributions proportional to $I_F^{-1/(r-1)}$; approximate individual infima and dilate. No attainment of the infima over cuts is needed.

## 4. Lower bound for the lower intrinsic volumes

For the limit law divide $z$ by $t$ in each process, so the intensities are $N\lambda_F$ with $N=t^r$, and the quantity represented by (C)–(D) is $D_k/t$. Simultaneous vacancy of fixed $A_F$ now costs $\exp(-N\sum_F\lambda_F(A_F))$ and gives a lower bound $\sum_F\Phi_F(A_F)$ on the scaled loss. In particular the ordinary upper Weibull bound for $D_k$ forces every positive $\Phi_F(A)$ to have $\lambda_F(A)\ge c\Phi_F(A)^r$, by testing at threshold $t\Phi_F(A)/2$ before rescaling.

For the finite law use $x=u+s z$ in face coordinates, $N=ns^r$. Pull the cuts back by the **same inequalities** on all sample points, allowing $u$ anywhere on $\operatorname{aff}F$ and $z$ anywhere on $C_F$. Points of $K$ have bounded $u$, so the excluded regions lie in tubes of bounded scaled radius. Exactly as in §2 of the companion these tubes have mass $O(s^r)$, the intersections for distinct faces have mass $o(s^r)$, and the excluded mass divided by $s^r$ tends to $\sum_F\lambda_F(A_F)$. This uses the incident-wall Jacobian $s^r$, with all nonincident walls negligible and each cut boundary null in (B). Hence the vacancy probability is
$$
              \exp[-N(\textstyle\sum_F\lambda_F(A_F)+o(1))].      \tag{7}
$$
The fixed interior-ball failure costs $O(e^{-cn})$, negligible at speed $N$.

For this lower bound also exclude, for each fixed face, **all** points on nonincident walls with $|z|\le R_s$, where $R_s\to\infty$ sufficiently slowly. Their mass is $o(s^r)$ by the nonincident-wall estimate of the companion, using diagonalization. This does not change the rate in (7). Along **any** sequence of samples with that ball and these augmented vacancies,
$$
                   \liminf \Delta_k/s\ge\sum_F\Phi_F(A_F).
$$
Indeed fix visible $E,F$ and interior $y$. In the radial program of §2 of the companion put $D_i=-\nu\cdot z_i$, $B_i=\pi_{E_0}x_i+sD_iw/h$. If the lower limit of $h\delta_n(E,y)/s$ is finite, take optimal combinations along a realizing subsequence, with at most $k+1$ entries. After extraction any entries escaping to infinite normal radius have weight tending to zero because $D_i\ge b(E,F)|z_i|$, and their bounded $B_i$ therefore make no contribution to the limiting balance. Their costs are nonnegative. Every bounded entry has a subsequential limit $u\in F$, $z\in\partial C_F$; here the extra exclusions prevent points on nonincident walls from approaching interior normal coordinates at a subface of $F$. The strict inequalities describing the deleted sets imply their limiting points lie in the closed allowed set. Their limiting $B_i=\pi_{E_0}u_i$ meet the exact balance. This proves $\liminf h\delta_n(E,y)/s\ge H_{A_F}(E,y)$. The same lower bound holds with the radial integrand $h[1-(1-\delta_n)^k]/(ks)$, since along finite-limit subsequences $\delta_n=O(s)$ (use $1-(1-\delta)^k\ge\delta$). Fatou applied to (A) proves the assertion. Thus $\sum_F\Phi_F(A_F)>1$ guarantees the event in (2) for sufficiently small $s$ on the stated vacancies. This proves the lower rate bound in both models.

## 5. Lower intrinsic volumes: uniform finite nets

We need an upper bound uniform enough to avoid any relation between $N$ and the rate at which $s\to0$. Write $L(E,y)$ for the random optimal height at the current scale: in the limiting model it is (C) for intensity $N\lambda_F$, and in the finite model it is $h\delta_n(E,y)/s$. Then the scaled loss is bounded above by integrating $L$ with the coefficients of (D), on the interior-ball event in the finite case.

**Discarding a small part of the integral.** In both cases for all $p\ge1$
$$
                \|L(E,y)\|_p\le C (p/N)^{1/r}m_y^{-1/r}.
$$
For the limiting law use scaling and (E)–(F) of the companion, and for finite samples use (F), retaining its gamma-integral constant $C p^{1/r}$. Thus for any $\delta,B>0$ the contribution outside fixed compact parts of the visible $E$ sets and the relative simplex interiors in the face triangulations can be made at most $\delta$ except with probability $\le e^{-BN}$, for large $N$. Indeed choose $p=N$ and apply Minkowski on the discarded parts: the integral of $m_y^{-1/r}$ there can be made arbitrarily small. Then use Markov. Work henceforth on these compact parts, where $b(E,F)$ is uniformly positive and all projection singular values along $S_F$ are bounded away from zero (in dimension zero no such test is needed).

**Bounding dual optimizers.** Except with probability $\le e^{-BN}$ we can bound the relevant duals by a fixed constant. To see it, about each retained $y$ choose $k$ disjoint small relative neighborhoods of interior points in $F$ such that arbitrary representatives enclose a ball about $y$ in $\operatorname{aff}F$. This works on a neighborhood of $y$ with a uniform smaller ball, so use a finite collection by compactness, with the singleton convention at a vertex. Require occupancy of each neighborhood in one incident wall out to a fixed scaled radius $R$, using if desired a fixed angular sector in the wall cone. The failure probability is $\le C\exp(-c N R^r)$, including for all sufficiently small $s$ at fixed $R$, by (B) of the companion and its local intensity argument. Choose $R$ large depending on $B$. In the finite model the perturbed $B_i$ differ from $\pi_{E_0}u_i$ by $O(s R)$ on these anchors, so all bracketing margins persist after projection.

Exactly as in §2 there, a dual optimizer $p_*(\cdot)$ for each mean-height program is affine on $E_0$, is bounded in slope and constant by a single fixed constant, and has $p_*(w)=L(E,y)$. This uses the anchor ball and the nonnegative optimum; in the infinite model it also justifies attainment by truncating the normal radius. With
$$
          \ell(z)=-\nu\cdot z,\qquad a(u)=p_*(\pi_{E_0}u)
$$
all parameters are in fixed bounded sets, $\ell(z)\ge c|z|$ on $C_F$, $a(y)=L(E,y)$, and
$$
                   \ell(z_i)\ge a(u_i)-C s |z_i|
$$
on the data, with $s=0$ in the limiting model. The latter follows from the actual dual inequality and $|B_i-\pi_{E_0}u_i|\le C s|z_i|$.

**Inner cuts.** For any $\eta>0$ small, take a fixed finite parameter net for these pairs $(\ell,a)$ per face. For each pair choose $(\ell',a')$ in the net with $\ell'\ge\ell$ on $C_F$ and $a'\le a-\eta$ on the whole bounded location domain (include the projection of all $K$ on $\operatorname{aff}F$), with norm differences $O(\eta)$. This is possible by uniformly small norm approximation followed by a small upward scaling of $\ell'$ and downward shift of $a'$. Every net cut lies in a fixed bounded scaled tube on that location domain. Hence for sufficiently small $s$ the chosen net cut is empty, by the last display. Conversely every point outside this net cut on $F\times\partial C_F$ satisfies
$$
                         \ell(z)\ge a(u)-C'\eta:
$$
on a fixed bounded tube this is approximation, and outside it follows from the uniform positive lower bound on $\ell$ and boundedness of $a$ on $F$.

Let $A_F$ be the union of **all** empty net cuts at that face (test the full pulled-back inequalities in the finite case). The last inequality for each good $E,y$ implies $H_{A_F}(E,y)\ge L(E,y)-C'\eta$ since the mean projected tangent constraint forces the mean $u$ to be $y$, by injectivity of projection on $S_F$. This net is simultaneous over all good $E,y$; no measurable optimizer selection is required. Consequently, outside the exceptional events, scaled loss above one implies
$$
                       \sum_F\Phi_F(A_F)>1-\delta-C''\eta .
$$
For every fixed net choice the vacancy upper bound is (7), **without** any extra exclusions, or its exact Poisson version on the limiting space. There are finitely many choices independent of $N$. By (6) the upper rate is therefore at most $-I_k(1-\delta-C''\eta)^r$, provided $B>I_k$. First send $\eta$ to zero at fixed discarded parts and fixed anchors, then $\delta$ to zero. This proves (1)–(2). $\square$
