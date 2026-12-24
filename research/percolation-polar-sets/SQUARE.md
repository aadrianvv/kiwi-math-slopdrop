# Quantitative tightness for square bonds, and a sufficient condition for the sharp tail

Research companion to [MEAN](MEAN.md) and [TAIL](TAIL.md). This is a **partial** answer to [Garban–Pete–Schramm (GPS), *The Fourier spectrum of critical percolation*, §11 Question 7](https://arxiv.org/pdf/0803.3750#page=92) on the square lattice. It does not assume conformal invariance or the predicted full-plane arm exponents for square bonds.

## 1. Statements

Use critical square-lattice bond percolation, the exact crossing sign for $RQ$ from GPS §2.1, $S=S_{RQ}$, and $m(u)=u^2a(u)$ with $a(u)=\alpha_4(u)$ as in MEAN. Put
$$
             F(u,v)=(v/u)^2\alpha_4(u,v)^2
                  \asymp\left(\frac{m(v)/v}{m(u)/u}\right)^2
                    \qquad(1\le u\le v).
$$
We use harmless bounded-scale conventions. For any fixed Jordan quad $Q$, large $R$, $1\le b\le R$ and integer $n\ge1$ with $n\asymp m(b)$,
$$
        F(b,R)\ \lesssim_Q\ \mathbb P(0<|S|\le n)
                     \ \lesssim_Q\ (b/R)^{c_*}                    \tag{S1}
$$
for an absolute $c_*>0$. Constants may also depend on the comparison constants for $n$. Thus the qualitative [GPS Theorem 7.4](https://arxiv.org/pdf/0803.3750#page=74) has a power rate here. For **convex quads**, for **regular $C^1$ Jordan boundaries**, and more generally under the support condition below, the bounds sharpen to
$$
              \mathbb P(0<|S|\le n)\asymp_Q F(b,R).                \tag{S2}
$$
By MEAN this is the order in GPS Theorem 1.1 at nonvacuous comparable cutoffs; we use an inclusive integer cutoff to avoid a strict endpoint issue at the lattice scale.

**Support condition.** There are absolute constants $L>100$ sufficiently large and $\delta>0$ sufficiently small for which the following suffices. Let $J=32L$. At $z\in\partial Q$ call $w$ good if some Euclidean unit vector $e$ gives
$$
      Q\cap\overline B^{\rm eucl}_{4Lw}(z)
              \subset \{y:(y-z)\cdot e\ge -w/10\}.                 \tag{S3}
$$
For some $w_0>0,C_Q<\infty$, at every $z$ and on every finite geometric string of $N$ radii of ratio $J$ in $(0,w_0]$, at least $(1-\delta)N-C_Q$ radii must be good. The supporting direction need not stay fixed. Convexity gives (S3) on all scales. A compact regular $C^1$ boundary gives it at all sufficiently small scales by uniform tangent approximation and the local interior side. Even one-sided graph charts of uniformly sufficiently small Lipschitz constant, for example slope bound $1/(100L)$ in locally rotated coordinates with a finite atlas, suffice, with no differentiability needed.

## 2. Inputs

For some $\rho,\tau>0$,
$$
  \alpha_4(u,v)\gtrsim (u/v)^{3/2-\rho},\qquad
  \alpha_4(u,v)\lesssim (u/v)^{1+\tau}.                            \tag{S4}
$$
The first follows from [Duminil-Copin–Manolescu–Tassion (DMT), Propositions 6.8 and 6.12, (6.10) and (6.22)](https://arxiv.org/pdf/2007.14707#page=26), at $q=1$, and half-plane one-arm quasi-multiplicativity. The second is [GPS (2.6)](https://arxiv.org/pdf/0803.3750#page=20). Decrease the positive exponents if necessary so $0<\rho,\tau<1/10$. In particular
$$
          (u/v)^{1-2\rho}\lesssim F(u,v)\lesssim (u/v)^{2\tau}.
$$
Also $m(u)/m(v)\lesssim(u/v)^\kappa$ with $\kappa>0$, and $m(v)/m(u)\lesssim(v/u)^2$; $F$ is quasi-multiplicative.

The lower bound in (S1) follows exactly by [TAIL §2](TAIL.md), up to and including its packing argument: the bulk first and second moments, the two circuit comparisons, and the containment estimates use only RSW, the crossing convention and arm quasi-multiplicativity in both models. Choose the packing radius $u$ a sufficiently small fixed multiple of $b$, so that the packed cutoffs $C_1m(u)$ are at most $n$ by positive growth. For bounded $b$ use the single-bit mass in the bulk.

Write $\omega'$ for the result of resampling bits of $\omega$ independently with probability $\theta$, and let $r=\ell(\theta)$ be the sensitivity length of [Tassion–Vanneuville (TV), (2)](https://arxiv.org/pdf/2011.04572#page=5). It has $m(r)\asymp1/\theta$ by bounded ratios at neighboring scales. Their [Theorem 1.4 and §10](https://arxiv.org/pdf/2011.04572#page=28) give, as in (T4) of TAIL, the following bound for four alternating arms in both copies from bounded scale to $s$:
$$
                  C a(s)\,\alpha_4(\min(s,r),s).                   \tag{S5}
$$
For large $s/r$, take a single-copy test up to scale $r$ and a double-copy test outside a fixed multiple of $r$; otherwise use a single test.

We will only need conditional decorrelation of **fixed quad tests** in the second copy. If $h_w$ is a bounded Boolean combination of crossing signs of finitely many fixed quads at scale $w$, then, for each fixed $k\ge2$,
$$
  \left\|\mathbb E[h_w(\omega')\mid\omega]-\mathbb E h_w\right\|_k
                        \longrightarrow0\qquad(w/r\to\infty).      \tag{S6}
$$
Indeed $\theta m(w)\to\infty$ and GPS Theorem 7.4 bounds the nonconstant Fourier mass below any small fixed fraction of $m(w)$. This gives (S6) first in $L^2$ for a single sign by Parseval. For a combination, take $g_w$ a large constant times the sum of the open crossing indicators. The conditional expectations of $g_w+h_w$ and $g_w-h_w$ are increasing in $\omega$, so association bounds the conditional-expectation variance of $h_w$ by that of $g_w$. Boundedness then gives all fixed finite $k$. Integer translations and choices among a fixed finite list are allowed, with the same convergence.

## 3. A test at a supported scale

A half-annulus with radial ends means a half-ring whose **two target arcs are its inner and outer semicircular rims**. For $L$ fixed use the half-annulus, in coordinates based at a lattice point $o$ with vertical direction $e$, above the line of height $-w$ with center $o-we$, inner radius $4w$, outer radius $Lw$. Consider the event of a white radial crossing and **no white transverse crossing** (between the straight banks). It is a Boolean combination of two GPS quad tests. Uniformly for the finitely many directions to be used and large $w$ this event costs at most
$$
                                   C/L,                            \tag{S7}
$$
where $C$ is absolute. For horizontal half-planes this just uses the ordinary half-plane alternating two-arm bound [DMT (6.8)](https://arxiv.org/pdf/2007.14707#page=26), with a margin for lattice conventions. We give details for tilted half-planes.

By a change of units take $w=1$, mesh $1/w$ in the original notation, and $o=0$. Use the rotation theorem [Duminil-Copin–Kozlowski–Krachun–Manolescu–Oulamara, Theorem 1.2](https://arxiv.org/pdf/2012.11672#page=6) in its Schramm–Smirnov topology at $q=1$. Couple the full-plane lattice configuration to one on the rotated lattice, whose axes now include $e$, with distance tending to zero in probability. For clarity on what is transferred, take two successively **easier radial quads**, by increasing the inner radius to $5,6$, decreasing the outer radius to $L-1,L-2$ and lowering the cutting line by $1/4,1/2$, keeping the circle center fixed. These are the sectors of the circular annulus above the respective lines, bounded by the indicated circular arcs and the intervening straight-bank pieces. They are strictly easier: a crossing of any sufficiently close perturbation of the harder quad contains a crossing of the easier one, by the strict end and wall margins. In the transverse direction the order is reversed.

In the first easier quad, the original two tests hold also for the open **edge drawing** used in that theorem. Indeed an open tile path following the radial crossing gives a primal walk within $O(1/w)$, and an open edge crossing transversely in the easier radial quad would give a forbidden white transverse crossing in the original quad. For the walk comparison, incident open tiles are connected through their primal vertices, including at diagonal touches, as in MEAN §2. Now transfer presence of a radial drawing crossing and absence of a transverse one to the second easier quad in the rotated configuration. To justify this step without any continuity assumption at the test boundary, a fixed harder-crossing event is closed in the compact quad-crossing space and lies in the interior of the easier-crossing event: use the open neighborhood of configurations crossing some sufficiently close perturbation of the harder quad. Thus sufficiently small distance implies the desired positive transfer; use its contrapositive for the transverse event. Here compactness and the topology are those of [Schramm–Smirnov](https://arxiv.org/pdf/1101.5820), as in the rotation theorem. The error probability is $o_L(1)$.

Absence of the transverse primal crossing now gives a radial path in its complement, by planar crossing duality, hence a dual-open radial path up to a bounded number of mesh units of error. One may follow the successive lattice faces of a generic complement path, crossing only non-open edges, moving around any lattice vertices off the drawing. Together with the primal path this gives the usual two half-plane arms with inner radius at most $10$ and outer radius at least $L/2$, relative to a near point on the horizontal cutting line in the rotated coordinates. One may move the supporting line outwards by a bounded number of mesh steps. DMT (6.8) gives (S7), absorbing $o_L(1)$ after fixing $L$. No invariance under non-rigid maps, or limit of arm probabilities, is used here.

## 4. Conditional two-arm cost

Return to the original units. For each bit center $x$ in a layer $s$ of MEAN, choose a boundary point $z\in\partial(RQ)$ within $3s$ of $x$ in maximum norm, and a nearest lattice point $o$ to $x$. Work in the sign-preserving polygonal approximation from MEAN §7 with Hausdorff errors below one. The boundary choice is deterministic and uses the original quad. Any pivotal in the second copy forces both a white arm and a black arm from its tile inside that approximating disk to distance $c_Q R$ for a fixed $c_Q>0$: follow the two crossings through an intersection, to the farther endpoint of each. Away from the tile the two arms are present simultaneously in the original colors of this copy.

Put $v=\max(s,r)$. For $v\le R$ the pivotal requires an event $E_x$ on second-copy bits outside $B_{s/4}(x)$ with
$$
                 \|\mathbb P(E_x(\omega')\mid\omega)\|_k
                           \le C_{Q,k}(v/R)^\gamma.                \tag{S8}
$$
There is an absolute $\gamma>0$ for all quads. Under (S3) in the specified density of scales one may take $\gamma>1-2\rho$. The exponent in either case is fixed before $k$.

Indeed test at $w$ in a geometric progression starting at $C_{k,L}v$, with ratio $J$, retaining scales $w\le c'_Q R/(4L)$ for $c'_Q$ small enough to guarantee arm length and the upper cutoff in (S3). At a good scale, with (S3) applied to $z/R,w/R$, choose a deterministic direction from a fixed $1/(100L)$-net approximating its supporting direction. Throughout $B_{2Lw}^{\rm eucl}(o)$ the polygonal disk is above height $-w$ relative to $o$ in this direction, by the small net error, the distance to $z$ and the approximation bound. Thus the two arms force the event of §3. For the absence test one uses the black path in the interior of the black color as in MEAN, disjoint from even the closed white set along the annulus. The tests are supported between distances $2w$ and $2Lw$ of $o$. By (S6) and (S7) the conditional probability has norm at most $C'/L$, with an absolute $C'$, once $C_{k,L}$ is chosen large enough. Conditional probabilities of these tests multiply by spatial independence of the refresh bits, and the norms multiply too by disjointness of original bits.

Test only at the good scales, ignoring the others. With the density assumption this gives (S8) with
$$
                  \gamma=(1-\delta)\frac{\log(L/C')}{\log(32L)}.
$$
Choose $L$ large and $\delta$ small so $\gamma>1-2\rho$. Multiplicative constants absorb missing end scales, including the case of an empty progression. Without the density assumption take instead at **every** scale the failure of a fixed white ring of overlapping rectangle crossings in the annulus of radii $2w,10w$, arranged to surround the center. The ring blocks the black arm and has probability at least $c>0$ by RSW and Harris. Its failure is a fixed Boolean combination to which (S6) applies. Thus each conditional norm is at most $1-c/2$ with a sufficiently large cutoff, giving (S8) with a possibly small positive absolute $\gamma$.

## 5. Summation

Let $D(\theta)=\sum_x\mathbb P(x\in P(\omega),x\in P(\omega'))$ as in TAIL. For $r\le R$ we claim that
$$
 D(\theta)\lesssim_Q
 \begin{cases}
          m(r)(r/R)^{c_*} & \text{always},\\
          m(r) F(r,R) & \text{under the density assumption}.
 \end{cases}                                                       \tag{S9}
$$
At bulk bits $s>T/A$ use (S5) at a small fixed multiple of $R$ and sum over $O_Q(R^2)$ bits, giving $O_Q(m(r)F(r,R))$ by quasi-multiplicativity.

At the remaining layers apply the MEAN §§5–6 assignment in the **first copy only**. At fixed $s,t$ and coarse center $p$, the first-copy event outside the inner test requires $G_q$ of MEAN §5 and the ordered gate tests; its probability is at most $\mathbb P(G_q)(1-c)^j$ if $j$ gates remain in its class. Here $\sum_q\mathbb P(G_q)\le C_\epsilon(t/s)^\epsilon$ by the Harris comparison and MEAN (4). In the two-side case use the trivial $G_q$ and boundedly many $q$ since $t/s=A$. In the second copy require only $E_x$ of §4. All these tests, in both copies, miss the inner test of (S5) up to radius $s/10$ about $x$; for microscopic $s=s_0$ use the trivial inner cost with an adjusted constant.

Keep the inner cost by independence. For the rest, apply Hölder to the first-copy indicator and the conditional probability in (S8). This bounds their joint probability by
$$
      C_{Q,k}(v/R)^\gamma \left(\mathbb P(G_q)(1-c)^j\right)^{1-1/k}.
$$
Use the $O((t/s)^2)$ possible $q$ and Hölder again to sum, the geometric series of gate factors for $p$, and $O(s^2)$ bits per $q$. At $t=T$ there are only boundedly many $p$. Thus at fixed $s,t$ the contribution is at most
$$
      C m(s)\alpha_4(\min(s,r),s)(v/R)^\gamma(t/s)^\nu,\qquad
                   \nu=\epsilon+2/k .
$$
We can take $\nu$ arbitrarily small and positive. Summing over $t$ replaces the last factor by $C_\nu(R/s)^\nu$.

For $s\le r$ the sum is $O(m(r)(r/R)^{\gamma-\nu})$ by positive growth, taking $\nu<\kappa$. For $s\ge r$ each remaining term is
$$
                 O\!\left(m(r)F(r,s)(s/R)^{\gamma-\nu}\right).
$$
Under the support condition take $\gamma-\nu>1-2\rho$. Dividing these terms by $m(r)F(r,R)$ leaves a summable geometric series by (S4), and the smaller layers obey the same total bound. In general take $\gamma-\nu>0$ and use $F(r,s)\lesssim(r/s)^{2\tau}$ to get (S9) for any fixed $0<c_*<\min(2\tau,\gamma-\nu)$.

Finally for integer $N\ge1$ Parseval gives
$$
    \mathbb P(N/2<|S|\le N)\le C D(1/(2N))/N,
$$
by the nonnegative expansion at the end of TAIL. Apply this to dyadic $N$ up to $2n$, with $m(r)\asymp N$. When $r\ge R$ the trivial bound suffices, as then $b\asymp R$. More explicitly, $N\lesssim n\asymp m(b)$ forces $r\lesssim b$ by positive growth, and $r\ge b$ occurs on only boundedly many dyadic $N$. For $r\le b$ we have $r/b\lesssim(N/n)^{1/2}$ by the upper growth bound on $m(b)/m(r)$, while $F(r,R)\lesssim (r/b)^{2\tau} F(b,R)$. Summing the geometric series proves (S1) and (S2).
