# Uncentered tangent deficits in every smooth planar body

This companion extends [the unit-disk law](LP-TANGENT.md) to all smooth planar bodies of positive curvature with an adjoined boundary origin. It uses the centered theorem and bounds of the [pinned phase diagram](LP-PHASE.md), not the disk limit.

Use the model of LP-PHASE in $d=2$, so $D=1$ and $a=n^{-1/3}$. For $1/2<p<1$ write $q=1-p$ and $\alpha=(1+2q)/3$. Let $B>0$ be the curvature at zero, and put
$$
 \ell=(\sqrt B/g(0))^{1/3},\qquad S_q=\ell^{1+2q}/\sqrt B.
$$
For a smooth body let $A_p(K)=\int h_K^q\,dS_K$ in the usual support-angle notation. Then jointly for finitely many such $p$, in either sampling model,
$$
 n^\alpha \big(A_p(K)-A_p(P_n)\big)\ \Longrightarrow\ S_q\,W_q
$$
with convergence of means and covariances. Here $W_q$ is the uncentered limit for the unit disk tangent to zero with unit Poisson intensity density. It is nonnegative, nonconstant, unbounded and square integrable. For general $K$ this conclusion concerns the limiting distribution, not a sign claim for each finite polygon.

## Proof

For the Poisson model with real intensity parameter $t$, set $M_K(t)=\mathbb E A_p(P_t)$. In this paragraph $a=t^{-1/3}$. The finite Poisson series gives
$$
 M'_K(t)=\int_K \mathbb E[D_x A_p(P_t)]g(x)\,dx .
 \tag{1}
$$
Also $M_K(t)\to A_p(K)$. In the increasing-process coupling the sample becomes dense by the positive density, so supports converge uniformly. In the plane the curvature measure is $h''+h$ as a distribution in angle. Thus the measures converge against smooth tests, hence continuous tests by bounded total mass, at most $\int h_K\,d\theta$. This also gives bounded convergence of the functional.

In the chart based at zero write $x=(au,a^2 z)$ with vertical direction inward. In these variables $t\,dx=du\,dz$, and $t^\alpha=a^{-1-2q}$. Let $J(u,z)$ be the insertion change at $(u,z)$ of the signed lower-facet sum with weights $|T|(-b)^q$ on the process pinned at zero on $z\ge Bu^2/2$ of density $g(0)$, where $T$ is the horizontal projection and $z=b+wu$ the supporting line. Only changed edges enter; this is a finite local rule, not a difference of two infinite totals.

We claim
$$
 \lim_{t\to\infty} t^{1+\alpha}M'_K(t)
 =g(0)\int_{z\ge Bu^2/2}\mathbb E[J(u,z)]\,du\,dz .
 \tag{2}
$$
To justify the local limit on bounded boxes, use the guards of LP-PHASE §2 at zero with scale $R$ much larger than $1+|u|+\sqrt z$. The horizontal guards surround $u$ with margin comparable to $R$ and all guards are deeper than $z$. The same proof as (3) there shows that every empty outer halfspace containing the insertion lies below a line of slope $O(R)$ and intercept of size $O(R^2)$; the intercept is nonpositive because the pin is already present. All changed edges are therefore determined in $Q_{CR}$. This defines $J$ on the first successful dyadic scale and gives the same value on enlargement. On a fixed successful scale couple the finite-box inputs by their common intensity minimum. The physical contribution to the normalized increment is exactly $|T|(-b)^q(1+a^2w^2)^{p/2}$ per changed edge with its sign, so the local increment converges. Guard failure is exponentially small in $R^3$, and (7) of LP-PHASE gives bounded moments of the rescaled increment, since $a^{3}(r+a)^{-2p}/a^{1+2q}=(1+r/a)^{-2p}\le1$. Thus expectations converge for almost every point in a bounded box, and dominated convergence applies there. Points on the limiting domain boundary are negligible.

For the tail, return to nearest-boundary coordinates $x=y-a^2s\nu_y$ and $r=|y|$. Equation (7) of LP-PHASE bounds the integrated absolute rescaled expectation by the integral of
$$
 C a^{-1}(1+r/a)^{-2p}e^{-c s^{3/2}}\,dS(y)\,ds
$$
in the tube, plus exponentially negligible interior terms. The portion with $r>aR$ is $O(R^{1-2p})$ for $R\ge1$, by the smooth curve chart at zero and $2p>1$. The portion with $s>R^2$ is exponentially small in $R^3$. The remainder lies in the original chart box $Q_{C R}$ since the boundary graph has height $O(r^2)$ near zero and the physical normal displacement is at most $a^2R^2$. This proves tightness of the integrals and absolute integrability on the right of (2), using the same bounds for absolute values on bounded annuli before taking limits.

In (2) set $u=\ell u'/\sqrt B$ and $z=\ell^2 z'$. This changes the process to one of unit density on the standard parabola, absorbs $g(0)$ in the area Jacobian, and multiplies each lower-edge weight by $S_q$. Hence (2) equals $S_q I_q$ with $I_q$ the unit-density standard-parabola integral. Integrate (1) from $n$ to infinity using (2), to obtain
$$
 n^\alpha\big(A_p(K)-M_K(n)\big)\longrightarrow S_q I_q/\alpha.
$$
By LP-PHASE (18)–(19) the centered random terms converge jointly with the identical factors $S_q$. This proves the assertion, with $W_q=I_q/\alpha-X_q^{\rm std}$ for the standard centered limit. The uncentered $L^2$ coupling between the fixed-size and Poisson samples in LP-PHASE §8 transfers means, covariances and limits to both models.

Finally take the standard tangent unit disk with unit density. The deterministic inequality (20) of LP-PHASE holds for the entire range $0<q<1/2$: the same computation has $1-q-q^2>0$. Thus $W_q\ge0$, and its variance is positive by the two-copy argument of §7 there. For each fixed $L>1$ a cap of height $1-\cos(La)$ has no points with probability at least $\exp(-C L^3)$ as $a\downarrow0$. Use normals $(-\cos\theta,\sin\theta)$ and the cap cut out by positive support in direction $\theta=La$. The pinned polygon then has support zero for $0\le\theta\le La$, since the intermediate normals are in the positive cone of the endpoint normals. On full dimension, (20) bounds its normalized deficit below by
$$
 2q^2 a^{-1-2q}\int_0^{La}(1-\cos\theta)^q\,d\theta
 \ge c_q L^{1+2q}.
$$
Deficient samples have exponentially small probability. The closed-set inequality in convergence in law passes this positive lower probability to the limit for each fixed $L$, proving unboundedness and in particular $I_q>0$.
