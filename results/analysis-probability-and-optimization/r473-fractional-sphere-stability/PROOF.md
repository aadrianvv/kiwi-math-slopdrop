# Fractional energy on the sphere: degree-one minimizers and a global stability inequality

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r473.md). This is not peer review or formal verification.

Let $\sigma$ be probability area measure on $S^n\subset\mathbb R^{n+1}$, let $s=n/p$, and write
$$
 \mathcal E_p(u)=[u]_{s,p}^p
 =\iint \frac{|u(x)-u(y)|^p}{|x-y|^{2n}}\,d\sigma(x)d\sigma(y).
$$
Distances are chordal. Let $\mathcal M$ consist of the restrictions of Möbius automorphisms of the ball, allowing both orientations. Put
$$
 d=n+1,\qquad L_d=2d^2+2d,\qquad \epsilon_n=(2000 L_d)^{-1}.
$$

**Theorem.** Suppose $n\ge1$, $p>n$, and
$$
 2\le p\le 2n+4+\epsilon_n .
$$
For every $u\in W^{s,p}(S^n;S^n)$ of nonzero degree there is an $M\in\mathcal M$ such that
$$
 \mathcal E_p(u)-\mathcal E_p(\mathrm{id})
 \ \ge\ c(n,p)[u-M]_{s,p}^p,
 \qquad c(n,p)>0 .
 \tag{1}
$$
In particular the least energy among maps of **any nonzero degree taken together** is
$\iint |x-y|^{p-2n}\,d\sigma(x)d\sigma(y)$, with equality precisely for the Möbius maps. This gives the minimum and all minimizers separately in degrees $+1$ and $-1$. There is a strictly positive energy gap above this minimum for $|\deg u|\ge2$. In degrees $\pm1$ one can require $M$ in (1) to have the corresponding orientation.

**Circle corollary.** In particular degree-one minimizers for $4<p\le6+\epsilon_1$ are precisely the orientation-preserving Möbius maps. The infimum in degree two is attained throughout this range as well. We do **not** identify its value, prove linearity in the degree, or assert the range is sharp.

For the circle this addresses part of [Brezis, Open Problem 5.4](https://ems.press/content/serial-article-files/40170#page=16). The broader homotopy-class minimization problem is discussed by [Mazowiecka–Schikorra, §1](https://ems.press/content/serial-article-files/51379). [Martino–Mazowiecka–Schikorra](https://arxiv.org/pdf/2606.15713#page=2) already proved the circle minimum and classification in **every** degree for $1<p\le4$ (Theorem 1.3); their [other paper](https://arxiv.org/pdf/2606.15644#page=2) proves, in particular, nonminimality of the identity on the circle for $p>8$ (Theorem 1.1), and gives a degree-two attainment argument near $p=2$ (Corollary 1.4) which we use in the new range. For the local first-order analogue of quantitative Möbius stability see [Guerra–Lamy–Zemas](https://arxiv.org/abs/2305.19886). Our argument for (1) combines centering, a scalar convexity comparison, and a comparison of distance moments of probability measures with vanishing barycenter.

## 1. Centering

Precomposition with a Möbius automorphism of the ball preserves the energy, also for vector-valued differences. Indeed on the sphere
$$
 \Phi_a(x)=a+(1-|a|^2)\frac{x+a}{|x+a|^2},\qquad |a|<1,
$$
is such a boundary map (the ball automorphism has numerator $(1+2a\cdot x+|x|^2)a+(1-|a|^2)x$ and denominator $1+2a\cdot x+|a|^2|x|^2$), with length factor $\ell_a(x)=(1-|a|^2)/|x+a|^2$, Jacobian $\ell_a^n$, and
$|\Phi_a(x)-\Phi_a(y)|^2=\ell_a(x)\ell_a(y)|x-y|^2$. These maps are connected to the identity, and together with orthogonal maps give the full group of boundary maps in question.

If $u$ has nonzero degree we may thus assume
$$
 \int u\,d\sigma=0.
 \tag{2}
$$
For clarity, the continuous map on the open ball
$$
 m(a)=\int u(\Phi_a(x))\,d\sigma(x)
     =\int u(y)\left(\frac{1-|a|^2}{|y-a|^2}\right)^n d\sigma(y)
$$
must have a zero. For continuous $u$ this follows from its boundary values $u$. In the general case use the usual VMO degree, defined by normalizing local averages at sufficiently small radius. Here are the details of the relevant comparison. Mean oscillations on caps of chord radius $r$ tend uniformly to zero: the $p$th power is bounded by a dimensional constant times the energy integral restricted to the cap squared, by Jensen and $\sigma(B_r)\asymp r^n$. Use absolute continuity of the integral. Thus the cap averages have norm tending uniformly to one. Their normalizations are continuous and homotopic over sufficiently small radii. With $a=(1-r)\xi$, the kernel above is at most $C_n r^n/(r+|y-\xi|)^{2n}$. Its mass outside $B(\xi,Ar)$ is $O_n(A^{-n})$ by dyadic annuli. For fixed $A$ the integral on that cap differs from its mass times the cap average there by $o(1)$ uniformly, by mean oscillation. That cap average and the radius-$r$ average also differ by $o(1)$. Taking $A$ large then $r$ small proves $m((1-r)\xi)$ uniformly close to the radius-$r$ average. Its normalization therefore has the prescribed nonzero degree; a nowhere-zero $m$ would give an extension into the ball. The VMO degree is unchanged by the orientation-preserving precomposition used here: a fixed smooth bi-Lipschitz change of variables carries small caps to comparable sets with bounded relative density inside a larger cap, so the average comparison is the same.

For centered $u$, abbreviate
$$
 a=|u(x)-u(y)|,\quad b=|x-y|,\quad
 D=\min_{Q\in O(d)}\int |u(x)-Qx|^2\,d\sigma(x),\quad
 G=\iint (u(x)\cdot u(y)-x\cdot y)^2 .
$$
Hereafter single and double integrals use $\sigma$ and $\sigma\otimes\sigma$. We will prove
$$
 \mathcal E_p(u)-\mathcal E_p(\mathrm{id})\ge c(n,p) D .
 \tag{3}
$$

We record elementary alignment estimates. Let $A=\int uu^{\mathsf T}$, $J=d\int u x^{\mathsf T}$ and $t=\int |u-Jx|^2$; $Jx$ is the projection to the first spherical harmonics, componentwise. With Frobenius norms,
$$
 R=A-JJ^{\mathsf T}/d\succeq0,\qquad \mathrm{tr}\,R=t\le1,\qquad
 G=\|A-I/d\|^2+2t/d.
$$
The first two identities follow by orthogonality; for the third expand the square and use $\int xx^{\mathsf T}=I/d$. By singular values,
$$
 D=t+\frac1d\min_{Q\in O(d)}\|J-Q\|^2
 \le t+\frac1d\|JJ^{\mathsf T}-I\|^2
 \le t+2d(\|A-I/d\|^2+t^2)\le L_d G .
 \tag{4}
$$
Also $D\le C_d t$: indeed $\|J\|\le\sqrt d$ and
$$
 \int (|Jx|^2-1)^2\le(\sqrt d+1)^2 t .
$$
For symmetric $S$ the $L^2$ norm of $x^{\mathsf T}Sx$ on the sphere is a norm on this finite-dimensional space. Apply it with $S=J^{\mathsf T}J-I$ and use the singular-value bound again.

## 2. Negative kernel powers: $p<2n+2$

Convexity in the squared chord gives
$$
 \mathcal E_p(u)-\mathcal E_p(\mathrm{id})
 \ge \frac p2\iint b^{-\lambda}(a^2-b^2),\qquad
 \lambda=2n+2-p>0 .
 \tag{5}
$$
Both terms in the last integral are finite: for the $a^2$ term use Hölder with $\mathcal E_p(u)$ and $\iint b^{p-2n}$ (directly the energy at $p=2$).

For each $r>0$ the zonal kernel $e^{-r b^2}=e^{-2r}e^{2r x\cdot y}$ has strictly decreasing positive eigenvalues $\mu_j(r)$ on spherical harmonics of degrees $j=0,1,\ldots$. Here is a verification. The eigenvalue of $e^{v x\cdot y}$ is
$$
 h_j(v)=\Gamma(d/2)\sum_{k\ge0}
 \frac{(v/2)^{j+2k}}{k!\,\Gamma(d/2+j+k)}.
$$
Indeed for a homogeneous harmonic $P_j$ and a standard Gaussian vector $Z$,
$\mathbb E[e^{v x\cdot Z}P_j(Z)]=e^{v^2/2}v^j P_j(x)$ by completing the square and the harmonic mean-value property. Comparing coefficients and using independent radius and direction gives the formula. By the beta integral, $v^{-j}h_j(v)$ is a positive constant times $\int_{-1}^1 e^{vz}(1-z^2)^{j+(d-3)/2}\,dz$. Its logarithmic derivative is strictly less than one and equals $h_{j+1}(v)/h_j(v)$ by the series. This proves the assertion.

Because of (2) and $\int |u|^2=1$,
$$
 \iint e^{-r b^2}(a^2-b^2)\ge 2(\mu_1(r)-\mu_2(r))\,t.
$$
Indeed the identity has only degree-one components, while $u$ has squared mass $t$ in degrees at least two. Represent $b^{-\lambda}$ by the positive Laplace mixture of $e^{-r b^2}$ with density $r^{\lambda/2-1}/\Gamma(\lambda/2)$. Tonelli applies to each nonnegative term separately. Keeping the gap on $1\le r\le2$ in (5) proves (3), since $D\le C_d t$.

## 3. Positive moment comparison: $2n+2\le p\le2n+4+\epsilon_n$

Write $q=p-2n$, so $2\le q\le4+\epsilon_n$. We have the pointwise Young inequality with remainder
$$
 \frac{a^p}{b^{2n}}-b^q
 \ \ge\ \frac p q(a^q-b^q)
       +\frac{2p}{q(q+2)} b^{q-4}(a^2-b^2)^2 .
 \tag{6}
$$
In fact divide by $b^q$ and put $w=a^2/b^2$ off the diagonal. The derivative of $w^{p/2}-1-(p/q)(w^{q/2}-1)$ is $(p/2)w^{q/2-1}(w^n-1)$. Integrating from one gives at least $(p/4)(w-1)^2$ if $w\ge1$. If $0\le w<1$, use $1-z^n\ge1-z$ on $[w,1]$ and substitute $z=w+(1-w)v\ge v$; the lower bound is
$(p/2)(1-w)^2\int_0^1 v^{q/2-1}(1-v)\,dv$ as required.

Put $\eta=u_\#\sigma-\sigma$. It has mass and first moment zero by (2); the potential of uniform area is constant on the sphere. Hence
$$
 \iint (a^q-b^q)
 =\iint |v-w|^q\,d\eta(v)d\eta(w)\ge0
 \qquad (2\le q\le4).
 \tag{7}
$$
For the sign, expand $2^{q/2}(1-v\cdot w)^{q/2}$. The constant and linear terms drop out and all higher coefficients are nonnegative. The expansion converges absolutely on the closed interval by the binomial series (or take a radial limit), and each power $(v\cdot w)^k$ integrates to the squared norm of a moment tensor. Since $b^{q-4}\ge1/4$ in this range, (6), (7) and (4) prove (3).

We give details for the slight extension, to avoid leaving the size of the interval unspecified. Let $\lambda=q-4\in(0,\epsilon_n]$. On the closed unit ball in each variable the kernel $|v-w|^{4+\lambda}-|v-w|^4$ has mixed derivative of operator norm $\le200\lambda$. Indeed the radial and transverse Hessian eigenvalues for power $h$ at distance $r$ are $h(h-1)r^{h-2}$ and $hr^{h-2}$; their derivatives in $4\le h\le5$ have absolute value $\le200$ on $0<r\le2$ by direct differentiation. Couple the two terms of $\eta$ by $(u(x),Qx)$ with a minimizing $Q$ in $D$. Applying the mixed derivative bound to the rectangular difference using two independent copies, and using (7) at four, gives
$$
 \iint(a^q-b^q)\ \ge -200\lambda D.
$$

In the integral defining $G$ the portion where $b<r_0=(8L_d)^{-1}$ is at most $4r_0D\le G/2$. Indeed the squared integrand is bounded by $2|u(x)-Qx|^2+2|u(y)-Qy|^2$, and a cap of chord radius $r_0$ has probability at most $r_0$: its angular radius is $2\arcsin(r_0/2)$, and the polar density proportional to $\sin^{n-1}\theta$ assigns no more mass near zero than the uniform density on $[0,\pi]$ for caps of radius $\le\pi/2$. On the complement $b^\lambda\ge r_0^\lambda\ge1/2$, by the stated choice of $\epsilon_n$. Thus
$$
 \iint b^\lambda(a^2-b^2)^2\ge G.
$$
In (6) the resulting gain is at least $(p/q)(2/7)G$, whereas the possible loss is at most $(p/q)G/10$. This proves (3) also in the extended interval.

## 4. Stability, equality and orientation

For $p\ge2$ the uniform convexity estimate in Euclidean space is
$$
 |v|^p\ge |w|^p+p|w|^{p-2}w\cdot(v-w)+c_p|v-w|^p .
$$
For example integrate the Hessian on the segment; after normalizing $|v-w|=1$ its quadratic form along the segment dominates $p|w+\tau(v-w)|^{p-2}$, bounded below on a subset of fixed positive length in $0\le\tau\le1/2$.

Apply this with $v=u(x)-u(y)$ and $w=Q(x-y)$ for a minimizer in $D$, dividing by $b^{2n}$. The integrated linear term is exactly
$$
 -\frac p2\,\mathcal E_p(\mathrm{id}) D.
$$
Indeed by rotational symmetry, with a cutoff $b>\delta$,
$\int_{b>\delta} b^{p-2-2n}(x-y)\,d\sigma(y)$ equals $x$ times $\tfrac12\iint_{b>\delta} b^{p-2n}$, by dotting with $x$. Use both variables and $Qx\cdot(u(x)-Qx)=-|u(x)-Qx|^2/2$, then remove the cutoff by Hölder. Therefore (3) controls $[u-Qx]_{s,p}^p$ by the deficit. Undoing the normalization gives (1). If the deficit vanishes, (3) gives $u=Qx$ a.e. in the centered coordinates. Conversely all the Möbius maps attain equality in the minimum.

For completeness, below a sufficiently small fixed deficit the degree must equal the degree of this $Q$. In centered coordinates $u-Qx$ tends to zero in $L^2$ and in the critical seminorm as the deficit tends to zero. On all sufficiently small caps the mean oscillations of both $Qx$ and $u(x)$ are uniformly small by the cap estimate in §1. In particular for a fixed small upper cap radius the normalized averages of the two sphere maps are defined and have their respective degrees for every smaller radius, since their averages have norm bounded below, say by $1/2$, by small mean oscillation. At that fixed radius their averages are uniformly close by the $L^2$ bound, so their normalized averages are homotopic. This proves the energy gap for $|\deg u|\ge2$. For degree $\pm1$ at larger deficits, the triangle inequality gives (1) with any fixed orthogonal map of the desired orientation in the centered coordinates, after decreasing the constant.

## 5. Degree two on the circle

For $n=1$ denote by $m_k$ the infimum of this normalized energy in degree $k$. The trial map $z^2$ gives $m_2\le2m_1$, since $m_1=\mathcal E_p(\mathrm{id})$ and the twofold cover doubles this energy. For the doubling, use the angular difference $t$ and average the denominator kernel $1/(4\sin^2(t/2))$ over the two preimages of $2t$; the identity $\csc^2 v+\sec^2 v=4\csc^2(2v)$ gives the factor two. If equality holds, the trial map itself attains the infimum. Otherwise the [Mazowiecka–Schikorra energy identity, Theorem 15](https://ems.press/content/serial-article-files/51379#page=8), applied with source and target dimensions one and $s=1/p$, writes degree two as a finite sum of nonzero degrees, each having an attained infimum, with sum of infima $m_2$. Every term costs at least $m_1$ by the theorem above, hence there can be only one. This proves attainment, also in degree $-2$ by reflection. $\square$
