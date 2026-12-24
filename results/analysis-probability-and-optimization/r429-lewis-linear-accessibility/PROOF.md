# Linear accessibility can fail for Green superlevels in every dimension above two

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r429.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

[J. Lewis's question, Hayman–Lingham, *Research Problems in Function Theory*, Problem 7.48](https://arxiv.org/pdf/1809.07200#page=176) calls a domain $D\subset\mathbb R^d$ linearly accessible when each point of its complement is the starting point of a ray contained in the complement. It asks whether every positive superlevel of the Green function has this property. We use exactly this ray condition, without additional assumptions on the rays. The source records the affirmative planar case.

**Theorem.** For every $d\ge3$ there is a bounded linearly accessible domain $D\subset\mathbb R^d$ with smooth boundary and a pole $p\in D$ for which some positive superlevel $\{x\in D:g_D(x,p)>t\}$ is not linearly accessible. The level may be taken regular. The witness point is strictly below the level.

The construction uses thin tubes around disjoint flats of codimension two. Each individual tube admits a straight exit, but their combined influence on the Green function is greater at the witness than at some point on every ray from it.

## 1. The geometry at fixed scales

Set $m=d-1$, $h=d-2$, and for $1\le i\le m$ let
$$
 H_i=\{x:x_i=x_d=0\},\quad b_i=i e_d,\quad
 L_i=b_i+H_i,\quad P_i=\operatorname{proj}_{H_i^\perp},
 \quad r_i(x)=\operatorname{dist}(x,L_i)=|P_ix-b_i|.
$$
These affine $h$-flats have pairwise distance at least one. At $0$ the distances are $i$. There is a fixed compact set $K$ disjoint from the flats, containing $0$, such that for every unit vector $u$ some $x=tu\in K$, $t>0$, satisfies
$$
 \prod_{i=1}^m \frac{r_i(x)}{i}\ge 2. \tag{1}
$$
In fact choose $T=2^{m+1}m\sqrt m$ and test $m$ radii $t=T4^l$ for $0\le l<m$. Since $\sum_i |P_i u|^2\ge1$, one index $i$ has $|P_i u|\ge1/\sqrt m$, hence $r_i(tu)/i\ge2^{m+1}-1$ at all these radii. For any other index $j$, the bad inequality $r_j(tu)<j/2$ forces $j/2<t|P_j u|<3j/2$, so excludes at most one radius. At least one radius remains, proving (1) with
$$
 K=\{x: |x|\le T4^{m-1},\quad r_i(x)\ge i/2\text{ for all }i\}.
$$

## 2. A smooth domain with straight exits

Let $\epsilon\downarrow0$, $l_\epsilon=\log(1/\epsilon)$ and $R=l_\epsilon^2$. We take the ball of radius $R^2$ centered at zero with closed tubes of radius $\epsilon$ around the flats removed, smoothing only where a tube meets the outer sphere. The pole is $p=R e_d$.

For precision let $\delta=\epsilon^2/10$ and use the smooth maximum
$$
 M_\delta(s,t)=\tfrac12(s+t+\eta_\delta(s-t)),
$$
where $\eta_\delta$ is the convolution of absolute value with a nonnegative even smooth probability density supported in $[-\delta,\delta]$. This smooth maximum is nondecreasing in both arguments, agrees with $\max(s,t)$ when $|s-t|\ge\delta$, and lies between $\max(s,t)$ and $\max(s,t)+\delta$. With $A=|x|^2-R^4$, $B_i=\epsilon^2-r_i(x)^2$, set
$$
 D=\{x:M_\delta(A(x),B_i(x))<0\text{ for every }i\}.
$$
For small $\epsilon$ this contains $K$ and $p$. At any point in its complement choose a failed inequality and translate along a unit vector in $H_i$ having nonnegative dot product with $x$. Then $B_i$ is fixed and $A$ is nondecreasing. Since $h\ge1$ this supplies the required ray.

Here are details of regularity and connectedness. Every boundary point either lies on the outer sphere with all $r_i\ge\epsilon$, or has $\epsilon\le r_i\le 2\epsilon$ for some $i$ and $|x|\le R^2$. Indeed if $A<0$ and $M_\delta(A,B_i)=0$, then $B_i=0$ or $|A-B_i|<\delta$ with $B_i\ge-2\delta$. Away from the junctions the boundary is a sphere or a tube wall. At a junction where $A,B_i$ are within $2\delta$ of zero the other constraints reduce locally to $A<0$, implied by $M_\delta(A,B_i)<0$. The gradients of $A$ and $B_i$ there are linearly independent, since $x$ has a large component in $H_i$ and $\nabla B_i$ is nonzero in $H_i^\perp$. Their convex combination giving the gradient of $M_\delta$ is nonzero. This proves smoothness.

In $|x|\le R^2-1$ the inequalities reduce to $r_i>\epsilon$. Any two points of this inner region in $D$ can be joined by their segment with detours. Thicken the tubes to a common radius strictly between $\epsilon$ and $1/4$, small enough to avoid the endpoints. Each thickened tube cuts out at most one interval of the segment. Join its endpoints along the thickened tube wall inside the inner ball: first contract the $H_i$ components to zero, then use the normal circle there, then reverse the contraction at the other end. These detours cannot enter any other thickened tube, by separation. Finally any point in the outer collar with $r_i<1/3$ for some $i$ can be brought to the inner region by contracting its $H_i$ component with $P_ix$ fixed; the other distances remain $>2/3$. If all $r_i\ge1/3$, move radially inward to $|x|=R^2-1$; along this segment every $r_i$ stays $>1/4$ because $r_i(\lambda x)\ge\lambda r_i(x)-(1-\lambda)i$ with $\lambda\ge1-R^{-2}$. In both moves $A$ decreases, and any constraint with $r_i>1/4$ is automatic inside the sphere. Thus $D$ is connected.

## 3. A uniform first variation of the Green function

Normalize $G(x)$ to be the positive multiple of $g_D(x,p)$ for which
$$
 \Phi(x)-G(x)\ \text{is harmonic on }D,\qquad
 \Phi(x)=\left(\frac R{|x-p|}\right)^h .
$$
We prove, uniformly on the fixed compact set $K$,
$$
 l_\epsilon\,(G(x)-G(0))=\sum_{i=1}^m\log\frac{r_i(x)}i +o(1). \tag{2}
$$

Write $\omega=|\mathbb S^{h-1}|$ (thus $\omega=2$ if $h=1$), with Lebesgue measure $dy$ on each flat. Define positive harmonic functions on a neighborhood of $\overline D$ by
$$
 W_i(x)=\frac1{\omega l_\epsilon}
 \int_{\substack{y=b_i+s,\ s\in H_i\\ |s|\le 2R^2}}
       \frac{\Phi(y)}{|x-y|^h}\,dy,\qquad
 V_i(x)=\frac1{\omega l_\epsilon}
 \int_{\substack{y=b_i+s,\ s\in H_i\\ |s|\le 2R^2}}
       \frac{1}{|x-y|^h}\,dy .
$$
They are harmonic there since the sources are on the excluded flats and $h=d-2$. We claim
$$
 \Phi(x)-G(x)=\sum_i W_i(x)+o(1/l_\epsilon)
 \quad\text{uniformly on }K. \tag{3}
$$

On any tube portion of the boundary, including its rounding, where $\epsilon\le r_i(x)\le2\epsilon$, the integral defining $V_i$ over the unit $h$-ball around the orthogonal projection of $x$ onto $L_i$ has unnormalized value
$$
 \omega\int_0^1 \frac{s^{h-1}\,ds}{(r_i(x)^2+s^2)^{h/2}}
 =\omega(l_\epsilon+O(1)).
$$
The unit ball is within the truncation. The remaining integral is $O(\log R)$ by radial integration up to $3R^2$. On the near ball $\Phi(y)=\Phi(x)+O(1/R)$ since this region is at distance at least $R/2$ from the pole for large $R$. Also $\Phi$ is bounded on all flats. Hence $V_i\ge1/2$ there and
$$
 W_i(x)=\Phi(x)+O(\log R/l_\epsilon),\qquad
 \sum_{j\ne i} W_j(x)=O(\log R/l_\epsilon)
$$
using the positive lower distance to the other flats.

On the outer sphere $|x|=R^2$ with all $r_i(x)\ge\epsilon$, one has $\Phi(x)=O(R^{-h})$ and $W_i(x)=O(R^{-h})$. To see the latter, the part $|x-y|<R^2/2$ has $\Phi(y)=O(R^{-h})$ and $V_i(x)=O(1)$ by the same radial bound. On the remaining part use $|x-y|^{-h}=O(R^{-2h})$ and
$$
 \int_{|s|\le2R^2}\Phi(b_i+s)\,ds
 \le C\int_0^{2R^2}\left(\frac R{R+s}\right)^h s^{h-1}\,ds
 =O(R^h\log R).
$$

Since $G=0$ on the boundary, applying the maximum principle to both signs gives throughout $D$
$$
 \left|\Phi-G-\sum_i W_i\right|
 \le C R^{-h}+C\frac{\log R}{l_\epsilon}\sum_i V_i .
$$
The left side is understood at the pole by harmonic cancellation. On $K$ each $V_i$ is $O_K(\log R/l_\epsilon)$, so the bound is $o(1/l_\epsilon)$ because $R=l_\epsilon^2$. This proves (3).


Now $\Phi(x)-\Phi(0)=O_K(1/R)=o(1/l_\epsilon)$ on $K$. In the difference $l_\epsilon(W_i(x)-W_i(0))$ the truncation radius tends to infinity and $\Phi(b_i+s)\to1$ locally uniformly, with a global constant bound. The difference of kernels $|x-b_i-s|^{-h}-|b_i+s|^{-h}$ is uniformly bounded on bounded $s$ because $K$ avoids the flats, and is $O_K(|s|^{-h-1})$ at infinity by the mean value theorem. Hence, writing $u_i=x-P_i x$, uniformly on $K$,
$$
 \begin{aligned}
 l_\epsilon(W_i(x)-W_i(0))&\longrightarrow
 \frac1\omega\int_{H_i}\left(
 \frac1{(r_i(x)^2+|s-u_i|^2)^{h/2}}-
 \frac1{(i^2+|s|^2)^{h/2}}\right)\,ds\\
 &=\log\frac i{r_i(x)} .
 \end{aligned}
$$
Indeed on a ball of radius $T'$ the tangential shift in the first integral costs $O_K(1/T')$ by estimating the boundary annulus of bounded width, and the unshifted radial integral divided by $\omega$ is
$$
 \int_0^{T'/a}\frac{s^{h-1}}{(1+s^2)^{h/2}}\,ds
 =\log(T'/a)+C_h+o(1)
$$
for $a>0$ in any fixed compact subinterval of $(0,\infty)$. The sign changes upon subtracting the sum in (3), giving precisely (2).

## 4. Failure of straight exit rays

For all sufficiently small $\epsilon$, every ray from zero has a point $x$ in $K$ satisfying (1) and therefore
$$
 G(x)\ge G(0)+\frac{\log 2}{2l_\epsilon}
$$
by the uniformity in (2). Since $G(0)>0$, choose a regular value $\tau$ strictly between $G(0)$ and the displayed right side, using Sard's theorem off the pole. Then zero lies strictly below the level but every ray from it hits $\{G>\tau\}$. This superlevel, with the pole included, is a domain: it contains a neighborhood of the pole, and any other component would have compact closure inside $D$ away from the pole, contradicting the maximum principle. Returning to the original positive normalization gives the theorem.

## Reviewed companion from the December campaign

Incumbent R429 and R382 already solve Lewis all d≥3 using rounded codimension-two tubes. Campaign proves stronger smooth ball-diffeomorphic vertically convex domain. Exterior cylinder Harnack+halfspace gives polynomial Green lower bound on every ray; bounded smooth fiber inclusion via endpoint cutoff retains witnesses; central narrow strip exponential Brownian suppression, regular lambda by Sard. True in-place strengthening, not new closure. See [lewis-linearly-accessible-green-superlevels](supporting/lewis-linearly-accessible-green-superlevels.md).

## Archived earlier identical draft

[Original R382 draft](../r382-lewis-linear-accessibility/PROOF.md) is retained for chronology; its standalone rank was withdrawn after an exact duplicate audit.
