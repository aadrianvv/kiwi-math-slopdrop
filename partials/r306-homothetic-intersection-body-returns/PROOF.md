# Homothetic returns of intersection bodies: a translation branch and its obstruction

Research note, 13 December 2026. See the [review report](../../review/reports/r306.md) for proof scope and prior work.

## 1. The question and the classification obtained here

Gardner's *Geometric Tomography*, second edition, Problems 8.6 and 8.7, asks which star bodies $K$ have $I_i^2 K$, respectively $I_i K$, **homothetic** to $K$. See the statements reproduced by [Lin and Xiong, p. 2](https://arxiv.org/pdf/2510.26381#page=2) and the distinction in [Gardner's own update, pp. 35–36](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=35). Homothety allows translation as well as a positive dilation. In contrast, the equations $I_i^m K=cK$ for $m=1,2$ have been completely classified by [Milman, Shabelman and Yehudayoff](https://arxiv.org/abs/2408.08171) for $i=n-1$ and [Lin and Xiong](https://arxiv.org/abs/2510.26381) for lower orders.

Here we show that **allowing translation changes the classification**. We give a full local classification, as well as one for convex bodies with small relative center displacement, without any restriction on their initial eccentricity. We do not classify arbitrary large displacements.

A star body means one with a continuous positive radial function about the origin. Fix
$$
 n\ge3,\qquad 1\le i\le n-1,\qquad m\ge1
$$
with $i,m$ integers. The order-$i$ operator has radial function $\rho_{I_iK}=\kappa_{n-1}R(\rho_K^i)$, where $R$ denotes probability averaging on the perpendicular equator, and $\kappa_{n-1}$ is the volume of the Euclidean unit ball in dimension $n-1$.

Since all outputs are symmetric about zero, any solution can be written uniquely
$$
 K=S+a,\qquad S=-S,\qquad I_i^m K=cS\quad(c>0).
 \tag{1}
$$
In particular $S$ is a star body. Conversely (1) is precisely the required condition. Except when explicitly using another normalization, fix scale by making the spherical mean of $s=\rho_S$ equal to one.

**Theorem.** The following statements hold.

* If $i<n-1$ or $m$ is odd, for each sufficiently small vector $a$ there exists exactly one solution (1) near the unit ball, in the uniform radial topology and with scale fixed as above. The centered part $S_a$ is smooth, strictly convex with positive curvatures, and invariant under all orthogonal maps fixing $a$. It converges to the unit ball in $C^2$ as $a\to0$. For $a\ne0$, $K$ is not even a translated ball.
* If $i=n-1$ and $m$ is even, the solutions near the ball are exactly the origin-centered ellipsoids near it.
* For **convex** solutions these lists are exhaustive, up to scale, as soon as $\|a\|_S$ is sufficiently small depending only on $n,i,m$. Here $\|\cdot\|_S$ is the gauge of $S$. In the second case the ellipsoids can have arbitrary eccentricity.

Thus every order in Problem 8.7 and every lower order in Problem 8.6 already admits nonball examples arbitrarily close to the unit ball. The top-order doubled equation behaves differently.

## 2. Linearization for continuous radial functions

Use spherical probability measure $\sigma$, denote mean by angle brackets, and write $\Pi_j$ for degree-$j$ spherical harmonic projection. Set
$$
 T(r)=R(r^i),\qquad \Phi_a(s)=\frac{T^m(\rho_{S+a})}{\langle T^m(\rho_{S+a})\rangle}.
$$
We use this map only when $S+a$ is a star body. At zero displacement the derivative of $\Phi_0$ at $1$ is
$$
 L=(iR)^m(I-\Pi_0).
$$
The eigenvalues of $R$ are zero in odd degrees and in degree $2k$ equal
$$
 \lambda_{2k}=(-1)^k \frac{1\cdot3\cdots(2k-1)}{(n-1)(n+1)\cdots(n+2k-3)}.
$$
This follows by Funk–Hecke, or by evaluating on the harmonic $(x_1+\mathrm i x_2)^{2k}$ at $e_1$ and using the elementary even moments of a spherical coordinate. In particular $R$ gains $(n-2)/2$ Sobolev derivatives and is compact on $L^2$. Except for degree two when $i=n-1$ and $m$ is even, $I-L$ has bounded inverse on the even harmonics in every $H^b$, including $L^2$: indeed $|i\lambda_4|\le 3/(n+1)<1$, and the absolute eigenvalues decrease thereafter.

Translation of radial functions need not be differentiable in the same norm. The following two-input estimate avoids assuming that it is. Suppose $s,s_0$ are continuous and approach 1 uniformly, $a\to0$, and $S+a,S_0+a$ are star bodies. Suppose only the comparison input $s_0$ has a uniform $C^1$ bound. Then
$$
 \|\Phi_a(s)-\Phi_a(s_0)-L(s-s_0)\|_2
    \le o(1)\|s-s_0\|_2.
 \tag{2}
$$

To see this put $r=\rho_{S+a}$, $r_0=\rho_{S_0+a}$ and $h=s-s_0$. Both translated radii approach 1 uniformly by concentric ball inclusions. The comparison function $r_0$ has a uniform Lipschitz bound: the direction change $v\mapsto\widehat{s_0(v)v+a}$ is $C^1$ close to the identity, where a hat denotes normalization to unit length. Its inverse is uniformly Lipschitz. Thus on the shell containing the translated symmetric difference, $D(x)=\big||x|-r_0(\widehat x)\big|$ is uniformly Lipschitz, and
$$
 \|r-r_0\|_2^2
 \lesssim \int_{(S+a)\triangle(S_0+a)}D(x)\,dx
 \lesssim \|h\|_2^2.
$$
The first estimate is radial integration and the second uses $D(s_0(v)v+a)=0$ followed by integration in the original coordinates.

For any smooth test function $\varphi$, polar coordinates and translation of the two domains give the oriented shell identity
$$
 \int \varphi(r^i-r_0^i)\,d\sigma =
 i\int\!\!\int_{s_0(v)}^{s(v)}
 |tv+a|^{i-n}\varphi(\widehat{tv+a})\,t^{n-1}dt\,d\sigma(v).
$$
This differs from $i\int \varphi h\,d\sigma$ by $o(1)\|h\|_2$. Together with the $L^2$ bound, applying finite harmonic truncations of $R$ and using compactness on the remaining tail gives
$$
 R(r^i-r_0^i)=iRh+o(\|h\|_2).
$$
All further powers in $T^m$ have uniformly near-constant inputs, so the usual difference of powers gives (2) after normalization.

## 3. Existence and uniqueness off the degree-two obstruction

Assume $I-L$ is invertible. We give existence without any derivative assumption on the translated map. Choose an integer $b>(n-1)/2+3$ and work on a small closed ball of radius $\epsilon$ about zero in even mean-zero $H^b$. For $h$ in this ball, $s=1+h$ defines a strictly positively curved body, as does a sufficiently small translate, which contains zero. Consider
$$
 \mathcal A_a(h)=(I-L)^{-1}\big(\Phi_a(1+h)-1-Lh\big).
$$
At $a=0$ the parenthesis is $O(\epsilon^2)$ in $H^b$ by the Sobolev algebra property. Also
$$
 \sup_{\|h\|_{H^b}\le\epsilon}
 \|\Phi_a(1+h)-\Phi_0(1+h)\|_{H^b}\longrightarrow0.
 \tag{3}
$$
Here are details. In the small ball the map $v\mapsto \widehat{s(v)v+a}$ stays near the identity in $H^b$, and $r$ is obtained by composing $|s(v)v+a|$ with its inverse. Composition and inversion are continuous at this regularity (see [Inci, Kappeler and Topalov, Theorem 1.2 and Remark 1.5](https://arxiv.org/pdf/1107.0488#page=5)), so by choosing the ball sufficiently small about the constant solution all such $r$ have a uniform $H^b$ bound. Also $r-s\to0$ uniformly by the uniform Lipschitz bound on $s$. Thus $r^i-s^i\to0$ in $H^{b-1/2}$ by interpolation, uniformly. The first $R$ gains at least half a derivative. Subsequent operations preserve convergence in $H^b$, proving (3).

Consequently $\mathcal A_a$ maps the ball into itself if first $\epsilon$ and then $|a|$ are sufficiently small. It is a strict contraction in the $L^2$ metric by (2), uniformly on this ball, which is complete for that metric by weak compactness in $H^b$. Its unique fixed point gives $\Phi_a(s)=s$. The same argument for arbitrarily small $\epsilon$ gives convergence to 1 in $H^b$ as $a\to0$. Reapplying Sobolev composition and the gain of $R$ to the equation gives smoothness by iteration; the direction map stays a $C^1$ diffeomorphism throughout. Orthogonal equivariance and uniqueness give the claimed symmetries.

If any continuous solution with the same $a$ and mean 1 lies sufficiently close to 1 uniformly, take the constructed smooth solution as $s_0$ in (2). Invertibility forces equality. This proves local uniqueness without regularity of the competing input. Finally a translated unit ball with $0<|a|<1$ has radial function
$$
 r_a(u)=a\cdot u+\sqrt{1-|a|^2+(a\cdot u)^2}.
$$
The even part of $r_a^i$ is nonconstant, by comparison at $u$ parallel and perpendicular to $a$. Since $R$ is injective on even functions and all subsequent inputs are even, no iterate has constant radius. This excludes every translated ball at nonzero normalized displacement.

One can read off the shape to second order. Write $\lambda=-i/(n-1)$ and $h=s-1$ on this branch. Then in $L^2$,
$
 h=\frac i2\frac{\lambda^m}{1-\lambda^m}\,\Pi_2(a\cdot u)^2+o(|a|^2).
$
Indeed, the translated-ball expansion below, with the factor $\lambda^m$ retained, and (2) give $(I-L)h=\frac i2\lambda^m\Pi_2(a\cdot u)^2+O(|a|^3)+o(\|h\|_2)$. Invertibility first gives $\|h\|_2=O(|a|^2)$ and then the claimed expansion.

## 4. Top order and even iterates

Now $i=n-1$, $m$ even. The transformation law $I(AK)=|\det A|A^{-T}IK$ implies that (1) is preserved by simultaneous invertible linear maps on $S,a$, with the scalar free to change. Normalize $\int_S xx^T\,dx$ to the corresponding matrix of the unit ball. This can be done by a positive definite map tending to the identity for $s\to1$, by taking an inverse square root and correcting scale. Then
$$
 (\Pi_0+\Pi_2)(s^{n+2}-1)=0,\qquad
 \|(\Pi_0+\Pi_2)h\|_2=o(\|h\|_2),\quad h=s-1.
$$
Indeed, quadratic coordinate products span the constant and degree-two harmonics.

For a translated ball the formula in §3 gives
$$
 r_a^i=1+i(a\cdot u)+\tfrac12 i^2(a\cdot u)^2-\tfrac12 i|a|^2+O(|a|^3).
$$
After applying $T^m$ and normalizing, the first-order term has vanished and
$$
 \Phi_a(1)=1+\frac i2\Pi_2 (a\cdot u)^2+O(|a|^3),
$$
since $i\lambda_2=-1$ and $m$ is even. By (2), using the unit ball as comparison, and by $\Phi_a(s)=s/\langle s\rangle$, we obtain
$$
 (I-L)h=\frac i2\Pi_2(a\cdot u)^2+o(\|h\|_2)+O(|a|^3).
$$
In degrees $\ge4$ even, invertibility and the normalization yield $\|h\|_2\lesssim |a|^3$. Degree two has zero left side and the displayed quadratic term has norm a fixed positive multiple of $|a|^2$ if $a\ne0$. Thus $a=0$ and $h=0$. Undo the linear map. Conversely every centered ellipsoid satisfies (1) in this case by covariance.

The local arguments apply also if closeness is stated for $\rho_K$ instead of $s$ and $a$ separately: concentric ball inclusions about zero and the central symmetry about $a$ force $a\to0$ and hence $s\to1$ whenever $\rho_K\to1$ uniformly.

## 5. Compactness at small relative displacement

We remove the shape hypothesis for convex solutions. Consider any sequence of convex solutions with $\|a\|_S\to0$. All comparisons below are uniform along the sequence, and $n,i,m$ are fixed. We have
$$
 (1-o(1))S\subset K\subset (1+o(1))S.
 \tag{4}
$$
We will use the known classifications for zero displacement stated in §1. To reduce higher iterates to these and quantify the effect of (4), set $p=i+1$, $q=p/i$ and
$$
 r_0=\rho_K/\|\rho_K\|_p,\quad
 f_j=r_j^i,\quad \xi_j=\|Rf_j\|_p,\quad r_{j+1}=Rf_j/\xi_j.
$$
Write all $L^p$ norms for spherical probability measure. By self-adjointness and Hölder,
$$
 \xi_j=\int f_{j+1}Rf_j\,d\sigma=\int f_jRf_{j+1}\,d\sigma\le \xi_{j+1}.
$$
Since $r_m/r_0\to1$ uniformly by (1),(4), positivity gives $\xi_m/\xi_0\to1$, hence
$$
 \xi_1/\xi_0\to1,\qquad \|r_2-r_0\|_p\to0.
 \tag{5}
$$
Indeed $\int f_0 r_2=\xi_0/\xi_1\to1$, so uniform convexity applied to $(r_0+r_2)/2$ gives the assertion. For exact zero displacement this proves $r_2=r_0$; if $m$ is odd it also gives $r_1=r_0$ by periodicity.

At top order let $A$ be positive definite mapping the John ellipsoid of $S$ to the unit ball. Then $AS$ and $AK$ lie between fixed concentric balls, by John's theorem and (4). For even $m$ transform the solutions by $A$, which preserves (1). For odd $m$, $I^m(AK)$ is proportional to $A^{-T}S=A^{-2}AS$ by covariance. But $I^m(AK)$ also lies between fixed concentric balls, so $A$ has bounded condition number. Thus for odd $m$ the original solutions are precompact after scale normalization alone.

For lower orders we prove the same bounded eccentricity without using full linear covariance.

### 5.1. A balance of angular second moments

Choose a principal orthonormal frame of the John ellipsoid $E$ of $S$ and let $H$ be any trace-free diagonal matrix of norm at most one in this frame. Put $b(u)=u^THu$, $m_j=\int b\,r_j^p\,d\sigma$. We claim
$$
 (n-p)(m_0-m_1)=o(1).
 \tag{6}
$$

Use $A_t=e^{tH}$ and write $v_t=\widehat{A_t v}$, $w_{-t}=\widehat{A_t^{-T}w}$. Define $f_{0,t}(v_t)=|A_t v|^i f_0(v)$. The derivative $g=\partial_t f_{0,t}|_{t=0}$ exists a.e. and satisfies $\|g\|_q\lesssim1$. To check the uniform bound, transform $E$ to the unit ball by a diagonal map commuting with $A_t$. The transformed $K$ is between fixed concentric balls, and hence its gauge has bounded Lipschitz constant and is bounded below on the unit sphere. Thus $f_{0,t}/f_0=1+O(|t|)$ uniformly, by homogeneity and commutation. Existence follows from a.e. differentiability of the Lipschitz radial function of each convex body. The same estimate justifies differentiation in $L^q$.

On the one hand (5) gives
$$
 \frac1{\xi_0}\frac d{dt}\bigg|_0\int f_1 R f_{0,t}\,d\sigma
 =\frac{\xi_1}{\xi_0}\int r_2 g\,d\sigma
 =\int r_0 g\,d\sigma+o(1)
 =\frac{i(p-n)}p m_0+o(1).
 \tag{7}
$$
The last step differentiates $\int f_{0,t}^q=\int |A_t v|^{p-n}r_0(v)^p\,d\sigma(v)$.

On the other hand let $d\omega(v,w)$ denote invariant probability on perpendicular unit pairs. Under $(v,w)\mapsto(v_t,w_{-t})$ its change-of-variables factor is
$$
 |A_t v|^{-(n-1)} |A_t^{-T}w|^{-(n-1)} .
$$
Indeed the first sphere contributes $|A_t v|^{-n}$, and the equatorial map on $v^\perp$ contributes $|A_t v|\,|A_t^{-T}w|^{-(n-1)}$ by the hyperplane Jacobian formula. Consequently the integral on the left of (7), before differentiation and division, is
$$
 \int f_0(v) f_1(w_{-t}) |A_t v|^{p-n}|A_t^{-T}w|^{-(n-1)}\,d\omega(v,w).
$$
The $v$ weight contributes, after division, $(p-n)(\xi_1/\xi_0)\int b f_0r_2=(p-n)m_0+o(1)$. The $w$ weight contributes $(n-1)m_1$. The argument of $f_1$ contributes $-in m_1/p$: integrating in $v$ first gives $\int r_1(w)\partial_t|_0 f_1(w_{-t})\,d\sigma(w)$, which is $1/q$ times the derivative of $\int f_1(w_{-t})^q\,d\sigma(w)$. The spherical substitution gives this last derivative as $-n m_1$. Here $f_1$ is Lipschitz for each individual body, since $R$ preserves Lipschitz regularity by rotation of equators; no uniform bound on that Lipschitz constant is used. Comparing with (7) proves (6).

### 5.2. Exclusion of degeneration

Write $d_1\le\cdots\le d_n$ for the semiaxes of $E$. By (4) and John's theorem $r_0$ is comparable to the $L^p$-normalized radius of $E$, and $r_1$ to the $L^p$-normalized $R(\rho_E^i)$. Suppose $d_n/d_1\to\infty$ along a subsequence and set $d_1=1$ by rescaling. Then
$$
 \rho_E(v)=\left(\sum_j d_j^{-2}v_j^2\right)^{-1/2}.
$$
Pass to a further subsequence so that $d_1,\ldots,d_k$ stay bounded and $d_{k+1},\ldots,d_n$ tend to infinity, where $1\le k<n$.

If $k\ge i+1$, every equator contains an $i$-plane in the span of the short axes. On that equator, letting $z$ denote orthogonal projection onto this plane, we have
$$
 \rho_E(v)^i\lesssim\min(d_n^i,|z|^{-i}).
$$
The equatorial probability of $|z|\le t$ is $O(t^i)$ for $0<t\le1/2$ by spherical coordinates ($i\le n-2$). Dyadic summation gives $\sup R(\rho_E^i)\lesssim 1+\log d_n$, while its infimum is at least 1. Thus the ratio of maximum to minimum of $r_1$ is $O(1+\log d_n)$. Under each further application of $T$, that ratio increases at most to its $i$-th power. This contradicts (1), since $r_m$ must have ratio at least $d_n/\sqrt n$ by John's theorem.

It remains to consider $k\le i$. Now $\int \rho_E^p\to\infty$ by Fatou: its pointwise limiting lower bound is $|(v_1,\ldots,v_k)|^{-p}$ with $p>k$. On $|v_1|\ge\delta>0$ the radius is at most $1/\delta$, so $\int v_1^2r_0^p\to0$.

In contrast, $\int w_1^2r_1^p$ stays bounded below. To see this put $D=\operatorname{diag}(d_j^{-2})$. The equatorial average $R(\rho_E^i)(w)$ is proportional, with a constant depending only on $n,i$, to
$$
 \int_0^\infty t^{i/2-1}\det(I+tD)^{-1/2}
 \left(w^T(I+tD)^{-1}w\right)^{-1/2}dt .
$$
Indeed, take the negative $i/2$ moment of $G^TDG$ for a standard Gaussian $G$ on $w^\perp$, separate its independent radius and direction ($i<n-1$), and use the Laplace integral for the negative power. The determinant on $w^\perp$ is the ambient determinant times the indicated inverse quadratic form, by cofactors. For fixed direction of $(w_2,\ldots,w_n)$ the integral is nondecreasing in $|w_1|$, since the first diagonal entry of $(I+tD)^{-1}$ is smallest. Conditioning on that direction and using nonnegative covariance of two increasing functions, the $p$-power normalized density therefore assigns $w_1^2$ expectation at least $1/n$. Comparability gives the asserted lower bound for $r_1^p$.

This contradicts (6) with $H=e_1e_1^T-I/n$, since $p<n$. Thus eccentricities are bounded also in the lower orders.

### 5.3. Conclusion

In each case we have precompactness after the allowed normalization, with uniform inner and outer balls. By convexity a subsequence converges in Hausdorff and hence radial distance. Its limit is centered by (4), and a solution by continuity. The zero-displacement classification, using (5) for arbitrary iterates, gives the unit ball after scale normalization, except at top order with even iterate where the limit may be a centered ellipsoid. In that case apply a further fixed linear map taking the limit to a ball; this preserves (1). Sections 3 and 4 now apply eventually. This rules out any sequence violating the claimed classification with $\|a\|_S\to0$, completing the proof.
