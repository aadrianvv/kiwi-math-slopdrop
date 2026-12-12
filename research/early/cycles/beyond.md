# Positive perturbations up to and beyond the unit circle

In either of [the two coefficient models](cycles.md) fix $\rho\ge1$ and let $0<\varepsilon_d\le d^{-100}\rho^{-d}$. Then
$$
 \mathbf E N_d(\rho)=
   \mathbf1_{\{\rho>1\}}\frac{\log d}{2\pi}
      +\frac{\sqrt{\log d}}{\pi}+o(\sqrt{\log d}).
$$
This strengthens [Lundberg, Theorem 1.5](https://arxiv.org/pdf/2007.00724#page=6) for the ball law at $\rho>1$, where the upper bound is $O((\log d)^2)$ for $\varepsilon_d\le (2\rho)^{-d(d+3)}/(40\pi\sqrt d)$. The logarithmic term is consistent with the leading asymptotic for the **bifurcating** cycles in [Krishnapur, Lundberg and Nguyen, Corollary 1.2](https://arxiv.org/pdf/2112.05672#page=5). Here we count the actual cycles of the positive perturbation. The power 100 is chosen for convenience.

## 1. Replacing the return map by a polynomial

Use $n=\lfloor(d-1)/2\rfloor$, $F_n(s)=\sum_{m=0}^n Z_m s^m$ and the coupling and notation in [the fixed disk proof](cycles.md). We show
$$
       \mathbf E N_d(\rho)=\mathbf E\#\{s\in(0,\rho^2):F_n(s)=0\}+o(1).
       \tag{1}
$$
With $W(z)=1+z^{2n}$ for real $0\le z\le\rho$, put $G(z)=F_n(z^2)/W(z)$. Work first on the event that the unscaled entries up to degree $d$ have modulus at most $d$, which fails with exponentially small probability. On that event
$$
 \|G\|_{C^2[0,\rho]}\le d^8,
 \qquad \|H_d/W-G\|_{C^1[0,\rho]}\le d^{-80}                  \tag{2}
$$
for large $d$, with $H_d$ as in the fixed disk proof.

Here are details. On the complex disk of radius $\rho+3/d$ the scaled angular terms satisfy $|\eta a|+|\eta b|\le C_\rho d^{-98}$ deterministically by summing $O(d^2)$ monomials with scaled coefficients bounded by $\varepsilon_d$. Initial points within $\rho+2/d$ give full turns with radial change $O_\rho(d^{-98})$. For each real $z\in[0,\rho]$ and $|w-z|\le 2/d$, the powers $w^k$ for $0\le k\le d$ have modulus $O_\rho(W(z))$ by comparing with $(\max(1,z)+2/d)^d$. Thus $a,b$ and their first two radial derivatives are bounded by $O_\rho(d^5 W(z))$ on the event specified above. For initial points in $|w-z|\le1/d$, replacing the trajectory by $w$ and the angular denominator by one in the integrated logarithmic derivative divided by $\eta$ costs $O_\rho(d^{-93} W(z))$. Exponentiation adds at most the same error since the original logarithmic increment is $O_\rho(d^{-98})$. Cauchy's estimate for the difference $H_d(w)-F_n(w^2)$ and $|W^{(j)}(z)|\ll d^j W(z)$ for $j=1,2$ give (2), including the bound for $G$ by differentiation.

The density of $Z_m$ is $O(\sqrt{m+1})$ by conditioning on all but one pure-power term. The density of $G(z)$ is therefore $O_\rho(\sqrt d)$, using $Z_0$ when $z\le1$ and $Z_n$ otherwise. On $[d^{-20},\rho]$ the joint density of $(G,G')$ is $O_\rho(d^{20})$. For $z\le1$ keep $Z_0,Z_1$ free, giving determinant $2z/W(z)^2$. Above one keep $Z_{n-1},Z_n$ free, giving determinant $2z^{4n-3}/W(z)^2\gg_\rho1$.

Except with probability $O_\rho(d^{-10})$, the following hold along with (2).
* $|G(0)|,|G(\rho)|>d^{-11}$.
* There is no $z\in[d^{-20},\rho]$ with both $|G(z)|,|G'(z)|\le d^{-50}$.

For the second assertion use a grid of mesh at most $d^{-60}$ and $O_\rho(d^{60})$ points, double the thresholds by (2), and apply the joint density bound. Below $d^{-20}$ the derivative bound ensures $|G|>d^{-11}/2$. Consequently along the straight homotopy from $G$ to $H_d/W$ all zeros in $[0,\rho]$ are simple and remain away from both endpoints. Their number is constant by compactness and the implicit function theorem. Further, no such zero lies within $d^{-21}$ of $\rho$, by (2) and the endpoint bound. The radial displacement $O_\rho(d^{-98})$ thus ensures that every fixed point counted gives a cycle inside the disk.

On the exceptional event use Jensen as in the fixed disk proof with outer radius $\rho+1/d$. Deterministically
$$
   N_d(\rho)\le C_\rho d\log\frac{C_\rho(\rho+3/d)^d
         \sum_{1\le j+k\le d}(|A_{jk}|+|B_{jk}|)}{|A_{10}+B_{01}|}.
$$
The numerator bound follows by integrating the angular equation before removing $\eta$ and the denominator bound uses the exact linearized multiplier. This upper bound has $L^2$ norm $O_\rho(d^2)$ by bounded density of the trace and the first moment of the sum (use $\log^+ x\le\log(d^2)+\log^+(x/d^2)$). Cauchy–Schwarz and the deterministic polynomial degree bound give (1).

## 2. Interior zeros of the polynomial

For $0<s<1$ put $T=1-s^2$, $J=\log(1/T)$ as before. In the joint limit $s\to1$, $nT\to\infty$, the three covariance equivalents and the normalized local limit argument in [§2](cycles.md#2-a-local-limit-calculation-at-the-critical-variance) apply verbatim to $F_n$. Indeed the omitted variance sums are negligible by geometric decay. Thus the zero density is asymptotic to $1/(\pi T\sqrt J)$ there.

For explicit endpoint control, whenever $s\to1$, $n\to\infty$, the value and derivative variances have orders $\log M$ and $M^2$, respectively, for $M=\min(n,1/T)$, and their covariance is $O(M)$. These follow by summing to $M$ for the lower bounds and bounding by both the finite and infinite sums for the upper bounds. The largest standardized coefficient in the two coordinates is $O((\log M)^{-1/2}+M^{-1/2})$. Thus the same joint normal limit gives zero density $O(M/\sqrt{\log M})$ uniformly near the endpoint for large $n$. The part $T\le(\log n)/n$ contributes $O((1+\log\log n)/\sqrt{\log n})$. Compact subintervals away from one contribute $O(1)$ by conditioning on $Z_0$ and bounding the derivative first moment. Integrating the equivalent over the remaining part, first cutting off at a fixed small $T$ and then taking that cutoff to zero, gives
$$
      \mathbf E\#\{s\in(0,1):F_n(s)=0\}\sim\frac1\pi\sqrt{\log n}.
$$

## 3. Exterior zeros to smaller error

When $\rho>1$ use $Y(s)=s^n F_n(1/s)$ on $\rho^{-2}<s<1$. Continue to use $T=1-s^2$ and let $C=8\pi v$ as in the fixed disk proof. We show that the contribution of this interval is $(\log n)/(2\pi)+O_\rho(\log\log n)$.

On any compact part away from one, conditioning on $Z_n$ and using $\mathbf E|Y'|=O_\rho(n^{-1/2})$ gives a bounded contribution. The latter bound follows by summing the variances for terms with index $j\le n/2$ in $Y$ and using geometric decay for the rest. For $nT\le 20\log\log n$, the density of zeros is $O(n)$. To justify this bound, normalize $Y(s)$ and $Y'(s)$ by the same factor $\sqrt{\mathbf E Y(s)^2}$ and divide the latter by $n$ as well. Call the resulting coordinates $U,V$. Their variances are 1 and at most $1/s^2$. The density of $U$ is bounded below on a fixed neighborhood of zero in this range for large $n$. Indeed the variance of $Y$ from $j\le n/2$ is at least $c/(1+nT)$ by summing the first $c'n/(1+nT)$ terms. Each term variance there is $O(1/n)$. For $j>n/2$ each is at most $C'e^{-nT/2}$ and the terms with $n-j\le\sqrt n$ together have variance at least $c e^{-nT}\log n$. Thus the largest variance fraction tends to zero, using the latter bound when $nT$ stays bounded and the former when it diverges. Lyapunov and log-concavity as in the fixed disk proof give the claimed lower bound.

In fact for a joint log-concave density $p$ of $(U,V)$ with these bounds, $\int |y|p(0,y)dy=O(1)$. Write $h_a(x)=\int_{a}^\infty p(x,y)dy$ for $a\ge1$. The densities $p$ assign uniformly positive mass to each of two strips $\pm x\in[c,2c]$, $|y|\le C'$ by the marginal lower bound and Chebyshev. For each sign choose $x_*$ there with $\int_{-C'}^{C'}p(x_*,y)dy\ge c'$. For $a>2C'$, interpolating that slice with the slice at 0 restricted to $y\ge a$, Prékopa–Leindler gives
$$
  \Pr(V\ge a/4)\ge c''\min\{1,h_a(0)\}
$$
by integrating interpolated slices at $t x_*$ for $1/4\le t\le1/2$. This and Chebyshev give $h_a(0)=O(a^{-2})$ for large $a$. The marginal density at zero is bounded above by the same univariate convergence argument. Reflection and integration in $a$ prove the estimate. Hence this entire endpoint contributes $O(\log\log n)$.

In the remaining region $nT\ge20\log\log n$, with $T$ small, take
$$
     U=\sqrt{nT/C}\,Y,\qquad V=\sqrt{nT^3/C}\,Y'.
$$
The covariance matrix is
$$
 \Sigma=\begin{pmatrix}1&1\\1&2\end{pmatrix}
                 +O(T+1/(nT)).
$$
Indeed replace $c_{n-j}^2$ by $C/n$ for $j\le n/2$ with relative error $O((1+j)/n)$ and sum geometric moments of degrees zero through three. The full geometric model gives entries $1,s,1+s^2$. The omitted geometric tails cost $O((1+nT)^2 e^{-nT/2})$, and the actual remaining terms cost $O((1+nT)^3 e^{-nT/2}\log n)=O(1/(nT))$. The largest vector coefficient of the standardized variables $Z_{n-j}/c_{n-j}$ has norm at most
$$
      b=C'\big(\sqrt T+1/\sqrt{nT}\big)
$$
by the same tail bound and $\sup_j(1+jT)s^j=O(1)$.

We record the quantitative estimate for the normalized density $p$:
$$
      \int |y|p(0,y)dy=\frac{\sqrt{\det\Sigma}}{\pi\Sigma_{11}}+O(b^{1/6}).
$$
For $T\to0$ and $nT\to\infty$ the joint normal limit gives uniform two-sided density bounds on compact sets and uniform exponential tails as before. The partial moments $h_\pm(x)=\int y_\pm p(x,y)dy$, log-concave by Prékopa, therefore have positive lower and finite upper bounds on $[-2,2]$, and are uniformly Lipschitz on $[-1,1]$ by log-concavity. This also holds for the matching Gaussian. For a smooth bump $\psi\ge0$ of integral one supported in $[-1,1]$, replace the left side by $\mathbf E[\psi(U/\delta)|V|/\delta]$ with error $O(\delta)$. Smooth $|y|$ by convolution with $\psi(\cdot/\delta)/\delta$ and cut off smoothly beyond $1/\delta$, vanishing at $2/\delta$. This costs $O(\delta)$ by the density bounds and gives a test function with third derivatives $O(\delta^{-5})$. Replacing summands one by one by Gaussians of matching covariance costs $O(b\delta^{-5})$ by Taylor's theorem through order two, since the sum of cubed coefficient norms is at most $b\operatorname{tr}\Sigma$ and third absolute moments are uniformly bounded. Undo the smoothing for the Gaussian and take $\delta=b^{1/6}$ to prove the estimate.

The zero density in this region is thus
$$
      \frac{1}{\pi T}+O\left(\frac{T^{1/12}+(nT)^{-1/12}}{T}\right).
$$
The error integrates to $O(1)$, and the leading term integrates to $(\log n)/(2\pi)+O_\rho(\log\log n)$. The area formula used here applies by conditioning on $Z_n$ just as in the fixed disk proof. This finishes (1) and the asserted asymptotic.
