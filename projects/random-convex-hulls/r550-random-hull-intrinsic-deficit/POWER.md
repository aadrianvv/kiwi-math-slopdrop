# Face-process limits for distance-power densities

Research addendum to [POLYTOPE.md](POLYTOPE.md). Equation numbers without the prefix B refer to that proof. This concerns interior distance-power sampling in fixed polytopes. It is not the beta model in a ball; for that model and its face asymptotics, see [Kabluchko–Thäle–Zaporozhets](https://arxiv.org/abs/1805.01338).

For a fixed full-dimensional polytope $K$ let $\delta(x)=\operatorname{dist}(x,\partial K)$ for $x\in K$. Suppose the probability density in its interior is
$$
                   g(x)\delta(x)^\beta,\qquad \beta>-1 ,
$$
where $g$ is continuous and strictly positive on the closed polytope, and includes the normalizing constant. No sampling from the boundary itself is included.

**Theorem.** For a face $F$ of dimension $j-1$, $1\le j<d$, put $r=d-j+1$, $a=r+\beta>1$ and use $s_{n,F}=n^{1/a}$. Replace the intensity in (4) by
$$
       g(z)\,\delta_F(w)^\beta\,dz\,dw\quad\text{on }F\times C_F,\qquad
       \delta_F(w)=\operatorname{dist}_{U_F^\perp}(w,\partial C_F).
 \tag{B1}
$$
Then (1) holds with exponent $1/a$ and the resulting (5), including independence and convergence of all joint moments. Both tail bounds in (2) hold with power $a$ in place of $r$. This includes both sampling models.

## Proof

Choose unit outward facet normals $n_i$, offsets $h_i$, and slacks $l_i(x)=h_i-n_i\cdot x$, so $\delta(x)=\min_i l_i(x)$ in $K$. If $I_F$ is the set of incident facets, then
$$
 \delta_F(w)=\min_{i\in I_F}(-n_i\cdot w)
$$
in the cone: this is the radius of the largest ball centered at $w$ satisfying all the defining inequalities. Powers on null boundaries may be defined arbitrarily. The measure (B1) is locally finite; for negative $\beta$ use the upper bound by the sum of the individual incident slack powers, locally integrable since $\beta>-1$. Its mass in a normal ball of radius $t$ is proportional to $t^a$ by homogeneity. Thus the positivity, enclosing-simplex and void arguments in (3)–(5) and §6 apply.

On a bounded window the scaled intensity now is
$$
        g(z+w/s)[s\delta(z+w/s)]^\beta
                       \mathbf1_{\{z+w/s\in K\}}\,dz\,dw ,
 \tag{B2}
$$
as $n=s^{r+\beta}$. It converges pointwise almost everywhere to (B1), with zero off the limiting domain. For $\beta\ge0$ ordinary bounded domination follows from any incident slack, since $s l_i(z+w/s)=-n_i\cdot w$ there. For $-1<\beta<0$ bound (B2) by the sum of all positive slack powers $[s l_i(z)-n_i\cdot w]^\beta$ on the domain, times a constant. The incident terms have a common integrable bound as just noted. Every nonincident term has $L^1$ norm $O_M(s^\beta)=o(1)$ on the bounded window $|w|\le M$ and bounded $z$-range. In fact, if $l_i$ is constant on $\operatorname{aff}F$, the constant is positive. Otherwise use $l_i(z)$ as one coordinate: integrating the power where $l_i(z)-n_i\cdot w/s>0$ gives at most a constant times $s^\beta\int_0^{C_M} t^\beta\,dt$. Hence convergence holds in $L^1$ also for negative $\beta$ (truncate the densities at the common integrable bound and discard an $o(1)$ excess). In the two-window calculation of §3 we may replace the density by its $L^1$ limit before multiplying by the indicator for the other window. The same larger-dimensional-face argument then proves that all overlaps have vanishing mean. This establishes the joint coupling and leaves the proof of (7) unchanged.

In §5 use the same symmetric product around $(1-v)z$, choosing $\varepsilon$ so $B^d(0,2\varepsilon)\subset K$. At all its points the slacks are at least $\varepsilon v$, and at least one incident facet gives slack at most $C v$ because the tangential factor is contained in $F$. Thus the density is bounded below by $c v^\beta$ on the product, for either sign of $\beta$. The prescribed interior simplex balls after undoing the John normalization therefore have probabilities at least $c v^{r+\beta}m_F(z)$. For $v\ge1/2$ a smaller fixed ball at the target lies a fixed distance inside $K$. The same calculation gives
$$
                 \|Y_{n,F}(E,z)\|_p
                       \le C\,p^{1/a}m_F(z)^{-1/a},\qquad p\ge1 .
$$
This integrates since $a>1$, by the proof of (8). Thus the joint moment argument and the upper-tail estimate go through with the new exponent; the lower bound on the upper tail in (2) uses the void probability with power $a$ noted above. This proves the theorem.
