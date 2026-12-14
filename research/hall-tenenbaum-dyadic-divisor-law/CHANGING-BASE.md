# Changing the base in the Hall–Tenenbaum lower-tail law

**Clarification to [Part I](PROOF.md) and [Part II](EXACT-TAIL.md).** Write $b=\log 2$ and let $\mathfrak c$ be the dyadic constant in Part II. For any fixed $w>0$, let $R_w(n)$ be the number of intervals $[e^{kw},e^{(k+1)w})$, $k\ge0$, containing a divisor of $n$, divided by $\tau(n)$.

For any finite list of fixed widths $w_i>0$ and thresholds $t_i>0$, as $z\downarrow0$,
$$
\begin{aligned}
{\rm dens}\{n:R_{w_i}(n)\le t_i z\text{ for all }i\}
 &\sim \frac{\mathfrak c}{b}\,z\min_i (w_i t_i),\\
{\rm dens}\{n:R_{w_i}(n)\le t_i z\text{ for some }i\}
 &\sim \frac{\mathfrak c}{b}\,z\max_i (w_i t_i).
\end{aligned}
$$
These are natural densities taken first at each fixed $z$. In particular the marginal lower-tail slope at base $e^w$ is exactly $w\mathfrak c/b$. The marginal equivalent is uniform for $w$ in any fixed compact subinterval of $(0,\infty)$, **after** taking natural densities. Either half-open convention gives the same results.

## Which occurrences of $\log 2$ change

In the common independent geometric prime model define
$$
L_w=\lim_{y\to\infty}\frac{|\bigcup_{d\mid m_y}[\log d,\log d+w]|}{w\tau(m_y)},\qquad m_y=\prod_{p\le y}p^{V_p}.
$$
The proofs in Part I apply to each width separately:
* Replace the interval length, the collision cutoff and the grid spacing in logarithms by $w$. All bounded-length pivot estimates apply with constants depending on $w$. The number of possible bin differences in the coprime-factor estimate is still at most four, and strict decrease uses a core pair within $w/2$ in the same dense signed-sum lemma.
* The column sums, the two binary choices per label, the walk increment coefficient $b$, the tilted rate 2 and the drift $\delta=2b-1$ do **not** change. The comparison with the span on a successful height-strip visit costs a constant depending on $w$.
* The integer transfer uses phases $\{\log f/w\}$. Each nonzero frequency still has a divergent reciprocal sum of primes in the good arc by the prime number theorem on fixed-width log intervals. The finite-core function is still a step function with finitely many jumps and circle mean equal to that core's normalized union. The tail-collision argument uses intervals of fixed length $2w$ and otherwise is unchanged.

For endpoints, put $a=e^w$. If no positive integral power of $a$ is an integer, the only possible integral boundary is 1. Otherwise let $r$ be the least positive exponent with $a^r$ integral. If also $a^k$ is integral, then $a^{\gcd(r,k)}$ is rational by Bézout, and integral since a positive power of it is integral. Thus $r\mid k$. For any prime $p\mid a^r$, at most $1+v_p(n)$ boundary points can divide $n$. This is bounded in probability for uniform $n\le N$ as $N\to\infty$, whereas $\tau(n)\to\infty$ in probability. Changing conventions therefore has negligible effect after normalization.

The transfer holds **jointly** to $(L_{w_i})_i$: all finite-core estimates in Part I, §7, are convergence-in-probability estimates for the same $n$, the errors for a fixed finite list are controlled by a union bound, and the vector of small-prime exponents converges jointly. No independence of phases at different widths is required. Each limiting marginal is atomless by Part I, so the finite threshold events above have natural densities.

In Part II the maximizing walk, tilt, local count law, phase averaging and maximizing event $\mathcal A$ all remain exactly as written. The collision estimates with cutoff $w$ give both localization bounds with width-dependent constants. The past microscopic width is now $h_j=w e^{-j}$. In §3.1 this replaces $h_j^{-1}$ by $e^j/w$ in the no-pivot estimate and costs a fixed factor in the prime-to-continuous pivot error; the common kernel limit and the set $K$ are unchanged. In §4 the denominator of (10) is $w\,2^{N_{j,+}(D)}$ and the error factor $R/b$ becomes $R/w$. Thus the limiting variable $\mathcal H$ is multiplied by $b/w$. The formula of Part II yields
$$
\Pr(L_w\le z)\sim \frac{w}{b}\mathfrak c z.
$$

## Joint tails

In the common model, $X_w=wL_w$ is nondecreasing in $w$ by inclusion of intervals before taking limits. For $0<\alpha\le w\le\beta$,
$$
\Pr(X_\beta\le x)\le\Pr(X_w\le x)\le\Pr(X_\alpha\le x),
$$
and both ends are asymptotic to $\mathfrak c x/b$ as $x\downarrow0$. This also proves the stated uniformity on putting $x=wz$. For the intersection of the events $X_{w_i}\le z w_it_i$, use the same sandwich at $x=z\min_i(w_it_i)$, with $\alpha=\min_i w_i$ and $\beta=\max_i w_i$. For their union use it at $x=z\max_i(w_it_i)$. This proves both formulas.
