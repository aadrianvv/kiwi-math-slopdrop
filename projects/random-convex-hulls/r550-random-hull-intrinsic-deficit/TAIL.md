# Exact upper tails and a conditional shape for the face-process limits

Addendum to [POLYTOPE.md](POLYTOPE.md) and [POWER.md](POWER.md). This note concerns the **limiting random variables**. The rate is specified by a deterministic variational problem. No geometric evaluation of that problem is needed in the proof.

## 1. Statement

Fix $1\le j<d$, write $r=d-j+1$, $a=r+\beta>1$ and sum over all $(j-1)$-faces $F$. Use the notation of the two companion proofs, including $\beta>-1$, continuous strictly positive $g$, and $\beta=0$ for the unweighted case. Put
$$
 X_F=F\times C_F,\qquad
 \lambda_F(dw)=\delta_F(w)^\beta\,dw,\qquad
 \mu_F(dz,dw)=g(z)\,dz\,\lambda_F(dw).
$$
The normal measure $\lambda_F$ is homogeneous of degree $a$, locally finite, and has full support on $C_F$.

Let $A=(A_F)_F$ range over tuples of relatively closed subsets of $X_F$, possibly empty. Define $H_{A_F}(\theta,z)$ by (4) of POLYTOPE with $A_F$ in place of $\Pi_F$, using $+\infty$ for an infeasible infimum. Set
$$
 \begin{aligned}
 I(A)&=\sum_F\mu_F(X_F\setminus A_F),\\
 L(A)&=c_{d,j}\sum_F\int_{\mathcal E_F}J_F(E)
                \int_F H_{A_F}(\theta_E,z)\,dz\,dE,\\
 I_j&=\inf_{L(A)\ge1} I(A).
 \end{aligned} \tag{T1}
$$
Thus $Z_j=L(\Pi)$. Multiplication $uA$ for $u>0$ scales **only** normal coordinates $w$ by $u$, so $I(uA)=u^a I(A)$ and $L(uA)=uL(A)$.

**Theorem.** The infimum $0<I_j<\infty$ is attained at a unique tuple $A^*$, with $L(A^*)=1$. Each $A^*_F$ is convex and closed under addition of $\{0\}\times C_F$. We have
$$
        \lim_{t\to\infty} t^{-a}\log\mathbb P(Z_j>t)=-I_j .
 \tag{T2}
$$
Conditioned on $Z_j>t$, the tuple of scaled process supports $t^{-1}\Pi$ converges in probability to $A^*$. For each fixed neighborhood of $A^*$ the conditional probability of its complement is at most $\exp(-c t^a)$ for all sufficiently large $t$, for some $c>0$ depending on the neighborhood. This is a shape for **closed supports**, not a convergence statement about point counts.

## 2. Compactness and the functional

Use one-point compactifications $\widehat X_F=X_F\cup\{\infty\}$ with compatible compact metrics. Equip each support $A_F$ with the Hausdorff topology on $A_F\cup\{\infty\}\subset\widehat X_F$. The product space of supports is compact metrizable by compactness of nonempty compact subsets of a compact metric space under the Hausdorff metric. In particular a convergent sequence approximates every finite point of its limit, and eventually avoids every compact subset of the complement. The cost $I$ is lower semicontinuous by inner regularity of each $\mu_F$. All support events below are measurable: a locally finite Poisson process is a random closed set, as can be checked on the basic hit-open and miss-compact events. The envelope $H$ is jointly Borel in support, direction and $z$: first impose $|w|\le M$ in all combinations. Carathéodory's theorem in the tangential and height coordinates bounds the number of points by $j+1$, and the sublevel conditions at finite cost are closed by compactness. Letting integer $M$ increase gives a decreasing limit.

If $I(A)<\infty$, the first coordinates of $A_F$ are dense in $F$, since any nonempty relatively open tangential set times the full cone has infinite measure. They supply finite enclosing simplices for all $z\in\operatorname{relint}F$. Thus $H_{A_F}(\theta,\cdot)$ is nonnegative, finite, convex and continuous on that relative interior. At vertices one point suffices.

Write $m_F(z)=|(F-z)\cap(z-F)|_{j-1}$ as in (8), with value one at a vertex. We have
$$
 H_{A_F}(\theta,z)\le C\left(\frac{I(A)}{m_F(z)}\right)^{1/a},
 \qquad
       \int_F m_F(z)^{-1/a}\,dz<\infty .
 \tag{T3}
$$
Indeed, if $H>v>0$, then for every $u\in(F-z)\cap(z-F)$ and $w\in C_F$ with $|w|\le v$, at least one of $(z+u,w),(z-u,w)$ is missing: otherwise the midpoint has cost at most $v$. Integrating by symmetry and using $\min_K g>0$ gives $I(A)\ge c m_F(z)v^a$. Integrability follows from the barycentric argument of (8) since $a>1$.

Suppose $A_n\to A$ with $I(A)<\infty$. For each interior $z$ and eligible $\theta$,
$$
                 \limsup_n H_{A_{n,F}}(\theta,z)
                            \le H_{A_F}(\theta,z).
 \tag{T4}
$$
Approximate a finite combination within $\varepsilon$ of the infimum and a fixed enclosing simplex by points of $A_{n,F}$. The first-coordinate error tends to zero, and the perturbed simplex still contains a ball about $z$ of fixed radius in the affine hull. Mixing in a vanishing fraction of simplex points corrects the error at cost $o(1)$. There is no correction at a vertex. Let $\varepsilon$ decrease. Moreover, on any compact subset of $\operatorname{relint}F$ the left-hand envelopes for all sufficiently large $n$ are uniformly bounded for **all** eligible directions: finitely many enclosing simplices suffice, with bounded normal lengths, by compactness. No bound on $I(A_n)$ was used here.

Let $L_\eta$ restrict the tangential integral to distance at least $\eta>0$ from the relative boundary, keeping all vertices. By (T4) and reverse Fatou, $L_\eta$ is upper semicontinuous at finite-cost tuples, even along approximants of infinite cost. On sequences with uniformly bounded costs the full $L$ is upper semicontinuous, now by (T3).

It follows that $I_j>0$ by (T3), and $I_j<\infty$ by removing the relatively open ball $|w|<R$ from one face's support for $R$ large. On a positive-measure compact patch in $\mathcal E_F$, (3) of POLYTOPE gives a uniform height at least $cR$ there, and $J_F$ is bounded below. Compactness and the two semicontinuity statements give attainment; rescaling forces $L=1$ at every minimizer.

## 3. Uniqueness

Replace every finite-cost $A_F$ by
$$
             D_F=\overline{\operatorname{conv}(A_F)
                                  +(\{0\}\times C_F)}.
$$
This does not increase $I$ or change $L$. In fact any point of $D_F$ over an interior $z$ is a limit of combinations with first coordinate tending to $z$, plus cone displacements which only raise the height. The old envelope is continuous at $z$, so the height there is at least the old envelope. By convexity of $D_F$ this holds for combinations as well. Conversely $A_F\subset D_F$. The set $D_F$ has nonempty interior in $\operatorname{aff}F\times U_F^\perp$ by the enclosing simplex and the interior of the cone, and is the closure of that interior. A closed proper subset therefore loses a positive amount of $\mu_F$ mass. Thus every minimizer is already of this convex, cone-upper form.

Take two minimizers $D^1,D^2$. For each $F$ and $z$, let $D_F(z)$ be the Minkowski average of their fibers over $z$ (empty if either is empty). The resulting set in the product space is convex, cone-upper and closed. For closedness, if the means converge then both normal summands stay bounded by (3) for a fixed interior direction, so we can pass to converging subsequences of the summands. At interior $z$ both fibers are nonempty; the envelope of each convex set there is simply the infimum of the linear height over the fiber. These infima average exactly, so $L(D)=1$.

For an upper set in the cone the part of any ray in a closed fiber is a closed terminal interval, possibly empty. Let $\rho(z,\omega)$ denote its initial radius, $+\infty$ if empty, with $\omega\in\operatorname{int} C_F\cap S^{r-1}$. The convention on the base sphere is that it lies in $U_F^\perp$. By polar integration the face's contribution to cost equals
$$
     \frac1a\int_F g(z)\int_{\operatorname{int}C_F\cap S^{r-1}}
               \rho(z,\omega)^a\delta_F(\omega)^\beta\,d\sigma(\omega)\,dz ,
 \tag{T5}
$$
where $\sigma$ denotes ordinary spherical area. Here $\{\rho\le b\}$ is the condition $(z,b\omega)\in D_F$ for $b\ge0$. For the averaged fiber its radius is at most the average of the two original radii. As $a>1$, strict convexity in (T5) gives cost strictly below the optimum unless the radii are equal almost everywhere on every face. Equality of the radii almost everywhere means equality of the sets up to $\mu_F$-null subsets; closed convex sets with the full-interior property above must then coincide. This proves uniqueness.

## 4. Poisson avoidance and exponential approximation

Set $A(t)=t^{-1}\Pi$; it has independent Poisson intensities $t^a\mu_F$, and $L(A(t))=Z_j/t$. For any closed family $\mathscr C$ of supports,
$$
 \limsup_{t\to\infty}t^{-a}\log\mathbb P(A(t)\in\mathscr C)
                            \le-\inf_{\mathscr C} I .
 \tag{T6}
$$
If $0<b<\inf_{\mathscr C}I$, choose at every tuple in $\mathscr C$ compact subsets of its face complements with total mass exceeding $b$. Avoidance of these compacts gives an open neighborhood of that tuple, with probability at most $e^{-b t^a}$. Take a finite subcover and let $b$ increase; a zero infimum is automatic.

To apply (T6), the relative-boundary strip must be negligible at the **exponential** speed, not merely in each fixed moment. By (9) of POLYTOPE, its POWER counterpart, Fatou and bounded $h_K$, for every real $p\ge1$
$$
 \|Z_j-L_\eta(\Pi)\|_p\le C p^{1/a} B_\eta,\qquad
 B_\eta=\sum_F\int_{\text{discarded strip}}m_F(z)^{-1/a}\,dz\longrightarrow0.
$$
Indeed the pointwise limit of $Y_{n,F}$ in those proofs is $H_{\Pi_F}/h_K$, and the constants are independent of $p$. For fixed $\delta>0$, choose $p=(\delta t/(e C B_\eta))^a$ in Markov's inequality for all large $t$ if $B_\eta>0$. This gives
$$
 \lim_{\eta\downarrow0}\limsup_{t\to\infty} t^{-a}
   \log\mathbb P\big(Z_j-L_\eta(\Pi)>\delta t\big)=-\infty .
 \tag{T7}
$$
If $B_\eta=0$ the error vanishes. There is no truncation in $|w|$ here: finite anchor combinations in (T4) give the needed one-sided control regardless of remote points.

For $0<\delta<1$, apply (T6) to the closure of
$\mathscr C\cap\{L_\eta\ge1-\delta\}$. All its finite-cost elements satisfy $L\ge L_\eta\ge1-\delta$ by §2. Combining with (T7), first letting $\eta$ decrease and then $\delta$ decrease, gives
$$
 \limsup_{t\to\infty}t^{-a}\log\mathbb P(A(t)\in\mathscr C,\ Z_j>t)
             \le -\inf\{I(A): A\in\mathscr C,\ L(A)\ge1\}.
 \tag{T8}
$$
The last passage uses compactness and upper semicontinuity of $L$ along bounded-cost sequences. For the matching lower estimate without a shape restriction, require $A(t)\subset u A^*$ componentwise for $u>1$. This has probability $\exp(-u^a I_j t^a)$ and forces $L(A(t))\ge u$ by monotonicity. Let $u\downarrow1$ to get (T2). Finally if $\mathscr C$ excludes a neighborhood of $A^*$ the infimum in (T8) is strictly larger than $I_j$, by the same compactness argument and uniqueness. Division by the probability in (T2) proves the conditional conclusion.
