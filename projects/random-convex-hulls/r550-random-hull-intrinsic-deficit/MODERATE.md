# Joint moderate deviations for all lower intrinsic-volume deficits

Addendum to [POLYTOPE.md](POLYTOPE.md), [POWER.md](POWER.md) and [TAIL.md](TAIL.md). The result is about the **original samples**, not an exchange of two limits. [Grote–Thäle, *Concentration and moderate deviations for Poisson polytopes and polyhedra*, Bernoulli 24 (2018), 2811–2841](https://www.imstat.org/publications/bej/bej_24_4a/bej_24_4a.pdf#page=34) study cumulant-based deviations for different container and fluctuation regimes, including Poisson hulls in the unit ball. The result here concerns joint uncentered lower intrinsic-volume deficits for arbitrary fixed polytopes and the specified interior distance-power laws.

## 1. Statement

Use the sampling assumptions of POWER, including $\beta=0$ for the setting of POLYTOPE. For $1\le j<d$ put $a_j=d-j+1+\beta>1$ and use (T1) separately at each $j$ to define $I_j$, the functional $L_j$ and the unit optimizer $A^{*,j}$. Let $b_n\to\infty$, $b_n=o(n)$ be arbitrary. Put
$$
           s_j=(n/b_n)^{1/a_j},\qquad
           W_{n,j}=s_j\,[V_j(K)-V_j(P_n)].
$$

**Theorem.** In the iid and the Poisson model, $(W_{n,j})_{1\le j<d}$ obeys a large deviation principle on $[0,\infty)^{d-1}$ with speed $b_n$ and good rate function
$$
                       R(x)=\sum_{j=1}^{d-1} I_j x_j^{a_j}.
 \tag{M1}
$$
In particular, for $x\in[0,\infty)^{d-1}$ the event $T_n(x)$ that $W_{n,j}>x_j$ at every **positive** coordinate of $x$ satisfies
$$
              \lim_{n\to\infty}b_n^{-1}\log\mathbb P(T_n(x))=-R(x).
 \tag{M2}
$$
The rescaled sample supports defined below, conditioned on $T_n(x)$, concentrate exponentially at speed $b_n$ on the tuple $A(x)$ consisting of $x_j A^{*,j}$ for $x_j>0$ and the entire corresponding face spaces for $x_j=0$. The assertions exclude the $d$-volume and do not cover $b_n$ of order $n$.

## 2. Compactification and costs at the new speed

For each $(j-1)$-face $F$ let $D_F$ be the orthogonal projection of $K$ into $\operatorname{aff} F$, and use the larger space $X'_F=D_F\times C_F$. Map every sample point $y$ to
$$
                 (z_F(y),s_j(y-z_F(y)))\in X'_F
$$
as in §3 of POLYTOPE. The product of the resulting finite supports over all faces of all dimensions under consideration is denoted $A_n$. Compactify as in §2 of TAIL, now in $X'_F$. Every subsequential limit $A$ of any such realizations lies in the smaller spaces $X_F=F\times C_F$: if the normal coordinate stays bounded then $y-z_F(y)\to0$, hence the first coordinate of any finite limit is in $K\cap\operatorname{aff} F=F$. Write $I(A)$ for the sum of the costs (T1) over the dimensions. The product of the smaller support spaces is closed in the larger one.

On each fixed bounded normal window, the expected counting measure divided by $b_n$ has density (B2) of POWER with $s=s_j$, because $s_j^{a_j}=n/b_n$. Its $L^1$ limit is $\mu_F$ extended by zero outside $X_F$. The expected number of sample points belonging simultaneously to bounded windows for two distinct faces is $o(b_n)$. Indeed divide by $b_n$, integrate in coordinates for the larger or equal dimensional face, and replace the density by its $L^1$ limit. Almost every limiting first coordinate is outside the other affine face hull. Both normal scales tend to infinity, so the indicator for the other window tends to zero there. This is the overlap argument of §3 of POLYTOPE, including nested faces. In particular, if $B_F\subset X'_F$ are fixed compact sets, the probability of simultaneous avoidance is
$$
       \exp\left[-b_n\left(\sum_F\mu_F(B_F)+o(1)\right)\right].
 \tag{M3}
$$
For the Poisson model use the expected count in the physical union; in the iid model use $(1-p_n)^n$ with $n p_n=b_n(\sum_F\mu_F(B_F)+o(1))$ and $p_n=o(1)$. The same holds for fixed bounded Borel windows.

We use the following compactness consequence. For any events $G_n$ specified on sample outcomes, let $\mathscr K$ be the set of limits of supports $A_{n_k}$ obtained from arbitrary realizations in $G_{n_k}$, $n_k\to\infty$. This is compact, as the intersection of the closures of all tails of the possible supports. Then
$$
               \limsup_n b_n^{-1}\log\mathbb P(G_n)
                              \le-\inf_{A\in\mathscr K} I(A).
 \tag{M4}
$$
Indeed, for $0<b<\inf_{\mathscr K}I$, choose at every limit tuple compact sets in $X_F\setminus A_F$ of total mass greater than $b$. Avoiding them is an open neighborhood in the larger support space. Finitely many such neighborhoods cover $\mathscr K$ and contain all possible supports from $G_n$ for large $n$, by compactness. Use (M3) and let $b$ increase. A zero infimum is automatic; an empty limit set means eventually empty events.

## 3. Upper bound for simultaneous exceedances

In the exact last display for the deficit in §5 of POLYTOPE, replace the scale by $s_j$ and write $Y'_{n,F}=b_n^{-1/a_j}Y_{n,F}$. These quantities still satisfy
$$
    \|Y'_{n,F}(E,z)\|_p\le C(p/b_n)^{1/a_j}m_F(z)^{-1/a_j},\qquad p\ge1 ,
 \tag{M5}
$$
by (9) and POWER. For every face restrict the integrals to increasing compact exhaustions of $\mathcal E_F$ and $\operatorname{relint} F$ indexed by $k\to\infty$ (at a vertex keep the whole point). Denote the resulting restrictions by $W_{n,j}^{(k)}$ and $L_j^{(k)}$. Bounded weights and integrability in (T3) show that (M5) gives
$$
  \|W_{n,j}-W_{n,j}^{(k)}\|_p\le C B_{j,k}(p/b_n)^{1/a_j},\qquad B_{j,k}\to0,
$$
where $B_{j,k}$ is the summed integral of $m_F(z)^{-1/a_j}$ on the discarded regions. Taking $p=b_n(\delta/(e C B_{j,k}))^{a_j}$ for each nonzero $B_{j,k}$ and all large $n$ proves, for every $\delta>0$,
$$
 \lim_{k\to\infty}\limsup_n b_n^{-1}\log
      \mathbb P\left(\max_j|W_{n,j}-W_{n,j}^{(k)}|>\delta\right)=-\infty.
 \tag{M6}
$$
Also $\mathbb P(0\notin P_n)\le C e^{-cn}$ by using fixed interior balls around the vertices of a simplex enclosing $0$, after the usual translation.

Consider now an arbitrary deterministic sequence of outcomes with $0\in P_n$, $A_n\to A$ and $I(A)<\infty$, allowing subsequences throughout. We claim
$$
                  \limsup_n W_{n,j}^{(k)}\le L_j^{(k)}(A).
 \tag{M7}
$$
For fixed $E,z$ in the integration region write $y=\pi_E z$, $\theta=\theta_E$, $h=h_K(\theta)$. The balancing map of §4 of POLYTOPE, here called $B:E\to U_F$, sends $\pi_E v$ to $v$ for $v\in U_F$ and $y$ to zero. Its norm is uniformly bounded on the compact integration region by continuity and invertibility of the defining basis map. Sample points with coordinates $(z_i,w_i)$ have projected balance vectors and heights
$$
         z_i-z+s_j^{-1}B\pi_E w_i,\qquad t_i=-\theta\cdot w_i.
$$
For convex weights balancing the first expression to zero, the projected combination is $(1-\sum_i b_i t_i/(s_j h))y$. When the weighted height stays bounded the scalar is eventually in $[0,1]$. Since $0\in P_n$, the segment to that point belongs to the projected hull and
$$
                        hY'_{n,F}(E,z)\le\sum_i b_i t_i .
$$
As in (T4), approximate a finite near-optimal combination from $A_F$ and the anchor simplex by actual sample points. Their normal coordinates stay bounded and their perturbed balances differ by $o(1)$ from the limiting balances. A vanishing fraction of anchor points in the mixture corrects the error, proving the pointwise limsup bound by $H_{A_F}(\theta,z)$. For uniform boundedness, finitely many anchor simplices cover the tangential compact region by their interiors with a fixed positive margin (shrink each open interior slightly before extracting a finite subcover). The perturbations tend to zero uniformly for this finite family, by the bound on $B$, and $h$ is bounded below. Thus at each $E,z$ there is a balanced anchor combination of uniformly bounded height for all large $n$. At a vertex there is no balancing constraint. Reverse Fatou in the exact integral proves (M7).

Let $\mathscr C$ be any closed family in the larger support space. Apply (M4) to the event that $A_n\in\mathscr C$, $0\in P_n$, and the truncated deficits exceed $x_j-\delta$ for the positive coordinates of $x$. By (M7), its finite-cost limits satisfy $L_j(A)\ge x_j-\delta$ at those coordinates. Use (M6) and $n/b_n\to\infty$ to restore the full deficits, then let $\delta\downarrow0$. Compactness and upper semicontinuity of $L_j$ on bounded-cost sequences, proved in TAIL, yield
$$
 \limsup_n b_n^{-1}\log\mathbb P(A_n\in\mathscr C,\ T_n(x))
 \le-\inf\{I(A): A\in\mathscr C,\ A_F\subset X_F,\ L_j(A)\ge x_j\ \forall j\}.
 \tag{M8}
$$
Without a shape restriction the infimum equals $R(x)$ by homogeneity and disjoint dimension blocks. Its unique optimizer is $A(x)$ by TAIL, since cost zero forces the whole space for closed sets by full support. For closed families excluding a neighborhood of $A(x)$ the infimum is strictly larger by compactness.

## 4. Lower bound and remote points

Fix $u>1$ and write $A=A(ux)$. For each face require that all rescaled sample points with $|w|\le M_n$ belong to $A_F$, **also excluding first coordinates outside $F$ in that window**. There is a deterministic sequence $M_n\to\infty$ sufficiently slow that the probability of the simultaneous requirements is
$$
                         \exp[-b_n(I(A)+o(1))].
 \tag{M9}
$$
Indeed for each fixed integer radius use (M3) for the bounded Borel forbidden windows, and diagonalize using monotone convergence of their limiting masses to $I(A)$. This step does not transfer any total variation approximation at exponentially small probabilities.

For every sequence of realizations obeying these requirements we have
$$
                         \liminf_n W_{n,j}\ge L_j(A).
 \tag{M10}
$$
To see it, fix $E\in\mathcal E_F$ and $z\in\operatorname{relint}F$ and retain the notation of §3. Let $v$ be a subgradient at $z$ of $H_{A_F}(\theta,\cdot)$, and let $H=H_{A_F}(\theta,z)$. Every point $(z_i,w_i)\in A_F$ satisfies
$$
                      t_i\ge H+v\cdot(z_i-z).
$$
This includes boundary first coordinates: mix the point with a finite near-optimal combination over $z$ in equal weights, apply the supporting inequality at the interior midpoint and let the error vanish. Outside the window the same inequality holds eventually, because $t_i\ge c_\theta M_n$ by (3) of POLYTOPE and $z_i$ ranges over the fixed compact $D_F$. Hence every sample combination projecting to the line through $y$ has total height $T$ satisfying
$$
                T\ge H-\frac{|v|\|B\|}{s_j c_\theta}T ,
$$
by the perturbed balance identity. There is no subgradient term at a vertex. Writing $q_n=H/(1+|v|\|B\|/(s_j c_\theta))$ gives $T\ge q_n$. Thus no point $(1-v')y$ with $0\le v'<q_n/(s_j h)$ can belong to the projected hull, whether or not the origin belongs to it. Integrating the defining indicator times $(1-v')^{j-1}$ gives $\liminf_n hY'_{n,F}(E,z)\ge H$. Fatou's lemma in the full deficit integral proves (M10).

Since $L_j(A)=u x_j>x_j$ for each positive coordinate, (M10) ensures all these requirements imply $T_n(x)$ for all large $n$; otherwise take a violating subsequence. From (M9) let $u\downarrow1$. This proves (M2) with (M8), and the strict gap in (M8) proves the conditional shape statement.

## 5. From orthants to a large deviation principle

For any relative open neighborhood of $x$ choose a small $\varepsilon>0$ so that the box $\prod_j[x_j,x_j+\varepsilon]$ is contained in it. From $T_n(x)$ subtract the finitely many events $T_n(x+\varepsilon e_j)$. The remainder is in the box, and each subtracted event has strictly higher rate by (M1)–(M2). This proves the open-set lower bound. For a compact set cover each of its points $x$ by a relative open neighborhood requiring only the strict inequalities $y_j>x_j-\varepsilon$ for $x_j>\varepsilon$. By continuity choose $\varepsilon$ at each point so that $R((x-\varepsilon\mathbf1)_+)\ge R(x)-\delta$. A finite subcover and (M2) give the compact upper bound as $\delta\downarrow0$. A union bound for the events $T_n(M e_j)$ gives exponential tightness as $M\to\infty$, hence the closed-set upper bound. The rate is good by positivity of the $I_j$ and continuity. This proves the theorem.
