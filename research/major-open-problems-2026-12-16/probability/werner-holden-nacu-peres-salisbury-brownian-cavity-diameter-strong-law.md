# Almost-sure diameter and circumradius laws for Brownian cavities

This is a same-package strengthening of the $L^1$ law and thin-cavity argument in the companion note, not a second result count. For all the size functionals $F$ of that note (in particular diameter and circumradius), with $b_r=r^2\log^2(1/r)$, 
$$
 b_r N_F(r)\longrightarrow \frac{\pi}{2}\int \frac{F(U)^2}{|U|}\,d\mathcal L(U)
 \quad\text{almost surely and in }L^2 \quad(r\downarrow0). \tag{1}
$$
This strengthens the $L^1$ mark transfer by addressing all scales on one path. For every fixed such $F$, constants also give
$$
 \mathcal L\!\left(F(U)/\sqrt{|U|}>t\right)\le C e^{-c\sqrt t}\qquad(t\text{ large}). \tag{2}
$$
The old input is the annular argument of [Holden–Nacu–Peres–Salisbury (2016/2019)](https://arxiv.org/pdf/1609.06627#page=4) and the bounded-mark window estimates of [Werner (1994), Proposition 20](https://link.springer.com/content/pdf/10.1007/BF01192257.pdf#page=23); [Guillaume 2026 Remark 3.8](https://arxiv.org/pdf/2606.11248v2#page=14) identifies the need for additional tail control for normalized diameter. No assertion concerning topological erosion or Brownian polygonal approximation is made.

## 1. Higher inverse-area estimates and ultra-thin cavities

In the setting of HNPS Proposition 2.1, with Brownian motion starting on one of the annular circles and independently exponentially killed at unit rate, let $\mathcal G$ be the family of complementary annular components that cross the annulus. For small annulus radius $\eta$,
$$
 \mathbb E \sum_{V\in\mathcal G} \exp\left(c(\eta^2/|V|)^{1/4}\right)
       \le C/\log(1/\eta) \tag{3}
$$
for a sufficiently small fixed $c>0$. Here is the full change needed in the cited proof. In their Lemma 2.4, with fixed aspect ratios and after scaling to unit outer radius, the polar-rectangle argument gives $\mathbb P(|S|^{-1}>C_1 m^2)\le C n\mu^{m/n}$ for $n$ conditioned paths and $m$ rectangles, as explicitly shown before integrating the tail. Thus for $Y=|S|^{-1/4}$, $\mathbb P(Y>t)\le C n e^{-c_0 t^2/n}$ for $n\ge1$ (enlarge the constant at small $t$). Integrating $a e^{at}\mathbb P(Y>t)$ yields
$$
 \mathbb E e^{aY}\le C_a(1+n)^{3/2}e^{C_0 a^2 n}\qquad(n\ge1)
$$
by $at-c_0t^2/n\le C_0a^2n-c_0t^2/(2n)$; the case of no paths is bounded independently. This is the only change in Lemma 2.4. In Lemma 2.5, replace the increasing inverse-area score by the increasing exponential score in (3). Their finite crossing-component count, the inclusion $G_{\lambda}\subset G\cap U$ for the polar left-boundary approximants, and Fatou's lemma hold unchanged. The conditional right-side paths used in Lemma 2.4 stay independent under that approximation event (the left-rectangle hit requirements concern only the other paths, exactly as in the original proof). Thus summing over the same approximation indices gives an expectation at most $C_a(1+n)^{5/2}e^{C_0a^2n}\mathbb P(\mathcal G^*\ne\varnothing)$, where $\mathcal G^*$ is their restricted crossing family. The latter probability is at most $\mu_0^n$ for a fixed $\mu_0<1$, by the same uniform blocking trial per conditioned path. Choose $a$ small enough to absorb both the polynomial and $e^{C_0a^2n}$ into geometric decay $C\nu^n$, with $\nu<1$. This gives the exponential-score versions of Lemmas 2.5 and 2.6. In Steps 1–4 of their Proposition 2.1, use exactly their finite half-plane families, choice of an annulus not containing the killing point, and conformal change of variables with bounded Jacobian factors (decreasing $c$ to absorb those factors in the exponential score). The conditional path comparison costs $c_\eta^n$ with $c_\eta\to1$ and the killing-after-$n$ bound of Lemma 2.9 is $C/\log(1/\eta)$. Summing $C(c_\eta\nu)^n/\log(1/\eta)$ gives (3). The zero-upcrossing pieces in that proof have a crossing component of area bounded below by a fixed fraction of $\eta^2$, hence bounded score. All conditions and geometric inclusions are those of their Proposition 2.1, not a claim for independent crossings of an arbitrary rough annulus.

In particular for all fixed $p\ge1$ we have $\mathbb E J_p\le C_p/\log(1/\eta)$ for $J_p=\sum_V(\eta^2/|V|)^p$. The same disjoint-area observation gives
$$
 J_p^2\le\left(\sum_V |V|/\eta^2\right)J_{2p+1}\le C J_{2p+1}. \tag{4}
$$
These conclusions use moments of a local crossing score, not independence of many lattice boxes.

Write $T(r,\beta)=\#\{\operatorname{diam}U_i>r,\ |U_i|\le\beta r^2\}$. In the grid detector proof of the companion, each detected annular component has $\eta^2/|V|\ge(16\beta)^{-1}$. A count is bounded either by $(16\beta)^p J_p$ for its annulus, or by $C e^{-c'\beta^{-1/4}}$ times the exponential score from (3). Conditioning at the first disk hit, summing the same expected number of hit cells, and passing to deterministic duration by restricting the exponential scale to $[1,2]$, give
$$
 b_r\mathbb E T(r,\beta)\le C_p\beta^p,\qquad
 b_r\mathbb E T(r,\beta)\le C e^{-c'\beta^{-1/4}}. \tag{5}
$$
The first holds for every fixed $p$, the second with fixed positive constants. For a useful second-moment bound, use (4) and Minkowski over the grid, still at the independent exponential duration. For each center $z$, the conditional bound for a squared score $J_p^2$ after first hit is $C_p/\ell_r$, $\ell_r=\log(1/r)$. Therefore 
$$
 \left\|\sum_z 1_{\{T_z<\tau\}}J_p(z)\right\|_2
 \le C_p\ell_r^{-1/2}\sum_z\mathbb P(T_z<\tau)^{1/2}
 \le C_p r^{-2}\ell_r^{-1/2}.
$$
The last inequality needs no small-ball estimate: the exponential-time maximum has an exponential tail, as follows by splitting at time proportional to $|z|$ and applying the Gaussian maximal bound on that interval, so $\mathbb P(T_z<\tau)\le C e^{-c|z|}$; the mesh is $r/100$. Conditional scaling on $1\le\tau\le2$ compares the squared counts exactly as in the first-moment proof. Hence
$$
 \|b_r T(r,\beta)\|_2\le C_p\beta^p\ell_r^{3/2}. \tag{6}
$$
The same (5)–(6) hold with $F(U)>r$ in place of $\operatorname{diam}U>r$, since $F\le C_F\operatorname{diam}$ and the radius may be reduced by $C_F$ at a fixed cost to constants. By the truncated mark limit of the companion, the difference between the full limiting constant and its mark-squared truncation at $\beta^{-1}$ is bounded by the exponential expression in (5); comparison at $\beta=2/t^2$ proves (2). In particular all polynomial moments of the normalized diameter and circumradius under $\mathcal L$ are finite.

## 2. The moving truncation

For $\ell_r=\log(1/r)$ set $J(r)=\lfloor(\log_2\ell_r)/8\rfloor$ and $u_j=r^2\,2^{-j}$. Let $H_j(U)=1_{\{F(U)/\sqrt{|U|}>r/\sqrt{u_j}\}}=1_{\{G_F(U)>2^{j/2}\}}$, a bounded measurable shape test. Define the area-window integral $Z_j=\sum_{i:u_{j+1}<A_i\le u_j} A_i H_j(U_i)$. A cavity in that area window with $F(U_i)>r$ necessarily has $H_j(U_i)=1$; a cavity in the window with $H_j(U_i)=1$ necessarily has $F(U_i)>r/\sqrt2$. Thus the number of size-$>r$ cavities with $u_{J(r)+1}<A_i\le u_{j_0}$ is at most
$$
 Y_r=\sum_{j=j_0}^{J(r)}u_{j+1}^{-1}Z_j.
$$
Since $A_i/u_{j+1}\le2$ in its window, the first-moment result of the companion at radius $r/\sqrt2$ gives $b_r\mathbb E Y_r\le C2^{-j_0}$ for fixed sufficiently large $j_0$. This comparison does not require quantitative convergence of Werner's expected shape sampling.

The variance estimate in Werner Proposition 20 is uniform for shape tests bounded by one at fixed window ratio $\lambda=2^{-1/2}$. To check the uniformity, the key comparison is the same proof's Lemma 21: all its area-error terms are bounded by the corresponding unmarked localization errors times $\|H\|_\infty^2$, including the terms from a possible change of shape, explicitly bounded by $4\|H\|_\infty^2$ times a two-point indicator of the underlying components changing. Conditioning or approximating the mark is not required. The rest is the fixed split-and-scaling recurrence, with a uniform bounded variance at fixed scale from $\|H\|_\infty^2$ times a fourth moment of the maximum radius. Thus $\operatorname{Var}Z_j\le C(\log(1/\sqrt{u_j}))^{-11/2}\le C'\ell_r^{-11/2}$ uniformly here. By the triangle inequality in $L^2$ without any independence between windows,
$$
 \|b_r(Y_r-\mathbb E Y_r)\|_2
 \le C \ell_r^{-3/4}\sum_{j=j_0}^{J(r)} 2^j
 \le C'\ell_r^{-5/8}. \tag{7}
$$
The remaining cavity contribution has $A_i\le u_{J(r)+1}$, so (6) gives $L^2$ norm at most $C_p\ell_r^{3/2-p/8}$ after normalization. Choose $p>16$. This tends to zero, and via (5) the normalized first moments of the remaining contribution are summable along every fixed geometric grid $r_n=e^{-hn}$, $h>0$. The squared bound in (7) is likewise summable on these grids. Markov's inequality and Borel–Cantelli bound the limsup of the normalized total thin-cavity contribution on each such grid by $C2^{-j_0}$ almost surely. They also bound its limiting $L^2$ norm by $C2^{-j_0}$ on the full continuum of radii, since (6)–(7) had no grid restriction.

For each fixed $j_0$, the complementary count $A_i>u_{j_0}$ converges almost surely to the mark-truncated constant, by the rank-window argument in the companion. This holds in $L^2$ as well: Proposition 4.1 of [Guillaume](https://arxiv.org/pdf/2606.11248v2#page=16) bounds the limsup of the second moment of $u\log^2(1/u)M(u)$ by $(2\pi)^2$, while Le Gall's almost-sure limit is $2\pi$. Thus these area counts converge in $L^2$ and their squares are uniformly integrable as $u\downarrow0$. This dominates the squared normalized count restricted to $A_i>2^{-j_0}r^2$, at fixed $j_0$. Letting $j_0\to\infty$ proves the $L^2$ claim on the full radius continuum and the almost-sure claim on every fixed geometric grid. Intersect the full-probability events for $h=1/m$ and all integer $j_0$. Since $N_F(r)$ is monotone as a function of $r$ and the ratio of adjacent normalizers on grid $h$ tends to $e^{2h}$, sandwich between neighboring grid radii and let $m\to\infty$. This proves (1) with a single event for all $r\downarrow0$ for the fixed mark.
