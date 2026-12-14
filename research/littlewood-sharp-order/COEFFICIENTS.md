# Integral means and coefficients at the critical order

Research draft, companion to [the constant-factor Littlewood theorem](PROOF.md) and [its all-moment extension](ALL-MOMENTS.md). Write $B_b$ for the universal integral means spectrum of bounded univalent functions as in the first note. Work with the following classes:

* $\mathcal U$: analytic univalent $f$ on $\mathbb D$ with $|f|\le1$;
* $\Sigma$: meromorphic univalent $f$ on $\mathbb D$ with expansion $z^{-1}+a_0+\sum_{n\ge1}a_n z^n$. This is the usual exterior class after inversion of the variable.

For a class $\mathcal F$, put
$$
 I_t(r,\mathcal F)=\sup_{f\in\mathcal F}\int_0^{2\pi}|f'(re^{i\theta})|^t\,d\theta,
 \qquad C_n(\mathcal F)=\sup_{f\in\mathcal F}|[z^n]f(z)|.
$$

**Theorem.** For $\mathcal F=\mathcal U$ and for $\mathcal F=\Sigma$,
$$
 I_t(r,\mathcal F)\asymp_t (1-r)^{-B_b(t)}
 \quad(0<t<2,\ 1/2\le r<1),\qquad
 C_n(\mathcal F)\asymp n^{B_b(1)-1}\quad(n\ge1).
 \tag{1}
$$
The map may depend on the radius or on the index. The result is a two-sided estimate up to constants at **every** scale, not an asymptotic equivalent or a numerical determination of the exponent.

The **exponents** and the coefficient-to-means connection are classical. See [Carleson–Jones, *On coefficient problems for univalent functions and conformal dimension*](https://doi.org/10.1215/S0012-7094-92-06605-1), [Makarov–Pommerenke (1997), (1.2)–(1.3), (2.2)](https://afm.journal.fi/article/download/134893/83464/294097#page=2), and [Beliaev–Smirnov (2005), pp. 720–721](https://www.unige.ch/~smirnov/papers/littlewood-j.pdf#page=2). The coefficient modification in §3 below is a version of the Carleson–Jones method. [Eremenko’s problem list](https://www.math.purdue.edu/~eremenko/uns1.html) also records an October 2026 solution by Teng Zhang to a Littlewood question, without a linked manuscript; we cannot yet compare the uniform order with that work. Our focus is the uniform constant-factor order without an arbitrary power loss, via the subharmonic threshold functional $H$.

## 1. A local upper bound

Fix $t\in(0,2)$ and set $\beta=\Pi(t)=B_b(t)-t+1>0$. We use the bound $H(L)\asymp_t L^\beta$ from [§4 of the first note](PROOF.md). Here is a consequence where the centers do not lie on the zero set.

Let $K$ be a compact connected subset of the plane of diameter at least one, and $0\le u\le1$ subharmonic in $B(0,4)$, vanishing on $K$ there. Suppose $y_i$ are finitely many points with
$$
 d_i=\operatorname{dist}(y_i,K)\in(0,1/10],\quad
 |x_i-y_i|=d_i,\quad x_i\in K\cap\overline{\mathbb D},\quad u(y_i)\ge1/L ,
$$
and the balls $B(y_i,c d_i)$ are disjoint, with $0<c<1$ fixed. Then
$$
 \sum_i d_i^t\lesssim_{c,t} L^\beta .
 \tag{2}
$$
The issue is that shifting the centers onto $K$ can introduce overlaps of arbitrarily disparate sizes.

For each $i$ take $R_k=16^k d_i$ through the last $R_k\le1/10$. Put $b_k=\max_{\overline B(x_i,R_k)}u$, and stop at the first $k$ with a next scale and $b_{k+1}\le A b_k$. Take $A$ so large that $16^{2-t}A^{-\beta}<1$. Without a stop, $d_i\gtrsim L^{-\log_A16}$, so by area the sum of $d_i^t$ over such indices is $O(L^{(2-t)\log_A16})$.

For stopped indices, fix $k$ and a dyadic bin $v\le b_k<2v$ with $v=A^k2^l/L$, $l\ge0$. Suppose $B(x_i,R/10)$ and $B(x_j,R'/10)$ meet, with $R,R'$ the two stopping radii and $R'\le R$. On $B(x_j,R)$ the maximum is at most $2Av$ by containment in $B(x_i,16R)$. Iterating the fixed continuum decay (7) of the first note about $x_j$ shows $R'\gtrsim_A R$, since $u$ reaches $v$ at radius at most $R'$. Hence each ball has $O_{A,c}(16^{2k})$ neighbors by area using the original disjoint balls. Color with that many colors to make $B(x_i,R/10)$ disjoint within a color. In a color these are probes for $H(1/v)$, so the total of $d_i^t$ for the bin is $O(16^{(2-t)k} v^{-\beta})$. Summation proves (2).

For use in charts, one may equally allow a complementary continuum containing infinity. Intersect it with a sufficiently large closed disk and adjoin that disk's boundary; the result is compact and connected. Indeed, a putative separation would put the boundary circle on one side, leaving a compact relatively open and closed piece strictly inside the disk, contradicting original connectedness. This modification does not change the local zeros or nearest points in the chart.

### Angular nets

Take a conformal map $f$ of the disk (including the case of a pole at zero) and a net $\zeta_i$ with equal angular spacing comparable to $s=1-r$, $s$ small, on $|\zeta|=r$. Put $y_i=f(\zeta_i)$ and let $d_i$ be their Euclidean distances to the complementary continuum. Then
$$
 \int_0^{2\pi}|f'(re^{i\theta})|^t\,d\theta\asymp_t
 s^{1-t}\sum_i d_i^t,\qquad
 B(y_i,c d_i)\ \text{are disjoint}
 \tag{3}
$$
for some absolute $c>0$. This is Koebe's quarter theorem in both directions and distortion on the mesh, as in the first note. The Green function $G$ of the image with pole $f(0)$ takes value $-\log r\asymp s$ at $y_i$; its zero extension is subharmonic off the pole.

For $\Sigma$, translate to $a_0=0$. The complementary continuum lies in $\overline B(0,2)$, since for any omitted $w$ the normalized univalent $1/(f-w)$ has second coefficient $w$. Its diameter is at least one: if it lies in a closed disk of radius $R$, the inverse is a holomorphic map of the exterior into $\mathbb D$, vanishing at infinity with leading term $1/z$, so $R\ge1$ by Schwarz. Similarly $|y_i|\le2/r$ by the inverse estimate. The Green function is uniformly bounded on any fixed bounded disk: for example the area theorem $\sum_{j\ge1}j|a_j|^2\le1$ gives $|f(z)|\ge1/|z|-O(1)$ on $0<|z|\le1/2$, so inverse moduli at bounded points are bounded away from zero. Apply (2) to a fixed finite cover by charts of radius $1/10$ about nearest points, scaling as in [§1 of the all-moment note](ALL-MOMENTS.md); indices with $d_i>1/100$ cost $O(1)$ by area. This bounds $\sum d_i^t$ by $O_t(s^{-\beta})$, proving the first upper estimate of (1) for $\Sigma$.

For an analytic univalent $f$, let $a=f(0)$, $p=|f'(0)|$, and divide the $y_i$ into dyadic annuli $R\le |y_i-a|<2R$. By Koebe growth $R\gtrsim p$, and $d_i\lesssim R$ since $\operatorname{dist}(a,\partial f(\mathbb D))\le p$ by the inverse Schwarz lemma. On $R/2\le |z-a|\le3R$,
$$
 G(z)\lesssim (p/R)^{1/2} .
$$
Indeed for $z=f(\zeta)$ in this range, $R/2\le p|\zeta|/(1-|\zeta|)^2$ implies both $|\zeta|\gtrsim1$ and $1-|\zeta|\lesssim(p/R)^{1/2}$. In particular a nonempty bin has $R\lesssim p s^{-2}$. For each bin exclude first $d_i>R/1000$, numbering only $O(1)$ by area. The other nearest points can be covered by a bounded number of balls of radius $R/20$ whose fourfold dilates stay within the larger annulus. Apply (2) in each rescaled chart to $G/(C(p/R)^{1/2})$. Including the excluded indices gives
$$
 \sum_{R\le|y_i-a|<2R} d_i^t
 \lesssim_t R^t \big(s^{-1}(p/R)^{1/2}\big)^\beta .
 \tag{4}
$$
For $\mathcal U$, $R\le2$ and $p\lesssim R$, so summing even the cruder $O(R^t s^{-\beta})$ proves the remaining upper estimate via (3). Radii in a compact subinterval of $[1/2,1)$ cost a constant by ordinary interior estimates.

## 2. The matching lower bound for every radius

We use the probe selection in [§§1–2 of the all-moment note](ALL-MOMENTS.md). That selection works for every $0<t<2$: it uses only (1) of that note, $\beta>0$ and $t<2$. We need one extra normalization, namely a pole separated by a fixed positive distance from the complementary continuum.

In the notation of that selection, $K$ is compact connected, of diameter at least one, $|y_i|\le11/10$, and $E'=\{7/4<|a|<13/4\}$. There $G_a(y_i)=G_{y_i}(a)$ denotes the Green function in the component of the complement of $K$ containing both points, extended by zero otherwise. Use $0<p_0<\min(1,\beta)$ as the averaging exponent in (4) of that note. We claim that the part with $\operatorname{dist}(a,K)\le\delta$ can be omitted at arbitrarily small cost in that weighted averaging step. Indeed,
$$
 \sum_i r_i^t \sup_{a\in E''}(L G_a(y_i))^{p_0}\lesssim L^\beta,
 \qquad E''=\{27/16<|a|<53/16\}.
 \tag{5}
$$
The local subharmonic supremum bound used there controls each supremum by a constant times the integral over $\{13/8<|a|<27/8\}$. On this larger annulus (2) and (5) of that note hold with adjusted constants, since the pole is still uniformly separated from $|y|\le3/2$. Integrating those tail bounds and using $\sum r_i^t=O(L^\beta)$ proves (5). Now for $a\in E'$ at distance $\le\delta$ from $K$, apply the continuum decay iteratively at a nearest point, starting at a small fixed radius within $E''$. This gives
$$
 G_{y_i}(a)\le C\delta^{\alpha}\sup_{E''}G_{y_i}
$$
with $\alpha>0$ absolute. Hence this discarded part costs at most $C\delta^{\alpha p_0}L^\beta$, proving the claim.

Choose $\delta$ sufficiently small and carry out the selection. For every sufficiently large real $L$ it gives a pole $a$ with $\operatorname{dist}(a,K)\ge\delta$, a component $\Omega$ containing $a$, and points $y_i$ with
$$
 \sum r_i^t\gtrsim L^\beta,\quad
 \operatorname{dist}(y_i,K)\asymp r_i,\quad
 |y_i-y_j|\gtrsim\max(r_i,r_j),\quad G_a(y_i)\asymp1/L .
$$
Set $\psi(z)=1/(z-a)$, and let $\phi:\mathbb D\to\psi(\Omega)$ be the meromorphic univalent map with pole at zero. Write $\phi(\zeta_i)=\psi(y_i)$. As in (9)–(10) of that note,
$$
 1-|\zeta_i|\asymp1/L,\qquad
 |\phi'(\zeta_i)|\asymp Lr_i .
$$
The absolute residue of $\phi$ is $\lesssim1$, since the whole complement of $\psi(\Omega)$ lies in $|z|\le1/\delta$ by the pole separation, and one applies Schwarz's lemma to the inverse there. Thus multiplying $\phi$ by the reciprocal residue gives a map in $\Sigma$ with derivative at least $c Lr_i$ at each $\zeta_i$.

For a bounded map, choose $b,c\in K$ at distance $1/4$ from one another and of bounded modulus, possible by connectedness and the original centers in $K\cap\overline{\mathbb D}$. On $\Omega$ define
$$
 q(z)=\sqrt{\frac{(z-b)(a-c)}{(z-c)(a-b)}},\quad q(a)=1,
 \qquad h(z)=\frac1{1+q(z)} .
$$
The branch exists by simple connectivity. Its image is disjoint from its negative by injectivity of the cross-ratio. Since $|q'(a)|\gtrsim1$ and $B(a,\delta)\subset\Omega$, it contains a fixed neighborhood of $1$ by Koebe, so misses a fixed neighborhood of $-1$. Thus $h$ is uniformly bounded and univalent. Moreover $|h'(y_i)|\gtrsim1$: in the derivative formula the denominator is bounded by a constant times
$$
 |y_i-b|^{1/2}|y_i-c|^{3/2}(1+|q(y_i)|)^2
 \lesssim |y_i-b|^{1/2}|y_i-c|^{1/2}(|y_i-b|+|y_i-c|),
$$
and the numerator is bounded below. Hence a fixed scalar multiple of $h\circ\psi^{-1}\circ\phi$ belongs to $\mathcal U$ and has derivative modulus $\gtrsim Lr_i$ at $\zeta_i$.

For either map these derivative lower bounds persist, up to constants, on arcs of angular radius $1/L$ around $\arg\zeta_i$ on the common circle of radius $1-1/L$ by distortion. The arcs have bounded overlap: in any angular window of length $2/L$, (10) of the all-moment note makes the corresponding $r_i$ comparable and puts all $\psi(y_i)$ in a ball of radius $O(r_i)$, where separation bounds the number. Thus each integral is at least
$$
 c L^{t-1}\sum_i r_i^t\gtrsim L^{B_b(t)} .
$$
This proves the first part of (1) for every radius close to one. The maps $z$ and $1/z$ cover the remaining compact range.

## 3. Coefficients

The upper bounds follow by integrating the derivative on $r=1-1/n$ and extracting its $(n-1)$st Fourier coefficient, using (1) for $t=1$ and $n\ge2$. For $n=1$ use radius $1/2$.

Here is the finite-index modification for the reverse inequality. Compare [Chuaqui–Osgood–Pommerenke, §2, the Carleson–Jones modification](https://www.mat.uc.cl/~mchuaqui/papers/Coefficients.pdf#page=2). We use an analytic precomposition and a squared Fejér kernel. Let $n$ be large and $r=1-C_0/n$ with $C_0$ a large fixed constant. For a given map $f$ in either class write $g(\theta)=f'(re^{i\theta})$. Then
$$
 \|g'\|_1\le C(1-r)^{-1}\|g\|_1
$$
by the local pre-Schwarzian bound. Use normalized circular measure. Let $J$ be a nonnegative even trigonometric kernel of integral one, degree $\le n/2$, and $\int|\theta|J(\theta)\,d\theta/(2\pi)\lesssim1/n$ on $[-\pi,\pi]$. One can normalize $|\sum_{j=0}^{m-1}e^{ij\theta}|^4$ with $m=\lfloor n/4\rfloor$: its integral is $\asymp m^3$ and its values are $O(\min(m^4,|\theta|^{-4}))$. Thus $\|J*g-g\|_1\le\frac12\|g\|_1$ if $C_0$ is sufficiently large.

The boundary formula
$$
 p(e^{i\theta})=e^{in\theta}\left(J*(\overline g/|g|)\right)(\theta)
$$
defines a polynomial starting at degree at least $n/2$, of degree $\le2n$ and supremum norm at most one. By symmetry of $J$,
$$
 |[z^n]\{f'(rz)p(z)\}|=\left|\int(J*g)\,\frac{\overline g}{|g|}\,\frac{d\theta}{2\pi}\right|
 \ge\tfrac12\|g\|_1 .
$$
For $|\lambda|\le1$, $h_\lambda(z)=rz+\lambda p(z)/(8n)$ maps the disk into itself and is univalent: its derivative differs from $r$ by at most $1/4$ by Bernstein, so has positive real part. For $\mathcal U$ take $f\circ h_\lambda$, and for $\Sigma$ take $r f\circ h_\lambda$ to keep residue one. By differentiating the $n$th coefficient at $\lambda=0$ and applying Cauchy's estimate in $\lambda$, some such map has $n$th coefficient of modulus $\gtrsim\|g\|_1/n$. Using the lower integral bound proves (1) for all large $n$. For finitely many smaller indices use $z/2+z^n/(4n)$ and $1/z+z^n/(2n)$ respectively; the latter is injective since for distinct nonzero disk points the difference of the principal terms exceeds the difference of the polynomial terms.

## 4. Symmetry, away from the phase transition

For context, let $S_m$ consist of analytic univalent $F(z)=z+\sum_{j\ge1} a_{mj+1}z^{mj+1}$, $m\ge1$ an integer. The classical spectral formula is [Makarov, *Fine structure of harmonic measure*, §5, Theorem 5.6 and preceding discussion](https://www.math.caltech.edu/papers/fine.pdf#page=47); see also [Beliaev–Smirnov, *Harmonic Measure on Fractal Sets*, pp. 46–47](https://www.unige.ch/~smirnov/papers/ecm-publ.pdf#page=6) for Szegő's growth question and previous cases. At the level of constant-factor order, for $0<t<2$ and $2t/m\ne\Pi(t)$ we have
$$
 I_t(r,S_m)\asymp_{t,m}
 (1-r)^{-\max(B_b(t),(1+2/m)t-1)}.
$$
For $n\equiv1\pmod m$ and $2/m\ne B_b(1)$,
$$
 C_n(S_m)\asymp_m n^{\max(B_b(1),2/m)-1}.
$$
No new numerical threshold is claimed.

Indeed $F(z)^m=f(z^m)$ for a normalized analytic univalent $f$ with $f(0)=0$, $f'(0)=1$, and conversely the root with derivative one gives such $F$. The correspondence and injectivity follow by rotating by $m$th roots of unity. Then
$$
 |F'(z)|=|z|^{m-1}|f'(z^m)|\,|f(z^m)|^{1/m-1}.
$$
Apply the annulus argument (3)–(4) to $f$ on $|z^m|=r^m$, noting that the modulus of $f$ varies by at most a fixed factor over sufficiently short mesh arcs by local distortion and $d_i\lesssim R$. With $s=1-r$ the bound is
$$
 C_{m,t}s^{-B_b(t)}
 \sum_{\text{dyadic }R:\ c\le R\le C s^{-2}} R^{t/m-\beta/2}.
$$
This is the asserted upper order off the transition. For the lower estimate use $F(z)=z/(1-z^m)^{2/m}$ on an arc of length comparable to $s$ around $1$, and independently take $f=(q-q(0))/q'(0)$ for $q\in\mathcal U$. In the latter case $|F'(z)|\gtrsim_m |q'(z^m)|$ for $|z|\ge1/2$, since $|q(z^m)-q(0)|\le2$ and $|q'(0)|\le1$. Now use (1).

For the coefficient estimate, §3 applies unchanged with $g(\theta)=F'(re^{i\theta})$, since its period $2\pi/m$ makes the polynomial $p$ equivariant under $m$th roots of unity when $n\equiv1\pmod m$. Use $F\circ h_\lambda/r$ to keep the first coefficient one. Small allowed indices are covered by the displayed symmetric Koebe example.
