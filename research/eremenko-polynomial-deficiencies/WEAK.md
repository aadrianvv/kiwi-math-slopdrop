# No logarithmic loss at the weak deficiency endpoint

Research draft. We use [the spectrum characterization](SPECTRUM.md) and its notation. Here $p=p_*$, so $0<p<1$ and, for $t=1+p$, $\Pi(t)=p$.

**Theorem.** For the annular data of (4) in that note,
$$
 \#\{k:d_k\ge\tau\}\ \le\ C_u \tau^{-p}\qquad(\tau>0).
 \tag{1}
$$
This is valid also for the essential infimum over $I=[4/3,5/3]$ in place of the infimum there. If $f$ is a transcendental entire function of **lower** order at most $B<\infty$, then
$$
 \#\{a\in\mathbb C:\delta(a,f)\ge\tau\}\ \le\ C_B\tau^{-p}.
 \tag{2}
$$
Thus the nonincreasing rearrangement satisfies $\delta_k\lesssim_B k^{-1/p}$, with no logarithmic loss. No larger decay power works for all finite orders, by [the lower examples](SPECTRUM.md). We do not infer strong summability at $p$.

## 1. Critical packing for disks of arbitrary radii

Let closed disks of positive radii $r_i\le1$ and centers $z_i\in\overline{\mathbb D}$ have
$$
 |z_i-z_j|\ge10\max(r_i,r_j)\qquad(i\ne j).
$$
Let $\omega_i$ be the harmonic mass from infinity of disk $i$ for the exterior of their union. We claim that for every finite such family,
$$
 \sum_i r_i^t\omega_i^p\le C.
 \tag{3}
$$
We use only the **off-endpoint equal-radius** packing bound (7) in [§2 of the spectrum note](SPECTRUM.md). The self-similar repetition of a configuration and multiplicative lower comparison of its harmonic masses are related to [Makarov, *Fine structure of harmonic measure*, §5, proof of (5.3)](https://www.math.caltech.edu/papers/fine.pdf#page=39). Here we need the endpoint moment with a uniform constant, and radii need not be comparable.

Write $w_i=r_i^t\omega_i^p$. Among closed balls of radius $0<R\le2$, maximize
$$
 R^{-t} W,\qquad W=\sum_{|z_i-z|\le R,\ r_i\le R} w_i .
$$
The maximum exists by finiteness. Delete all other disks and translate and scale by $1/(100R)$ about $z$. The retained disks now have centers $a_i$ and radii $b_i$, all lying in $|z|\le0.02$; their harmonic masses $\beta_i$ are at least the original $\omega_i$ by monotonicity, as seen by comparing Green functions and taking radial means about the disk. Thus
$$
 \sum b_i^t\beta_i^p\ge c\sum_{\rm original} w_i .
 \tag{4}
$$
The normalized union $K$ has logarithmic capacity bounded below by an absolute positive constant (here and below constants can depend on $p$). Indeed distribute probability $w_i/W$ uniformly in area on each retained disk. A ball of radius $s$ meets disks of radius $\le s$ of total probability $\lesssim s^t$ by the maximizing property applied to the concentric double ball after scaling back, using the trivial bound for larger $s$. At most one disk of radius $b_i>s$ meets the ball, and its contribution is $\lesssim b_i^t(s/b_i)^2\lesssim s^t$ by applying the same maximizing property to that disk itself. This growth bound gives bounded logarithmic energy by radial integration, proving the capacity assertion.

Let $S_i(z)=a_i+b_i z$, $S_v=S_{i_1}\circ\cdots\circ S_{i_m}$ for a word $v=(i_1,\ldots,i_m)$, and $b_v=\prod_{j=1}^m b_{i_j}$. For $n\ge1$ form $K_n$, the union of the images of the closed unit disk by all words of length $n$. These disks still satisfy the separation condition (use the first differing letter, with the descendants inside the parent disks, in fact inside their concentric $0.02$-dilates for a proper descent). Denote the exterior Green function with pole at infinity by $G_n$.

If $\omega_v^{(n)}$ is the mass of a disk of $K_n$, then
$$
 \omega_v^{(n)}\ge c_0^n\prod_{j=1}^n \beta_{i_j}
 \tag{5}
$$
with $c_0>0$ independent of the normalized configuration. Indeed $G_n$ on $|z|=2$ is bounded below by an absolute positive constant by comparison with a disk. If $|v|<n$ and $G_n\circ S_v\ge H$ on $|z|=2$, then
$$
 G_n\circ S_v\ge c H G_1\qquad (|z|\le2,\ z\notin K).
$$
This follows by comparison, since $\sup_{|z|=2}G_1\le C$ by the capacity bound, all descendants are inside $K$ in these coordinates, and other branches miss the enlarged disk by separation. On $|z-a_i|=2b_i$ one has $G_1\gtrsim \beta_i$ by the radial mean formula (5) of the spectrum note and Harnack. This gives the induction. At the last stage take the radial mean at twice the terminal radius, equal to $\omega_v^{(n)}\log 2$, giving (5).

For any fixed $q>p$,
$$
 \sum_{|v|=n} b_v^t(\omega_v^{(n)})^q=O_{K,q}(1+n).
 \tag{6}
$$
In fact there are $O_K(1+n)$ dyadic radius classes. Within each class delete the other disks and reduce the retained radii to the smallest radius of that class. Each mass decreases by at most a factor two: at twice its original radius the radial mean of the new Green function is at least the old mean, and the coefficient multiplying the new mass is at most $\log4$ instead of $\log2$. The equal-radius bound (7) of the spectrum note gives (6). By (5) the left hand side is at least
$$
 \left(c_0^q\sum_i b_i^t\beta_i^q\right)^n.
$$
First let $n\to\infty$, then $q\downarrow p$. This gives (3) by (4), without any uniformity requirement on the constant in (6).

## 2. An amplitude-band estimate

Retain the Whitney squares $Q$ of $D=\{u<0\}$ meeting the band of radii $I$ as in [§3 of the spectrum note](SPECTRUM.md). Write $x_Q$ for the center and $\ell_Q$ for the side length. All but finitely many are small enough for the following construction. Fix a small absolute $R_0>0$ so their concentric balls of radius $100R_0$ stay compactly in the annulus. Split the centers into boundedly many patches, each inside a ball of radius $R_0$. On the compact enlargements used below write $M$ for an upper bound on $1+u^+$.

Choose a fixed large Whitney constant $C_1$ and define
$$
 R_k(Q)=C_1\,10^k\ell_Q,\qquad
 b_k(Q)=\sup_{B(x_Q,R_k(Q))} u^+
 \quad (0\le k\le k_{\max}(Q)),
$$
where $k_{\max}$ is the last integer with $R_k(Q)\le R_0$. As in (13) of the spectrum note, submean at a point of $D^c$ at distance $O(\ell_Q)$ shows
$$
 \int_Q -u\,dA\le C\ell_Q^2 b_0(Q).
 \tag{7}
$$
Indeed the ball defining $b_0$ can be taken to contain a ball about that point containing $Q$.

Put $A_Q=\ell_Q b_0(Q)$. We claim
$$
 \sum_{A_Q\ge s}\ell_Q\le C_M s^{-p}\qquad(s>0).
 \tag{8}
$$
This does **not** follow by directly applying (3) to all central Whitney disks: a larger neighborhood of a square may contain arbitrarily many smaller disks which screen the center.

Fix $A>1$ so large that $A^p>100$ and $t+p\log_{10} A>2$. Stop a square at the first $k<k_{\max}$ with $b_{k+1}\le A b_k$. For squares never stopping, $b_0\le M A^{-k_{\max}}\le C M\ell_Q^{\log_{10} A}$. Thus $\sum\ell_Q A_Q^p<\infty$ over these squares, bounded in terms of $M$ by disjointness in area. Their contribution to (8) follows.

For a fixed stopping index $k$ and a fixed patch, consider a band
$$
 a\le\ell_Q b_k(Q)<2a .
$$
The balls of radii $2R_k(Q)$ in this band have intersection graph of degree $O_A(10^{2k})$. In fact if two meet and $\ell'\le\ell$, the smaller $R_k$-ball is contained in the larger $R_{k+1}$-ball. Hence $b_k'\le A b_k$, which by the band forces $\ell'\ge\ell/(2A)$. Disjointness in area of Whitney squares now bounds the number of neighbors in a ball of radius $O_A(10^k\ell)$. Color into $O_A(10^{2k})$ disjoint families of these doubled balls.

In one color put a disk of radius $\ell_Q/4$ at each $x_Q$ and denote the harmonic masses by $\omega_Q$. Then
$$
 b_k(Q)\le C M (k+1)\omega_Q .
 \tag{9}
$$
It suffices to prove this for any finite subfamily, with the masses taken in that subfamily. As in (13) of the spectrum note, $u^+$ is bounded by $C M$ times the exterior Green function near this patch, by comparison with the Green function of a disk on a fixed outer circle. On the concentric circle about $x_Q$ of radius $3R_k(Q)/2$ the Green function has mean $\omega_Q\log(6 C_1 10^k)$ by separation. Harnack there and the maximum principle inside give (9). Applying (3) after a fixed rescaling gives for this color
$$
 \sum_Q \ell_Q \le a^{-p}\sum_Q \ell_Q^t b_k(Q)^p
 \le C M^p(k+1)^p a^{-p}.
$$
For a square stopped at $k$, $\ell_Q b_k(Q)\ge A^k A_Q$. Thus to prove (8) sum the bands starting with $a=A^k s$ and successively doubling, then sum the colors and patches and finally the indices $k$. The resulting bound is at most a constant times
$$
 M^p s^{-p}\sum_{k\ge0}10^{2k}(k+1)^p A^{-kp},
$$
as required.

## 3. Clipping and transfer

For each label counted in (1), divide its angular integral by $\tau$ and clip at one. This is one for almost every radius in $I$. Clipping is subadditive, so integrating in radius and summing over labels gives at most the sum over squares of their clipped contributions, times $1/|I|$. Each contribution costs at most both the projection length $O(\ell_Q)$ and the area integral in (7) divided by $\tau$ up to a fixed factor. Thus apart from the finitely many large squares the bound is
$$
 C\sum_Q \ell_Q\min(1,A_Q/\tau)
 = \frac C\tau\int_0^\tau\sum_{A_Q\ge s}\ell_Q\,ds
 \lesssim_M \tau^{-p}
$$
by (8) and $p<1$. Large squares clipped to the band contribute at most $C\min(1,\|u\|_{L^1(\text{band})}/\tau)$ altogether. This proves (1); the constant is uniform given bounds on $M$ and this last norm.

For (2) repeat the entire-function transfer of [§3 of the spectrum note](SPECTRUM.md), now choosing arbitrarily large $R_j$ with $T(16R_j,f)\le16^{B+1}T(R_j,f)$. Such doubling along a sequence only needs lower order at most $B$, by iteration if it fails. In the limit the subharmonic function $u$ there is bounded above on $|z|\le3$ by a constant depending only on $B$, and $u(0)\ge0$ by evaluation at $z_0/R_j$ for fixed $f'(z_0)\ne0$ and Hartogs' lemma. Thus submean gives a uniform $L^1$ bound on the band. Each deficient constant of deficiency $\ge\tau$ produces a distinct label of essential infimum at least $2\pi\tau$, so (1) proves (2).
