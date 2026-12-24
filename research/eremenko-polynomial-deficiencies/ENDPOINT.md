# Strong summability at the critical deficiency exponent

Research draft. We use [the spectrum characterization](SPECTRUM.md) and its notation. Here $p=p_*$, so $0<p<1$ and, for $t=1+p$, $\Pi(t)=p$.

**Theorem.** For the annular data of (4) in that note,
$$
 \sum_k d_k^p<\infty .
 \tag{1}
$$
This is valid also for the essential infimum over $I=[4/3,5/3]$ in place of the infimum there. For every transcendental entire function $f$ of **lower** order at most $B<\infty$,
$$
 \sum_{a\in\mathbb C}\delta(a,f)^p\le C_B .
 \tag{2}
$$
Thus the summability range in each problem, over all finite orders in the entire case, includes its critical exponent. By [the lower examples](SPECTRUM.md), no smaller positive power suffices.

The issue at equality is summing over scales. Even with sharp harmonic-measure estimates at every scale, disks from smaller Whitney squares can screen a larger disk. We overcome this by putting all disks in place initially, opening an aperture near a nearest zero for each square, and showing that the loss in previously counted harmonic masses costs less than the gain from that aperture.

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

## 2. The cost of clearing a ball

Consider any finite family of disks with centers $x_j$, radii $b_j$ and separation by ten times the larger radius as above. Let $G$ be the exterior Green function with pole at infinity, extended by zero, and $\omega_j$ its harmonic masses. Delete all disks meeting the closed ball $\overline B(y,R)$, calling their index set $J$. Suppose at least one disk remains, $b_j\le R/10$ for $j\in J$, and denote the new Green function by $\widetilde G$. Then
$$
 \sum_{j\in J} b_j^t\omega_j^p\ \le\ C R^t\,\widetilde G(y)^p.
 \tag{7}
$$
In particular the right side uses the Green function **after** deletion and the masses are taken **before**.

By translation and dilation let $y=0,R=1$. Then $\widetilde G\ge G$ everywhere and $\widetilde G$ is positive harmonic on the unit disk. Decompose the deleted disks according to dyadic $s=1,1/2,\ldots$ with
$$
 s/2<\max(b_j,1-|x_j|)\le s .
$$
We will show that the contribution at this scale is $\lesssim s^{t-1}\widetilde G(0)^p$, summable since $t>1$.

First take $b_j\ge s/100$. Then $-b_j\le1-|x_j|\le s$. Move $x_j$ radially towards zero by $3b_j$, continuing on the diameter if necessary, to a point $z_j$ (choose any diameter at zero). The balls $B(z_j,b_j)$ are disjoint, inside the unit disk, and in the boundary strip $1-|z|\le5s$. Indeed $b_j\le1/10$, and the old center was at most $b_j$ outside the circle. No remaining disk meets $B(x_j,6b_j)$ by separation. Hence by the radial mean of $G$ at $2b_j$, followed by Harnack for $\widetilde G$,
$$
 \omega_j\log 2\le C\widetilde G(z_j).
$$
The sum of $\widetilde G(z_j)$ over these disks is $O(s^{-1}\widetilde G(0))$: integrate over the disjoint balls of area $\gtrsim s^2$ and use the circular mean property on the strip. Their number is $O(s^{-1})$ by the same area argument, giving
$$
 \sum b_j^t\omega_j^p\lesssim s^t (s^{-1})^{1-p}(s^{-1}\widetilde G(0))^p .
$$

For $b_j<s/100$ the centers are in the band $s/2<1-|x_j|\le s$. Cover the band by $O(s^{-1})$ balls of radius $s/50$, centered there, with bounded overlap even after tenfold enlargement (use a maximal separated net). Assign these centers to the covering balls. For a nonempty group at center $z$, use the exterior Green function $G_z$ of just its disks, with masses $\omega_{z,j}$. On the circle about $z$ of radius $s/8$, $G_z$ is bounded below by a positive constant by comparison with a disk, while $G\le\widetilde G\le C\widetilde G(z)$ there by Harnack. The comparison principle inside this circle off the group's disks gives
$$
 G\le C\widetilde G(z)G_z,\qquad
 \omega_j\le C\widetilde G(z)\omega_{z,j}
$$
for the group, the second inequality by radial means at $2b_j$. Other disks only help the comparison, since $G$ extended by zero is subharmonic. By (3) after rescaling,
$$
 \sum_{\rm group} b_j^t\omega_j^p\lesssim s^t\widetilde G(z)^p .
$$
As before, the sum of $\widetilde G(z)$ over groups is $O(s^{-1}\widetilde G(0))$ by bounded overlap and circular means. Concavity gives the claimed contribution and proves (7).

## 3. Opening apertures at negative Whitney squares

In the annulus write $D=\{u<0\}$. Use Whitney squares $Q$ with disjoint interiors and
$$
 \operatorname{diam}Q\le \operatorname{dist}(Q,D^c)\le4\operatorname{diam}Q .
$$
Write $x_Q$ for the center, $\ell_Q$ for the side, $r_Q=\operatorname{dist}(x_Q,D^c)\asymp\ell_Q$, and
$$
 A_Q=\ell_Q^{-2}\int_Q -u\,dA .
$$
Consider squares meeting the band of radii $I$. We claim
$$
 \sum_{Q\ {\rm small}}\ell_Q^t A_Q^p\le C M^p,
 \tag{8}
$$
where $M$ bounds $1+u^+$ on a fixed compact enlargement of the band. Here and below we omit a fixed finite range of large sizes so that the balls of radii $2r_Q$ at the centers are compactly inside the annulus. Split into a bounded number of patches so that for each patch these balls lie in a common disk whose concentric fourfold enlargement is in the region of the bound $M$.

Fix a small absolute $\chi>0$, say $10^{-4}$. At every considered center $x_Q$ place an obstacle of radius $b_Q=\chi r_Q$ inside $Q$. These disks are separated by at least ten times the larger radius by the Whitney bounds. Take $0<\epsilon<10^{-3}$ to be fixed later, and $\kappa=\epsilon/100$. In each patch color the squares so that within each color,
$$
 \kappa\le r_Q/r_{Q'}\le \kappa^{-1}
 \quad\Longrightarrow\quad
 |x_Q-x_{Q'}|\ge10\max(r_Q,r_{Q'})\quad (Q'\ne Q).
 \tag{9}
$$
Only a bounded number depending on $\epsilon$ is needed: the conflict graph has bounded degree by disjoint interiors and comparability of sizes for each conflict. It suffices to prove (8) uniformly on any finite set of one color.

Start with **all** the obstacles of this finite set. Process the squares in nondecreasing order of $r_Q$. At the step for $Q$, abbreviate $x=x_Q$, $r=r_Q$. Take a nearest point $y$ of $D^c$, so $|x-y|=r$ and $u(y)\ge0$. Delete every remaining obstacle meeting $\overline B(y,\epsilon r)$, then mark $Q$ as processed. By the 1-Lipschitz property of distance to $D^c$, every deleted obstacle satisfies
$$
 (1-\chi)r_{Q'}\le\epsilon r ,
$$
so it is strictly smaller and already processed, with $b_{Q'}<\epsilon r/10$. In particular $Q$ itself is still present and not deleted, and (7) applies.

Here are two estimates for the Green function $\widetilde G$ after the deletion, and the resulting mass $\widetilde\omega_Q$:
$$
 \widetilde G(y)\ \ge\ c\,\epsilon A_Q/M,\qquad
 \widetilde\omega_Q\ \ge\ c\,\epsilon\,\widetilde G(y).
 \tag{10}
$$
**All constants in (10) are independent of the coloring and of $\epsilon$.**

For the first estimate, the disks are contained in $D$, so $u^+\le C M\widetilde G$ on the patch by comparison on the fourfold enlargement with a disk containing the obstacles. On $B(x,r)$ the function $-u$ is positive superharmonic and at least $c A_Q$ on $|z-x|\le r/8$: use the area mean over a disk of radius $3r/4$ containing $Q$ and inside $B(x,r)$. Comparing in the annulus $r/8<|z-x|<r$ with a multiple of $\log(r/|z-x|)$ gives
$$
 -u(z)\ge c A_Q(1-|z-x|/r).
$$
A fixed fraction of the area of $B(y,\epsilon r)$ lies where $|z-x|\le(1-\epsilon/4)r$, so submean of $u$ at $y$ gives an area mean of $u^+$ there at least $c\epsilon A_Q$. The same area mean of $\widetilde G$ is $\widetilde G(y)$, proving the first estimate.

For the second, the only remaining obstacle meeting $B(x,(1-\epsilon/8)r)$ is the one at $x$. Indeed for any such obstacle the distance-to-complement bounds imply
$$
 \frac{\epsilon r}{8(1+\chi)}\le r_{Q'}\le\frac{2r}{1-\chi},
$$
so (9) excludes all others. Put $v=(y-x)/r$. Harnack in the cleared ball gives
$$
 \widetilde G(x+(1-\epsilon/2)rv)\gtrsim \widetilde G(y).
$$
Use the disk centered at $x+3rv/4$ of radius $(1/4-\epsilon/8)r$. It is free of obstacles, and the preceding point is inside it by distance $3\epsilon r/8$ from its boundary. The disk Harnack inequality gives
$$
 \widetilde G(x+3rv/4)\gtrsim \epsilon\,\widetilde G(y).
$$
The values on the whole circle of radius $3r/4$ about $x$ are comparable by Harnack in a fixed scaled annulus; their mean is $\widetilde\omega_Q\log(3/(4\chi))$. This proves (10).

## 4. Accounting and summation

At each stage use the sum of $b_{Q'}^t\omega_{Q'}^p$ over **processed, still present** obstacles, with the current harmonic masses for **all** still present obstacles. Initially this sum is zero. Deletion only increases masses of those that remain. By (7), (10) the increase in the sum at the step for $Q$ is at least
$$
 (\chi r)^t(c\epsilon\widetilde G(y))^p
   - C(\epsilon r)^t\widetilde G(y)^p .
$$
Since $t>p$, we can and do choose $\epsilon$ as a single sufficiently small absolute constant, so this is at least half of the first term. By (10) it is thus at least $c' r^t (A_Q/M)^p$. The final sum is bounded by (3) after fixed rescaling. This proves (8) for the finite color family, hence for all small squares by summing the colors and patches and taking finite suprema.

For (1), integrate the clipped-to-band radial contributions of the squares of each label. More explicitly, the essential infimum of an angular integral raised to $p$ is at most its $p$-power mean in radius, and the $p$-power is subadditive. Each small square contributes at most
$$
 C\ell_Q^{1-p}\left(\int_Q -u\,dA\right)^p=C\ell_Q^t A_Q^p
$$
by Jensen on its radial projection. The boundedly many large squares contribute at most $C\|u\|_{L^1(\text{band})}^p$ after intersection with the band. Hence (1), with bound controlled by $M$ and this last norm.

For (2) repeat the entire-function transfer of [§3 of the spectrum note](SPECTRUM.md), now choosing arbitrarily large $R_j$ with $T(16R_j,f)\le16^{B+1}T(R_j,f)$. Such doubling along a sequence only needs lower order at most $B$, by iteration if it fails. In the limit the subharmonic function $u$ is bounded above on $|z|\le3$ by a constant depending only on $B$, and $u(0)\ge0$ by evaluation at $z_0/R_j$ for fixed $f'(z_0)\ne0$ and Hartogs' lemma. Thus submean gives a uniform $L^1$ bound on the band. Each deficient constant produces a distinct label with essential infimum at least $2\pi\delta(a,f)$, so (1) proves (2).
