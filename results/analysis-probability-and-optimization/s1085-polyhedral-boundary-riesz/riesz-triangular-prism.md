# Riesz bases on the boundaries of triangular prisms and their products with boxes

Let $r\ge1$ and let $P$ be any invertible affine image of a product of a triangle and $[0,1]^r$. Then $L^2(\mathcal H^{r+1}|_{\partial P})$ admits an exponential Riesz basis. This is a surface-measure statement. The construction below makes no assumption or claim about the existence of exponential Riesz bases for area measure on the individual triangular caps.

The proof uses the reserved-coordinate assembly of [the parallelotope-carrier theorem](riesz-parallelotope-carriers.md), §4, but replaces a single-exponential slot by an alternating pair at each triangular cap. We give all formulas. An affine change of coordinates only requires the transpose change of frequencies and equivalent positive constant measure factors on the finitely many facets. Take
$$
       P=\{0\le x\le y\le1,\quad z\in[0,1]^r\}.
$$
Write $A$ for the side $x=y=t$, $B$ for $x=0$, $C$ for $y=1$, and $D_i$ for the two faces $z_i=0,1$ together. Intersections are null. Use ordinary parameter measures on every face.

## 1. Reference coordinates

Write $e(t)=\exp(2\pi\mathrm i t)$, $J(t)=\int_0^1e(tx)\,dx$, $\delta_1=0,\delta_2=1/3$, and $\Lambda=(2\mathbb Z+\delta_1)\cup(2\mathbb Z+\delta_2)$. The exponentials of $\Lambda$ are a Riesz basis of the unit interval: split $z=(s+j)/2$, $j=0,1$, invert the two-column Vandermonde matrix with columns $v(\delta_g)=(1,e(\delta_g/2))^t$, remove $e(\delta_g s/2)$ and take ordinary Fourier coefficients. Writing $v(\delta_g+1)=\sum_h\beta_{hg}v(\delta_h)$, both $\beta_{gg}$ are nonzero since the shifted residue does not equal the other residue modulo 2. In particular at the slots $2(K+n)+\delta_g$ the dual coefficients of $e((2K+\delta_g+1)z)$ are $\beta_{gg}J(1/2-n)$.

Use on each of $A,B,C$ the tensor reference basis
$$
 e(mw+\omega\cdot z),\qquad m\in\mathbb Z,\quad\omega\in\Lambda^r,
$$
where $w=t,y,x$ respectively. On $D_i$ take
$$
 e(\delta_g z_i)\,e(\omega\cdot z_{\hat i})\,
       \big(e(jx+ky)-e(kx+jy)\big),
 \qquad j<k\text{ integers},\quad\omega\in\Lambda^{r-1},\quad g=1,2.
 \tag{1}
$$
This is a Riesz basis. On the triangle the parentheses are orthonormal and complete by antisymmetric extension across the diagonal to the square, and on the two copies the constant phase matrix is invertible. Let $U$ be the direct sum of these reference syntheses. Slots are the coefficient indices for $U$; a reading at one slot means a dual coefficient.

Only the side slots on $A,B,C$ will be reserved. A block will account for one target slot $u$ and one reserved slot $w_n$ per listed integer $n$. In each block $K$ is a sufficiently late positive integer. The integer $N$, large but finite, will be the same throughout. Frequencies are written as linear phases; the raw columns are their exponentials.

## 2. Side targets

Take $q=1/2$. For a target $(m,\omega)$ on a side, use the following phases with $s=K+n$, $1\le n\le N$, and one extra phase at $s=K+q$:
$$
\begin{array}{c|c|c}
\text{target}&\text{phase}&\text{reserve slots }(K+n,\omega)\text{ on}\\\hline
 B & sx+my+\omega\cdot z & C\\
 C & mx+sy+\omega\cdot z & B\\
 A & (m-s)x+sy+\omega\cdot z & B
\end{array}
$$
The integer columns give the individual reserved reference vectors on that anchor side; the extra column gives coefficients $R_n=J(q-n)$ there at the reserved indices. On the target side the integer columns give exactly its desired vector, while the extra gives that vector times $\gamma=1,e(q),1$ respectively. Set
$$
 G=\gamma-\sum_{n=1}^N R_n,\qquad
 z_*=\frac{u-\sum_n w_n}{G},\qquad z_n=w_n-R_n z_*.
$$
Here $z_*,z_n$ denote raw coefficients, not ambient coordinates. The target output is exactly its slot $u$, the reserved readings exactly $w_n$. We have $|G|\gtrsim\log N$ since $R_n$ is a fixed nonzero constant times $(1/2-n)^{-1}$. These square maps and their inverses are uniformly bounded once $N$ is fixed, and on $w=0$ the raw norm is $O(|u|/\log N)$.

## 3. Cap targets

For a target (1) use the ordinary phases
$$
 \begin{cases}
 jx+ky+\omega\cdot z_{\hat i}+(2(K+n)+\delta_g)z_i,&1\le n\le N,\\
 kx+jy+\omega\cdot z_{\hat i}+(2(K+n)+\delta_g)z_i,&-N\le n\le-1,
 \end{cases}
$$
and one extra with $jx+ky+\omega\cdot z_{\hat i}+(2K+\delta_g+1)z_i$. On $A$ the two planar phases coincide at $(j+k)t$. Reserve the side slots there with this integer horizontal frequency and the indicated integer-column $z$ frequencies. Thus the integer columns have identity readings, and the extra has readings
$$ R_n=\beta_{gg}J(1/2-n),\qquad 1\le |n|\le N.$$
Set
$$
 G=1-\sum_{n=1}^N R_n,\qquad z_*=\frac uG,\qquad
 z_n=w_n-R_n z_* \quad (1\le|n|\le N).
$$
This is again square and uniformly invertible for fixed sufficiently large $N$. It gives the reserved readings exactly, and on $w=0$ again has raw norm $O(|u|/\log N)$.

On **both** target caps the phases in the coordinate $z_i$ all have the prescribed channel $e(\delta_g z_i)$. Ignoring this common factor and $e(\omega\cdot z_{\hat i})$, their sum at $w=0$ is
$$
 u\big(e(jx+ky)-e(kx+jy)\big)
 +u\,e(kx+jy)\,\frac{1-\sum_{1\le |n|\le N}R_n}{G}.
$$
The numerator in the error is bounded uniformly in $N$ by pairing positive and negative $n$. The synthesis of this error over *all* cap targets is $O(1/\log N)$ in operator norm: the swapped planar exponentials have distinct integer frequencies and are Bessel by restriction from the full square; use also the fixed tensor basis in the other $z$ coordinates and the two bounded phase columns. The $w$ part on the target caps has norm $O(\sqrt N)$ globally by the same argument applied to the two sums of $w_n$ of each sign. Neither of these contributions goes to any reserved coordinate, since caps never serve as anchors.

## 4. Assembly

Enumerate all reference indices. At each step take the first index not already targeted or reserved and choose $K$ so late that every newly reserved index is fresh. Each index is eventually used exactly once. Within any block, the projections of the frequencies onto every nontarget plane have uniform positive separation: for the side blocks the varying coordinate is normal to the target, and for a cap block all other planes have $z_i$ as a free coordinate. Between blocks require, on each plane for which both blocks are nontarget, distance at least one from the finitely many earlier projected frequencies. This is possible by increasing $K$, since each new nontarget projection goes to infinity. Avoid also the finitely many previous full frequencies. Thus the raw nontarget synthesis in reference coordinates has norm bounded independently of $N$, by the separated-frequency Bessel estimate on bounded patches (majorize by a smooth cutoff, apply Schur to the rapidly decaying Fourier kernel), followed by $U^{-1}$.

Require also that the nontarget interactions with reserved indices of **other blocks** have Hilbert–Schmidt norm $\le\tau$ before coefficient changes. At step $l$ require the newly introduced entries in both directions to have total squared modulus $\le\tau^2 2^{-l}$. New columns against fixed old reserved readings tend to zero by Riemann–Lebesgue on the nontarget planes. Old columns have square-summable reference coefficients, so their readings at the escaping new reserved indices tend to zero. This condition is therefore compatible with taking $K$ late.

The block changes above form a direct-sum isomorphism of norm at most $C_N$ with bounded inverse. In reference coordinates the resulting synthesis has the form
$$
 (w,u)\longmapsto(w+R(w,u),\ u+B w+E u).
$$
Indeed target-side outputs are exact in §2, the target-cap errors in §3 never hit any reserved indices, and all own reserved readings are exact. Thus $\|R\|\le\tau C_N$, $\|B\|$ is bounded in terms of $N$, and $\|E\|=O(1/\log N)$. Choose $N$ first so $\|E\|\le1/2$, then $\tau$ small enough for invertibility by perturbation of the lower triangular map omitting $R$. Composing with $U$ and undoing the isomorphism of inputs proves the assertion. This argument uses neither individual bases of the caps nor an assumption that union of bases preserves the Riesz property.
