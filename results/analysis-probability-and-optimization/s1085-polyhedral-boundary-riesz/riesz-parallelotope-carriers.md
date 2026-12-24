# Riesz bases of exponentials on transverse parallelotope patches, in all dimensions

Let $S$ carry the restriction of $d$-dimensional Hausdorff measure, $d\ge1$. There is an exponential Riesz basis of this measure in each of the following cases.

1. $S$ is a finite union of nondegenerate $d$-parallelotopes in **pairwise nonparallel** affine $d$-flats in $\mathbb R^D$. No alignment of their edges is required.
2. $S$ is the boundary of a $(d+1)$-parallelotope.

The conclusion persists under positive densities bounded above and below by positive constants. These statements have a common generalization, allowing some parallel classes and some arbitrary patches.

**Theorem.** In $\mathbb R^{d+1}$ take at least two distinct hyperplane directions. In each direction $i$ take a positive-measure bounded measurable patch $P_i$ on one hyperplane, admitting an exponential Riesz basis there. All but finitely many directions are absent. Some patches, called **anchors**, must be $d$-parallelotopes. Fix one edge vector $v_a$ on each anchor $P_a$. For every $i$ choose an anchor $a(i)$, possibly used by other directions too, such that $v_{a(i)}$ is transverse to the plane of $P_i$. Take the union of the patches
$$
          P_{i,j}=P_i+b_{i,j}v_{a(i)},\qquad 1\le j\le h_i,
$$
where for each $i$ the $b_{i,j}$ are distinct integers including zero. Then the conclusion holds for that union.

Thus the parallel classes allowed in the theorem are specific translates, not arbitrary independently shaped parallel patches. For case 1 with at least two patches take a generic linear map to $\mathbb R^{d+1}$. On each support direction it has rank $d$, and on each sum of two different support directions rank $d+1$. The finitely many rank conditions each exclude a proper algebraic set. The map is injective almost everywhere on the union, with constant positive measure factor on each patch, since intersections of different projected planes are null. Pull back frequencies by the transpose; positive bounded changes of measure give equivalent norms. Arrange the projected patches in a cycle and let the next be each patch's anchor, choosing an edge of that anchor outside the target direction. Such an edge exists by nonparallelism. Use $h_i=1$ throughout. A single parallelotope itself has its ordinary Fourier basis. For case 2 choose as $P_i$ the facets through one vertex, in a cycle, and on the next facet take the edge omitted by the current one. The two translates have $b=0,1$.

This concerns Riesz bases, not orthogonality or mere existence of Fourier frames. Compare [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25) for polygonal boundaries; [the separate line-segment construction](../s0452-riesz-segments-all/PROOF.md) covers arbitrary fragments there. A [companion](riesz-triangular-prism.md) treats triangular-prism boundaries by using alternating Fourier pairs for the triangular faces. The higher-dimensional statements concern surface measure, not volume measure. Priority remains provisional. The present argument uses reserved coordinates but changes the matching block: oblique normals give rapidly decaying multidimensional sinc coefficients, so one must choose the **reserved dual slots**, not just the columns, to obtain large gain.

## 1. Reference bases and phase channels

Use affine coordinates and the corresponding Lebesgue measure on each patch, ignoring the equivalent constant factors. Intersections between different planes are null. Our target space is the direct sum of patch spaces, organized in classes $i$ of parallel copies. For each nonanchor use any exponential Riesz basis on $P_i$. For each anchor write
$$
 x=x_a+t_1v_a+\sum_{j=2}^d t_j v_{aj},\qquad (t_1,t')\in[0,1]^d.
$$
Write $e(t)=\exp(2\pi i t)$. For class $i$ and $a=a(i)$ define $\nu_i=N_i/(N_i\cdot v_a)$ for any normal $N_i$ to the plane of $P_i$. Choose a prime $p>\max_i h_i$ also larger than the denominators of every rational among the finitely many
$$ \zeta_i=\nu_i\cdot v_{a(a(i))}.$$
Choose $\delta_g=(g-1)\epsilon$, $1\le g\le p$, with $\epsilon>0$ small enough that $\delta_p<1/2$ and all matrices
$$
 V_i=(e(\delta_g b_{i,j}))_{1\le j,g\le h_i}
$$
are invertible. This is the Vandermonde test on the distinct $e(\epsilon b_{i,j})$.

On every anchor $P_a$ use the basis
$$
 e((pk+\delta_g)t_1+(m+\theta_{k,g})\cdot t'),\qquad
 k\in\mathbb Z,\ 1\le g\le p,\ m\in\mathbb Z^{d-1},                    \tag{1}
$$
with adjustable shifts $\theta_{k,g}\in[0,1)^{d-1}$, private to that anchor. This is a Riesz basis with bounds independent of all shifts. Indeed the vertical functions $e((pk+\delta_g)t_1)$ are a Riesz basis of $[0,1]$: split $t_1=(s+j)/p$, $0\le s<1$, $0\le j<p$, invert the constant Vandermonde matrix with columns
$$v(\delta_g)=(e(\delta_g j/p))_{0\le j<p},$$
then remove the phases $e(\delta_g s/p)$ and take ordinary Fourier coefficients in $s$. This calculation applies with values in $L^2([0,1]^{d-1})$. Within each resulting layer $(k,g)$ horizontal expansion is unitary for every shift. Put
$$
 v(\delta_g+1)=\sum_{b=1}^p\beta_{bg}v(\delta_b).
$$
All $\beta_{gg}$ are nonzero: by Vandermonde invertibility one may replace the $g$th column by $v(\delta_g+1)$, since the residues are still distinct modulo $p$.

Given the basis on $P_i$, the reference system for the **whole class** consists of each base function in each of $h_i$ channels. On copy $j$ its channel $\gamma$ is the translated function times $e(\delta_\gamma b_{i,j})$. This is a Riesz basis by the matrix $V_i$. Write $U$ for the direct sum of all the class syntheses. Both norms of this isomorphism are bounded in advance. A slot in a reference basis means its index including its channel; its coefficient functional is a **dual** coefficient. On anchors this depends only on the chosen shift of its own layer. We shall lock each layer permanently when first needed, filling any untouched layer arbitrarily at the end.

## 2. A single block

Fix one target slot in class $i$, with channel $g\le h_i$. On $P_i$ its base function is an exponential. Lock its layer if this is an anchor whose layer is still unassigned. Write $a=a(i)$, $\nu=\nu_i$. Choose the unique vector $\xi_0$ extending its linear phase to the ambient space with $\xi_0\cdot v_a=0$, possible since $v_a$ is transverse. We use columns $e(\xi\cdot(x-x_a))$, an irrelevant constant phase change. Write
$$c=(\xi_0\cdot v_{aj})_{j=2}^d,\qquad \eta=(\nu\cdot v_{aj})_{j=2}^d.$$
Take a large positive integer centre $K$, write $s=pK+\delta_g$, and use
$$
 \xi_n=\xi_0+(s+pn)\nu\quad(n\in F),\qquad
 \xi_*=\xi_0+(s+1)\nu
$$
for a finite nonempty positive integer set $F=F_i$ chosen below. All these columns restrict to **the very same target slot** up to unit scalar multipliers, since on the $j$th translate both $e((s+pn)b_{i,j})$ and $e((s+1)b_{i,j})$ equal $e(\delta_g b_{i,j})$. On the base patch write the common restriction as the target function times $\kappa e(pn b)$ or $\kappa e(b)$, where $b=\nu\cdot(x-x_a)$ on $P_i$ and $|\kappa|=1$.

On the parallel copies of the anchor itself the phase vectors, expressed in anchor channels, are
$$
 D_n=V_a^{-1}(e((\xi_n\cdot v_{a(a)})b_{a,j}))_j,\qquad
 D_*=V_a^{-1}(e((\xi_*\cdot v_{a(a)})b_{a,j}))_j .
$$
Choose one anchor channel $\gamma$ where $|D_{*,\gamma}|$ is maximal; this is bounded below uniformly by a positive constant. Use only large $n$ satisfying
$$ \operatorname{dist}((pn-1)\zeta_i,\mathbb Z)<\rho.                 \tag{2}$$
Choose $\rho>0$ so small that throughout these indices
$$
 |D_{n,\gamma}/D_{*,\gamma}-1|<1/20.
$$
This is uniform in the target slot and $K$: the integer copy shifts are fixed and the two underlying phase arguments differ by $(pn-1)\zeta_i$. The set in (2) has bounded gaps. For rational $\zeta_i$ use the choice of prime and $pn\equiv1$ modulo the denominator. For irrational $\zeta_i$ use an irrational circle rotation and a finite subcover by translates of the open target interval.

For each $n\in F$ reserve **one** slot on class $a$, in channel $\gamma$ at layer $(K+n,g)$, with horizontal frequency
$$c+(s+1)\eta+a_n,\qquad a_n\in[-1/3,1/3]^{d-1}.$$
This is possible by setting the shift of that fresh layer in (1). For $j$ with $\eta_j=0$ use $a_{n,j}=0$; otherwise arrange
$$
\operatorname{dist}((pn-1)\eta_j-a_{n,j},\mathbb Z)\ge1/5,
$$
possible since the available interval has length $2/3$. These choices depend only on $i,n$. Write $J(t)=\int_0^1e(ts)\,ds$. At its own reserved slot the integer column has coefficient $d_nD_{n,\gamma}$ with
$$d_n=\prod_j J((pn-1)\eta_j-a_{n,j});$$
at all other reserved slots in this block it has zero coefficient, by the vertical basis formula. The extra column has coefficient at slot $n$
$$
 b_n=\beta_{gg}D_{*,\gamma}\,J(1/p-n)\prod_j J(-a_{n,j}) .               \tag{3}
$$
These are dual readings from §1, not inner products with the reference synthesis columns. Empty products are 1.


## 3. Large gain and exact square change of coordinates

With $r=\#\{j:\eta_j\ne0\}$, uniformly for large $n$,
$$
 |d_n|\asymp n^{-r},\qquad
 R_n=\frac{J(1/p-n)\prod_j J(-a_{n,j})}{d_n},\qquad
 |R_n|\asymp n^{r-1}.
$$
These follow directly from the sinc formula; in particular all denominators used are nonzero. We can choose $F$ among (2) so that
$$
 \frac{\sum_{n\in F}|R_n|}{1+(\sum_{n\in F}|R_n|^2)^{1/2}}
 \quad\text{is arbitrarily large},                                      \tag{4}
$$
with all $R_n e(pn b)$ in a sector of angular width $\pi/3$. For $r\ge1$ partition the arguments into six sectors on $N\le n\le2N$ and take the most numerous sector. By bounded gaps it contains at least a constant times $N$ indices. The numerator is at least a constant times $N^r$, the denominator at most a constant times $N^{r-1/2}$. For $r=0$ take the sector of greatest sum of moduli from a sufficiently late fixed index through $N$: the numerator grows at least as a constant times $\log N$ compared with a bounded denominator.

Set
$$
 t_n=\frac{b_n}{d_nD_{n,\gamma}}
    =\beta_{gg}\frac{D_{*,\gamma}}{D_{n,\gamma}}R_n,
 \qquad G=e(b)-\sum_{n\in F}t_n e(pn b).
$$
By the narrow sector and the uniform $1/20$ test, the modulus of the sum is bounded below by a fixed positive multiple of $\sum|R_n|$. Thus
$$
 \frac{|G|}{1+\|(t_n)_{n\in F}\|_2}\ \ge L                              \tag{5}
$$
for any fixed prescribed $L$, choosing $F_i$ once per class sufficiently large. Constants can depend on the fixed geometry and reference bounds but are uniform in the target slot and the centre.

Take one scalar datum $u$ for the target slot and one datum $w_n$ per reserved slot. Solve for raw coefficients
$$
 z_*=\frac{u/\kappa-\sum_{n\in F}e(pn b)\, w_n/(d_nD_{n,\gamma})}{G},
 \qquad
 z_n=\frac{w_n}{d_nD_{n,\gamma}}-t_n z_* .                              \tag{6}
$$
This gives exactly $u$ on the target slot, zero on every other slot of its entire parallel class, and exactly $w_n$ at the designated reserved slots of the anchor. There are $|F|+1$ scalar inputs and exactly $|F|+1$ raw columns. This change and its inverse are uniformly bounded **after** $F_i$ are fixed: use the displayed formulas and conversely read the indicated target and reserved coordinates. For $w=0$ the raw norm is at most $|u|/L$ by (5).

## 4. Infinite assembly

Enumerate the countable reference indices, before specifying the adjustable shifts. At step $k$ use as target the first index neither reserved nor targeted earlier, locking its layer with any shift if not already locked. Choose $K$ so large that all newly requested anchor layers are untouched. Only finitely many layers have been locked in any finite number of steps. Lock the new ones as in §2. Every reference slot is eventually used exactly once, either as a target or as a reserved slot. There are two further requirements on the late centres.

* For each class $j$, the restrictions of columns whose target class is not $j$ have uniformly separated frequencies in its plane coordinates. Indeed within each block the projection of $\nu_i$ to this plane is nonzero and the distinct scalar offsets differ by at least 1. Between blocks require distance at least one from the finitely many earlier such projected frequencies. This is possible as the new centre goes to infinity. Avoid also the finitely many actual previous ambient frequencies. Consequently the off-target synthesis into reference coordinates has norm bounded by $C_0$ **independent of $L$ and the sizes of $F_i$**. On a bounded patch use a smooth compactly supported majorant of its indicator and apply the Schur test to the rapidly decaying Fourier kernel on a separated set. Sum over the finitely many patches and use the uniform inverse reference bound.
* Require that off-target interactions with reserved slots of other blocks, in raw coordinates, have total Hilbert–Schmidt norm at most a prescribed $\tau>0$. At stage $k$ require the newly introduced entries in both directions to have total squared modulus at most $\tau^2 2^{-k}$. New off-target columns tested on old reserved slots tend to zero by the Riemann–Lebesgue lemma on each of finitely many patches: the old dual rows are already fixed. Conversely old off-target columns have coefficients at the new reserved slots tending uniformly to zero. On the anchor their vertical frequencies are fixed and (1) gives vertical factors bounded by $O(1/K)$ at those layers, with horizontal factors of modulus at most one, uniformly in the new shifts. The finite phase matrices cannot affect this limit. No old reservation is altered by later choices. Hence this additional requirement is compatible with every preceding one.

Let $T$ denote the direct sum of the changes (6), of norm at most $C_1$ after all finite $F_i$ have been fixed. Order the reference coordinates as reserved slots followed by targets, with inputs $(w,u)$ ordered accordingly. The actual synthesis in reference coordinates after $T$ has the form
$$
        (w,u)\longmapsto (w+R(w,u),\ u+B w+A u),
$$
with $\|R\|\le\tau C_1$, $\|B\|\le C_0 C_1$ and $\|A\|\le C_0/L$. Indeed the entire target class is exact for each block, its own reserved slots are exact, and all other contributions are the off-target terms just estimated. First choose $L$ so $\|A\|\le1/2$, then fix $F_i$ and their uniform constants, then choose $\tau$ small enough for invertibility by perturbation of the lower triangular map with $R=0$. Its inverse norm is bounded in terms of $1+C_0 C_1$. All identities first hold on finite data and extend by boundedness. Composing with $U$ and undoing the isomorphism $T$ proves the theorem.
