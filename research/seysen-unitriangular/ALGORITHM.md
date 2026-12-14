# Finding polynomially conditioned bases in singly exponential expected time

*Research draft, 14 December 2026. Separate algorithmic addendum for independent review.*

This note uses the notation and proof of [Polynomial simultaneous reduction of a lattice and its dual](FULL-REDUCTION.md), called the **mass argument** below, and the construction in [Polynomial conditioning for upper unitriangular matrices modulo integer shears](PROOF.md). The two existence results there do not depend on this addendum.

**Theorem.** For a rank-$n$ Euclidean lattice given by a rational basis with input bit length $b$, there is a Las Vegas algorithm with expected bit complexity $2^{O(n)}\operatorname{poly}(b)$ which outputs a basis of Seysen condition number $O(n^{1441})$. The same expected complexity suffices to find a lattice isomorphism whose Euclidean distortion is within a factor $O(n^{5766})$ of the minimum possible between two input lattices of equal rank. The isomorphism here is an invertible linear map of the spans carrying one lattice onto the other, not necessarily an isometry.

For comparison [Bennett, Dadush and Stephens-Davidowitz][BDS], Theorems 1.2–1.4, give a quasipolynomial approximation factor in singly exponential time. We use as algorithmic primitives the deterministic $2^{O(h)}\operatorname{poly}(\text{input bits})$ algorithms of [Micciancio and Voulgaris][MV] for Euclidean shortest vectors and computing the Voronoi relevant vectors of a rank-$h$ lattice, and polynomial-time integer linear algebra, e.g. [Kannan and Bachem][KB]. All other details are given below. One may always clear denominators on rational input and undo the scaling at the end.

## 1. Finding a coarse filtration

Exact minimum-covolume sublattices are unnecessary. Give the lattice $\Lambda$ an initially trivial flag, consisting of just zero and its entire span. For consecutive subspaces $E\subset F$ of the flag, the block is
$$
 Q=\pi_{E^\perp}(\Lambda\cap F)
$$
where the projection is onto $E^\perp$. Its rank is $h=\dim F-\dim E$ and its scale is $\alpha=(\det Q)^{1/h}$. Take these operations until neither applies:

- If two consecutive scales decrease strictly, merge their blocks by erasing the intermediate subspace.
- If a block has shortest nonzero length $<\alpha/2$, split off its shortest vector at the front. If its dual has shortest nonzero length $<1/(2\alpha)$, one can instead split off a shortest dual vector at the back, inserting the kernel in the block. Use either available split. In rank one neither test succeeds.

All tests use rational comparisons after squaring and raising to the required integer powers. A shortest vector is primitive; the split in the dual uses the fact that a primitive dual vector $w$ cuts out a lattice of covolume $(\det Q)\|w\|$. Inserted subspaces are rational, lifted over $E$.

Consider the piecewise linear function interpolating the points
$$
 (\dim E,\ \log\det(\Lambda\cap E))
$$
of the flag, using determinant one at zero. Slopes are $\log\alpha$. A merge lowers the interpolant. Either split inserts a point at least $\log2$ below the old chord, lowering its integral by at least $\log2$. Indeed the area decrease is at least $h(\log2)/2$ with $h\ge2$. After initially making $\Lambda$ integral the interpolant is nonnegative, and its initial integral is $O(n\log\det\Lambda)$, polynomially bounded by the input size. Hence the total number of splits is polynomial, as is the total number of merges since each undoes one cut. The final scales are nondecreasing.

Normalize each final block by a rational multiple $r$ satisfying $|\log(r\alpha)|\le1/(10h)$, obtainable by bisection with polynomially many bits using rational power comparisons (for example impose $1\le r^{2h}(\det Q)^2\le 11/10$). The scaled determinant is in $[1/2,2]$ and both first minima are at least $1/3$. At $\sigma_0=1/(4(n+1)^2)$ both masses are at most two by packing, as in §4 of the mass argument. Upon restoring scales the factors $1/r$ are within constant factors of the nondecreasing $\alpha$'s, so there is only one absolute factor in the final decay bound, not one per block.

## 2. Rational parameters and probability of success

For a peeling step in rank $h$ replace the new radius by
$$
 s=\frac{\sigma}{1+100/h}.
$$
All bounds in §2 of the mass argument still hold: $s\ge\sigma e^{-100/h}$, $s\le\sigma$, and the central exponent $(\sigma/s)^2$ is between $1+200/h$ and $1.05$ for sufficiently large $h$. The accumulated radius lower bound (13) is changed by at most an absolute constant from the smaller starting radius. All radii are rational of polynomial bit length. Take the same first scale $B=\sigma^{-7}$. At the paired dual step with preceding length $a_v$ and preceding determinant $D$, take a positive rational $B'$ with
$$
 2.49\le \frac{B'D\sqrt{h-1}}{a_v}\le2.51 ,
$$
where $h$ is the preceding primal rank. This is possible by rational comparisons of squares, and still gives $(\sigma')^{-5}\le B'\le(\sigma')^{-9}$, with $\sigma'$ the updated radius, for large ranks.

At every step, using $B$ for that step's scale and $h$ for the current rank, require the rational shell
$$
 B^2 h/20\ \le\ \|v\|^2\ \le\ B^2 h/2 .
 \tag{1}
$$
The paired second length is between $(2.49/\sqrt{20})a_v/D$ and $(2.51/\sqrt2)a_v/D$, so the restored determinant remains in $[1/2,2]$. As before, during the intermediate dual step the determinant may be large; it is still $\ge1/10$ and no stronger hypothesis is used.

The shell (1) misses only exponentially small mass under the reciprocal-length Gaussian law of the mass argument. For the upper tail the same calculation now gives $2^{h/2}e^{-\pi h/4}$. For the lower tail, in the notation $g=B\sqrt{h/(2\pi)}$ of that argument, the range below $g/2$ is already handled there. Between $g/2$ and $\gamma g$, $\gamma=\sqrt{\pi/10}$, the number of vectors is at most $e^{h/2}\theta_{\gamma B}(L)\le 2e^{h/2}\gamma^h Z$ by Poisson summation and the dual mass bound. The weight per vector is at most $2/g$, and $\sqrt e\,\gamma<1$.

The expectation bound in §2.4 of the mass argument is at most $2-10/h$ for all sufficiently large $h$. Since the quantity averaged is at least one, with probability $\Omega(1/h)$ we therefore have a vector in (1) that is primitive and satisfies
$$
 \theta_s(\pi_v L)\le 2-\frac1{2h}.
 \tag{2}
$$
Indeed being below this threshold for $k(v)\theta_s$ forces primitivity. The same success lower bound holds for the **ordinary** discrete Gaussian of width $B$, including zero. On the shell the ratio of its probabilities to those of the reciprocal-length law is $W\|v\|/Z$, bounded below by an absolute constant by (8) of the mass argument. Use a fixed sufficiently large absolute rank threshold for the bounded-rank stops, as in that argument. All estimates are uniform in input bit size and radii.

## 3. Testing sampled candidates without a Gaussian oracle

Reject zero, vectors outside (1), or nonprimitive vectors, the last test by a gcd in lattice coordinates. For the others use the following deterministic test of the mass at $s$ on $P=\pi_v L$. Its dimension is $h-1$. Enumerate the points with $\|x\|^2\le h s^2$, rejecting if more than $2^{6h}$ occur. A vector satisfying (2) never fails this cap, since every such point has weight at least $e^{-\pi h}$.

This capped enumeration takes $2^{O(h)}\operatorname{poly}(\text{input bits})$ time. Compute Voronoi relevant vectors by [MV]. Start at zero and traverse the graph generated by adding or subtracting these vectors, retaining only points of the indicated ball and suppressing duplicates. Every nonzero lattice point $x$ is outside the Voronoi cell of zero, hence violates some relevant inequality $\|x\|\le\|x-u\|$; iterating gives a strictly decreasing path to zero inside the ball. Thus the traversal is complete unless capped. The number of relevant vectors is $2^{O(h)}$.

Approximate the partial mass on the ball with certified absolute error at most $1/(64h)$ in the total, and accept if the approximation is at most $2-1/(4h)$. Gaussian exponents here have magnitude at most $\pi h$ and the required precision per term is $O(h+\log h)$ bits, obtainable in polynomial time, for instance by rational interval Taylor approximation with a polynomial number of terms. The tail is at most
$$
 e^{-\pi h/2}\theta_{\sqrt2 s}(P)
 \le e^{-\pi h/2}2^{(h-1)/2}\theta_s(P)
$$
by (1) of the mass argument. Thus for all sufficiently large ranks the test accepts every candidate satisfying (2) and every accepted candidate has full mass $<2$. The latter is precisely what is needed for the next step.

## 4. Sampling

One can sample to the necessary precision by the usual nearest-plane Gaussian procedure (compare [Klein][Klein]). We include details to avoid a sampling oracle. Find a basis with Gram–Schmidt lengths $g_i\le h/(\sigma\sqrt{\log2/\pi})$ by successively computing projected shortest vectors with [MV]. This bound follows as at the bounded-rank stop of the mass argument: the dual minimum of each projected suffix is at least $\sigma\sqrt{\log2/\pi}$. For the unnormalized orthogonal Gram–Schmidt vectors $\tilde b_i$, write $b_j=\sum_{i\le j}\mu_{ji}\tilde b_i$, with $\mu_{ii}=1$.

Choose integer coefficients in reverse order. Conditional on the later ones draw $z_i$ on $\mathbb Z$ with mass proportional to
$$
 \exp\left[-\pi(z_i-t_i)^2/\beta_i^2\right],\qquad
 t_i=-\sum_{j>i}\mu_{ji}z_j,\qquad \beta_i=B/g_i .
$$
The product of the **unnormalized** terms is exactly the weight of $\sum_i z_i b_i$. The individual normalizing sums are
$\beta_i(1+O(e^{-\pi\beta_i^2}))$ uniformly in the shifts by one-dimensional Poisson summation. Here $\beta_i\ge c\,\sigma^{-4}/h\ge c' n^7$ since $\sigma\le1/(4(n+1)^2)$. Hence the product law differs in total variation from the ordinary lattice Gaussian by an exponentially small amount: the ratio of the normalizing products at any two outputs is $1+O(h e^{-c'' n^{14}})$, and normalization gives the assertion.

For a finite-bit implementation truncate each scalar law at $|z_i-t_i|\le n\beta_i$. The tail is $e^{-\Omega(n^2)}$ uniformly by comparison with a Gaussian integral. The integer interval can be computed with rational $t_i,\beta_i^2$ by squared comparisons. Draw uniformly in that interval and accept with the indicated weight rounded to a dyadic in $[0,1]$ to absolute error at most $2^{-n}$. The unrounded average acceptance probability is $\Omega(1/n)$ because a constant times $\beta_i$ integers have $|z_i-t_i|\le\beta_i$, and the interval has $O(n\beta_i)$ integers. Thus the rejection sampler has polynomial expected cost, and rounding changes the conditional law by $O(n2^{-n})$ in total variation. The exponent magnitude is $O(n^2)$, so standard rational interval evaluation again suffices. Summing the conditional errors leaves an exponentially small total error and hence success probability still $\Omega(1/h)$. The sample is always tested deterministically, so inaccuracy in the sampling probabilities cannot produce an incorrect basis.

## 5. Bit sizes

We give further bookkeeping because there are a growing number of rational projections.

**Flags.** Work in ambient rational coordinates, not repeatedly rounded orthonormal ones. The orthogonal projector onto a rational column basis $C$ is $C(C^\top C)^{-1}C^\top$. A primitive subspace of an integral input lattice of covolume at most $P$ (meaning that the lattice intersected with that subspace has this covolume bound) has a canonical rational echelon representation of bit length polynomial in $b,n,\log(2+P)$. Indeed the integral maximal minors of a basis of the intersection have absolute value at most $P$ by Cauchy–Binet, and echelon entries are ratios of such minors. Recompute this form after each insertion.

Given consecutive spaces $E,F$ in this representation, recover their lattice intersections by integer linear algebra in the original basis, then project the latter intersection orthogonally beyond $E$. Hermite normal form after clearing denominators gives a basis of the projected lattice and lifts, with polynomial bit sizes. The dual basis in its span is $C(C^\top C)^{-1}$. Thus these operations cost polynomial time in the current representation. At the end a complete flag gives an adapted basis by lifting a generator in each rank-one quotient.

The coarse filtration in §1 has all prefix volumes at most $\det\Lambda$ by monotonicity of the interpolant. During refinement in a normalized block each inserted front length and reciprocal rear length is between constant multiples of $n^{-715}$ and $n^{715}$ in the sense of the two-sided bound (14) of the mass argument. On restoring block scales, each successive logarithmic volume increment is therefore the old log scale plus $O(\log n)$. For rear insertions use the coefficient $1/\|w\|$ as the last length. Consequently prefix log volumes at all stages are polynomially bounded in $n,b$. Within a paired step, one may represent the current residual as the scaled projected block between two such flag spaces, or its dual. The rational scaling factor originally chosen in §1 is kept for the entire block. Its bit length is polynomial. Inserting a dual kernel in a projected block simply inserts the preimage of the kernel; complement and projection are computed in the ambient rational span.

**Inner shortest-vector computations.** The same flag representation applies within a single rational lattice after clearing its denominators once. For a sequence of projected shortest-vector steps every successive length is at most the maximum length of the initial basis vectors, since some initial vector has nonzero projection. Hence all prefix log volumes are polynomial in this single call's input size, and recanonicalization prevents iterated bit growth. Shortest vectors may be returned in polynomially many bits, since their length is at most this same maximum and basis coordinates are controlled by the rational inverse on the span. The ball traversal of §3 likewise uses only points of bounded rational length and fixed denominators from its lattice. A Voronoi relevant vector is at most twice the covering radius in norm, which is at most the sum of the input basis lengths by rounding coefficients. Its coordinates therefore obey polynomial bit bounds as well.

The Gram–Schmidt coefficients and squared lengths of a rational basis are rational of polynomial bit size by the projection formula. In §4 the integer sample sizes satisfy $|z_i|\le\sum_{j>i}|\mu_{ji}||z_j|+n\beta_i$; taking logarithms of the size bound accumulated over at most $n$ steps shows polynomial bit lengths. All $B^2$ and $s$ have polynomial bit lengths: the radii use products of at most $n$ simple rational factors, and the matched scale is obtained by a rational approximation using current squared lengths and determinants. Rejected candidates are discarded, never used to define the next lattice.

**Unitriangular step.** For completeness the companion construction is polynomial in rational bit operations as well. Its input $U$ consists of rational Gram–Schmidt coefficients of polynomial bit size. Let $P\ge2$ be an integer multiple of the denominators of $U^{-1}$ and of all nonzero numerators and denominators of the first-superdiagonal parameters $p_i$ of the companion; the product suffices and has polynomial bit length. Entries on odd offset $a$ of $M,N$ have denominators dividing $P^{10n(a-1)^2}$ for $a\ge3$, or $P$ for $a=1$. Entries of $L,R$ on odd offset $a$ have denominators dividing $P^{10n a^2}$. To see these assertions inductively, a product term at offset $h$ has positive parameter offsets with sum at most $h$, and any $U^{-1}$ factor costs just one additional denominator power. For odd $h\ge3$ the known terms use offsets at most $h-2$, so the sum of squared offsets is at most $(h-2)^2+2$ for $h\ge3$ (at $h=3$ use $3$). This is strictly below $(h-1)^2$, leaving room for the extra power. For even $h\ge4$ the known terms either involve one $M,N$ parameter of offset $h-1$ and possibly one offset-one parameter, or have all offsets at most $h-3$. In the former case the total power is at most $10n((h-2)^2+1)+1$; in the latter it is at most $10n((h-3)^2+9)+1$ for $h\ge6$, or $40n+1$ at $h=4$. These bounds leave at least $2n$ powers before $10n(h-1)^2$. The path (3) in the companion increases the maximum exponent by at most two per step, from multiplication and division by the pivots, and taking fractional parts does not increase denominators. At $h=2$ the known terms cost at most three powers before the path, also sufficient. This proves the denominator bounds. All parameters have magnitude at most two, so the fixed-length matrix products, including multiplication by $U^{-1}$, have polynomial bit lengths in both numerator and denominator. Recomputing the products per offset is enough.

Combining these bounds, the expected number of peeling trials is polynomial, each costing $2^{O(n)}\operatorname{poly}(b)$ bit operations in expectation. The fixed-dimensional stops use the same projected shortest-vector procedure. Every accepted step meets the deterministic mass and shell requirements, so the proof of the mass argument, with the absolute changes in §1, gives the stated basis guarantee.

## 6. Distortion

For lattices $L_1,L_2$ of equal rank write $M_{12}=\max_i\lambda_i(L_2)/\lambda_i(L_1)$ for the maximum successive-minimum ratio. Every lattice isomorphism $T$ has $\|T\|\ge M_{12}$, so its distortion $\|T\|\|T^{-1}\|$ is at least $M_{12}M_{21}$. Sort each output basis by increasing norm. For a sorted basis $B$ of $L$, the $i$-th length satisfies
$$
 \lambda_i(L)\le\|b_i\|\le S(B)\lambda_i(L).
$$
For the upper bound, among $i$ independent lattice vectors of length at most $\lambda_i$ some vector has a nonzero integral coefficient at a position $j\ge i$; pairing with $b_j^*$ proves $\|b_i\|\le\|b_j\|\le S(B)\lambda_i$.

Therefore the map sending the first sorted basis to the second has operator norm at most $n S(B_1)S(B_2) M_{12}$ by the triangle inequality for its rank-one expansion. The same estimate for the inverse bounds its distortion by
$$
 n^2 S(B_1)^2 S(B_2)^2 M_{12}M_{21}
 \le O(n^{5766}) M_{12}M_{21}.
$$
This is the standard reduction of [Bennett, Dadush and Stephens-Davidowitz, Lemma 3.2][BDS], now with polynomial factor. $\square$

## References

[BDS]: https://arxiv.org/abs/1605.03613
[MV]: https://doi.org/10.1137/100811970
[KB]: https://doi.org/10.1137/0208040
[Klein]: https://cs.brown.edu/research/pubs/pdfs/2000/Klein-2000-FCL.pdf

- H. Bennett, D. Dadush and N. Stephens-Davidowitz, [*On the Lattice Distortion Problem*][BDS], 2016.
- D. Micciancio and P. Voulgaris, [*A Deterministic Single Exponential Time Algorithm for Most Lattice Problems Based on Voronoi Cell Computations*][MV], SIAM Journal on Computing 42 (2013).
- R. Kannan and A. Bachem, [*Polynomial Algorithms for Computing the Smith and Hermite Normal Forms of an Integer Matrix*][KB], SIAM Journal on Computing 8 (1979).
- P. Klein, [*Finding the closest lattice vector when it's unusually close*][Klein], SODA 2000.

