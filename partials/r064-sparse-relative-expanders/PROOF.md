# Sparse relative expanders on a prime field

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r064.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Let $p$ be prime and $L=\log p$. For affine maps $x\mapsto ax+b$ of $\mathbb F_p$ with $1\le |a|\le K,\ |b|\le K$, call a nonempty family $\mathcal S$ expanding with gap $c$ if
$$
 \frac1{|\mathcal S|}\sum_{g\in\mathcal S}\|f\circ g-f\|_2^2\ge c\|f\|_2^2
 \qquad(f\perp1).
$$
This is also relative expansion of the affine group with respect to the translations, as explained below.

**Theorem.** There are absolute constants $c,C>0$ such that, for all large $p$ and
$$
 L\le K\le \exp\big(L/\exp(C(\log L)^{2/3}(\log\log L)^{1/3})\big),
$$
the smallest size of a family expanding with gap $c$ is
$$
 \asymp L/\log K .
$$
In particular a family of size
$\exp(O((\log\log p)^{2/3}(\log\log\log p)^{1/3}))=(\log p)^{o(1)}$
suffices with all coefficients $p^{o(1)}$. The theorem leaves open the optimal order for unrestricted coefficients.

## Prior work and scope

[Manners (2012)](https://mathoverflow.net/questions/91657/is-it-known-that-f-p-times-ltimes-f-p-f-p-is-not-a-relative-expander-fa) asked about bounded-size sets and a positive relative Kazhdan constant. [Tao's answer](https://mathoverflow.net/questions/91657/is-it-known-that-f-p-times-ltimes-f-p-f-p-is-not-a-relative-expander-fa/91675) gives the negative answer by amenability. The qualitative bounded-size question is not new. Here we optimize the number of distinct maps under a coefficient restriction, using an average of squared displacements. A positive average gap implies a positive maximum-displacement bound, while the obstruction below actually controls every map. No expansion claim is made for the full Cayley graph of the affine group: its multiplicative quotient is not being tested.

[Ma, Tang and Xu, Theorem 1.2](https://arxiv.org/pdf/2605.13454#page=1) give the threshold for simultaneous almost invariance under **all** short maps. This rules out a constant gap even for a subfamily when $K=o(\log p)$, but does not optimize subfamily size. Their Fourier and valuation estimates provide the background. The [full-family estimates](../../results/algebra-and-coding/r087-affine-expansion-on-a-prime-field/PROOF.md) study uniform sampling over all short maps and the maximum over them. Here the principal step is a forest of prime products in which a single dilation can test divisibility at many scales.

## The size obstruction

Let $d=|\mathcal S|$ and write $Z=\log K$. Suppose $d\le L/(8Z)$. Give the $d$ absolute slopes independent exponents uniform on $\{0,\ldots,n-1\}$ for $n=\lfloor L/(4dZ)\rfloor$, multiply the resulting powers and choose an independent uniform sign. The law $\mu$ of this signed product is supported on nonzero frequencies of magnitude at most $p^{1/4}$. It changes by at most $2/n$ in $\ell^1$ under multiplication by any of the slopes, by shifting one exponent and pushing forward the law. Take the unit vector with unitary Fourier coefficients $\sqrt\mu$. Its squared displacement under any of the dilations is at most $2/n$, since $(\sqrt u-\sqrt v)^2\le |u-v|$. A translation by $|b|\le K$ has displacement at most $2\pi Kp^{-3/4}$. The triangle inequality now implies $d\gg_c L/Z$ for gap $c$.

For comparison, even without coefficient bounds, quantifying the same amenability argument gives $d\gg_c\log\log p$. Fix $n$ and an integer $J$ large in terms of $c$, and form the same product law, now on residues modulo $p$. List all products $vb\bmod p$ with $v$ in its support and $b$ one of the $d$ offsets. If $J^{2dn^d}<p$, by pigeonholing the $p$ multiples of this list according to which of $J$ equal intervals in the circle each normalized coordinate occupies, some nonzero multiplier $z\bmod p$ has $\|zvb/p\|_{\mathbb R/\mathbb Z}\le1/J$ simultaneously. Multiply the frequency law by $z$. The dilation estimate persists and every listed translation displacement is at most $2\pi/J$, contradicting the gap. This proves the claimed logarithmic lower bound in $L$.

## Framework for the construction

Use centered integer representatives of frequencies. For a mean-zero unit vector $f$, write $u(r)=|\widehat f(r)|$, $\mu(r)=u(r)^2$, and $d(g)=\|f\circ g-f\|_2$. Thus $\mu$ is a probability on nonzero frequencies. For a dilation $g$ with slope also denoted by $g$,
$$
 \sum_r |u(gr)-u(r)|^2\le d(g)^2.
$$
We use the following counting observation. Given a set of input pairs $(r,g)$ with $g$ uniform on a list of multipliers, suppose each fixed output $k$ has at most a fraction $\eta$ of indices $g$ with $(k/g,g)$ in the set. Then
$$
 \Pr_{r\sim\mu,g}((r,g)\text{ in the set})\le 2\eta+2\mathbf E_g d(g)^2 .       \tag{1}
$$
Indeed, use $u(r)^2\le 2u(gr)^2+2|u(r)-u(gr)|^2$ and sum over the pairs.

We also use a simple intersection bound. Suppose $D$ subsets of a set of size $n$ have sizes at least $\delta n$, and each has intersection of size at least $\delta^2 n/2$ with at most $M$ of the others. Then
$$
 D\le 2(M+1)/\delta.                                                       \tag{2}
$$
Reduce each set to size $\lceil\delta n\rceil=\delta' n$, and count ordered intersections including the diagonal. Their sum is at least $D^2(\delta')^2 n$ by Cauchy–Schwarz and at most $D(M+1)\delta'n + D^2(\delta')^2 n/2$.

## Parameters and prime sets

Set
$$
 m=\left\lceil(\log Z/\log\log Z)^{1/3}\right\rceil,\quad
 A=1000m,\quad B=A^{4m},\quad T=B^{2m},\qquad \delta_i=A^{-i}.
$$
All estimates below apply for sufficiently large $Z$. For $1\le i\le m$ put $n_i=T/B^{i-1}$, $H_1=20\log T$. Stop at the first $j$ with
$$
 \delta_j^2 n_j H_j\ge 1000 Z.
$$
Until stopping, set
$$
 H_{i+1}=\min(Z/4,\ \delta_i^2 n_i H_i/1000).
$$
Here $H_1=o(Z)$, and a capped step $H_{i+1}=Z/4$ necessarily stops the process. Indeed $\delta_i^2 n_i\ge A^{4m^2-2m}$ throughout. The process stops by $m$, since before capping the growth factor is at least $A^{(7/2)m^2}$ for large $m$, and $(7/2)m^2(m-1)\log A\sim(7/6)\log Z$, which suffices. At all steps including a capped one the growth factor exceeds 10, by the stopping condition at the preceding step. In particular $\sum_{i\le j}H_i<Z/2$.

For each level $i\le j$, choose $n_i$ distinct primes in $(e^{H_i}/2,e^{H_i}]$. These ranges are disjoint and the prime number theorem supplies enough primes. Group the level-one primes into families of $B$ siblings. Give each family a distinct parent among the level-two primes, and continue until the top, grouping the top level into families with formal parents. There are $T$ leaves. For each leaf use the dilation with multiplier $g$ equal to the product along its path, including the leaf and its top ancestor. These $T$ multipliers are distinct and below $K^{1/2}$.

Use also $T$ distinct translations by integers $0\le b<X=\lceil e^{H_1}\rceil$, chosen so that
$$
  \mathbf E_b |e^{2\pi i b y}-1|^2\ge 1/4\qquad(1/(2X)\le |y|\le1/2).
$$
Indeed sample independently and uniformly in that integer interval. The expectation is at least $2-\sqrt2$ by the geometric series and $X\sin(\pi/(2X))\ge\sqrt 2$. Hoeffding's inequality on a net of mesh $1/(100X)$ gives values at least $1/2$ simultaneously with probability tending to one, since $T\gg\log X$ with ratio tending to infinity. Each summand is $4\pi X$-Lipschitz. Repeated samples occur with probability $O(T^2/X)=o(1)$.

Call $r$ initially good if $|r|<p/(2X)$, and good at level $i$ if at least $\delta_i n_i$ of its primes divide $r$. Parseval gives
$$
 \mu\{r\text{ initially bad}\}\le 4\mathbf E_b d(x\mapsto x+b)^2.              \tag{3}
$$

## One family controls all levels

Let $R_i$ consist of initially good frequencies good through level $i-1$ but failing at level $i$. For $r\in R_i$, mark a leaf $g$ if at most $2\delta_i B$ primes of the sibling family on its path at level $i$ divide $r$. At least half the leaves are marked by averaging, since all siblings have equally many descendant leaves. Apply (1) to the union of the pairs $(r,g)$ with $r\in R_i$ and $g$ marked for $r$.

Fix $k\ne0$ and $i$, and within one family of siblings at level $i$ take each child having at least one descendant $g$ with $r=k/g\in R_i$ marking $g$. Keep one such leaf and input per child. Consider two different retained children with leaves $g,h$ and inputs $r,s$. Cancel the common factors above level $i$ from $gr=hs\bmod p$ to obtain
$$
 G r\equiv H s\pmod p,\qquad 1\le G,H\le e^{2H_i}.
$$
At level one this is an integer equality since $G,H\le X$ and $r,s$ are initially good. For $i>1$ it is an integer equality whenever $r,s$ share at least $\delta_{i-1}^2 n_{i-1}/2$ preceding-level prime divisors. Their product in this case has logarithm at least $\delta_{i-1}^2 n_{i-1} H_{i-1}/4\ge250 H_i$. It is coprime to $p$ and divides $Gr-Hs$, whose magnitude is at most $p e^{2H_i}$, proving the equality.

Each such equality forces the prime of the child for $h$ to divide $r$, since that prime divides $H$ and is coprime to $G$. Hence for each retained child at most $2\delta_i B$ of the other children give such an equality. By (2) at level $i-1$, or directly for $i=1$, at most
$$
 2(2\delta_i B+1)/\delta_{i-1}
$$
children were retained, with $\delta_0=1$. This fraction of the family is at most $6/A$. Thus for each fixed $k$ at most $6m/A$ of all leaves give a marked pair at some level. Formula (1) yields
$$
 \sum_i\mu(R_i)\le 24m/A+4\mathbf E_g d(g)^2.                              \tag{4}
$$

## Final dilations

Let $D=\lceil L/Z\rceil$, and choose $d_*= \lceil D/2\rceil$ primes $q$ in $(K/4,K]$, possible by the prime number theorem since $K\ge L$, $L/Z\to\infty$. Use dilation by these primes, distinct from the leaf multipliers.

Write $R$ for frequencies initially good and good at every level. For any $r\ne0$ at most $L/(4\log(K/4))$ selected primes have $q^4\mid r$. Thus at least a third have $q^4\nmid r$. Use (1) for the pairs with $r\in R,\ q^4\nmid r$, using as auxiliary multipliers $q^{-4}$. For fixed $k=q^{-4}r$, if two selected primes $q,q'$ with inputs $r,s$ occur, then
$$
 (q')^4r\equiv q^4s\bmod p.
$$
If $r,s$ shared at least $\delta_j^2 n_j/2$ top primes this would be an integer equality, since the product of those primes would exceed $K^4$ by the stopping condition. But equality implies $q^4\mid r$. By (2) each output has at most $2/\delta_j$ such indices. Since $d(q^{-4})\le4d(q)$, (1) implies
$$
 \mu(R)/3\le 4/(\delta_j d_*)+32\mathbf E_q d(q)^2.                         \tag{5}
$$
Here $T\le D$ in our range of $K$ by taking $C$ sufficiently large, since $\log T=O((\log Z)^{2/3}(\log\log Z)^{1/3})$ and $Z\le L$. Hence $\delta_j d_*\to\infty$.

Equations (3)–(5) force a positive absolute lower bound on the sum of the three average squared displacements. To pass to a uniform family without repeated maps, take $N=\lceil D/T\rceil$ disjoint copies of each of the leaf and translation families as follows. For each original map $g$ include both $u_\ell$ and $u_\ell\circ g$, where $u_\ell$ is a translation depending on the copy and the map. Choose the integer offsets of these translations greedily in $[1,K-X]$ to avoid all coincident maps. A translation generator $g$ here must be nonidentity, a condition we impose at sampling (probability of zero is $O(T/X)$). Each previously chosen map excludes at most two offsets, and only $O(D)=o(K)$ maps are needed. Also $X=o(K)$. The displacement of each original map is bounded by the sum of the two new displacements by the triangle inequality. These $4NT$ maps and the $d_*$ final dilations therefore give the theorem.

For the representation-theoretic version, use any unit vector orthogonal to the translation-fixed subspace of a unitary representation of the affine group. Replace $u(r)$ by the norm of its projection to the translation-character space of frequency $r$. Dilations permute the spaces, and the same squared displacement inequalities follow from the reverse triangle inequality on each space. The converse follows by taking the permutation action. This also proves a uniform isoperimetric lower bound for all subsets of size at most $p/2$, by testing centered indicators.

See the [full-family estimates](../../results/algebra-and-coding/r087-affine-expansion-on-a-prime-field/PROOF.md) and [source checks](affine-prior.md).
