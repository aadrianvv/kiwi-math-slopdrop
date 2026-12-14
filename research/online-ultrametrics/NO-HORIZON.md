# No horizon is needed for the online packing exponent

Research draft. Proposed proof, not externally reviewed. Uses the delayed-prefix rule of [the known-horizon note, §1](PROOF.md).

**Theorem.** For each fixed integer $d\ge1$ a single deterministic algorithm embeds any sequence of ultrametric points in $\mathbb R^d$ online, with no bound on the length of the sequence or on the range of its distances. After every $q\ge2$ arrivals its distortion is at most
$$
q^{1/d}\exp\!\left(O_d\!\left(\sqrt{\log q\,\log\log(3q)}\right)\right).
$$
Points once placed are never moved or rescaled. Distortion here is the product of expansion and contraction, as in [Licht–Newman–Rabinovich, ESA 2026, §2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.39/LIPIcs.ESA.2026.39.html). This answers the horizon question in their introduction for ultrametrics and improves their fixed-dimensional exponent from Theorem 5. The product convention matters: unlike the known-horizon construction, this statement does **not** assert online non-contraction in a fixed normalization.

## 1. Epochs on a common binary grid

All output coordinates are specified by binary digits in positions $k\in\mathbb Z$, weighted by $2^{-k}$. The first point is the origin. At each epoch $t=64,65,\ldots$ we group bits in blocks of length $b_t$, a nondecreasing power of two. Block $j$ consists of positions
$$
(j-1)b_t+1,\ldots,jb_t
$$
in each coordinate, viewed as a vector digit in base $G_t=2^{b_t}$. The arrangement is aligned in both directions, including at negative indices. Grouping does not change the vector represented.

During epoch $t$ abbreviate the parameters by $Q,G,b,L,s$. All points from earlier epochs are seeds for the delayed-prefix rule of the known-horizon note. In epoch 64 the origin alone is a seed. Continue until there are $Q=Q_t$ points **in total**, then start the next epoch.

For the available digits of epoch $t$ require:

* the first bit of every coordinate in the block is zero;
* in the first coordinate the block begins with
$$
0\,1^{u}\,0\,w_t,
$$
where $w_t$ is the ordinary binary expansion of $t$ without leading zeros and $u$ is its length.

These markers are prefix-free, and none begins with two zeros. The alphabet has size $2^{db-d-2u-1}$ provided $b\ge2u+2$. Choose an arbitrary fixed order on it. After the first empty child in any insertion, continue with its first digit repeated forever. Thus strings have finite descriptions; no alteration of a previously placed point is involved.

At the start of each new epoch no seed uses an available digit at **any** block position. Indeed, every block of a previously assigned string, in the block system at the time of assignment, begins either with an earlier or then-current marker in its first coordinate, or with two zeros, and begins with zero in every coordinate. This holds for copied blocks as well: in a coarser grouping a block begins at an old block boundary, so the same assertion follows by induction. The origin poses no exception. Prefix-freeness now proves the claim. During the epoch, a prefix may of course be copied from an old string; the requirement of an available digit applies only at newly chosen steps.

## 2. Restarting the prefix rule without changing an image

We require the following inequalities, established below:
$$
s^L\ge Q,\qquad 2^{db-d-2u-1}>Ls,\qquad s\ge2^d,
\tag{1}
$$
and, with primes denoting the preceding epoch,
$$
2^d(G')^{dL'}\le s^{L-1}. \tag{2}
$$

The first epoch starts with just one seed, satisfying all prefix and count constraints. Suppose inductively the rule has worked through the preceding epoch. In base $G'$ the forward prefix property and the delay bound (2) of the known-horizon note hold for the seeds. Consequently,
$$
\|F(x)-F(y)\|_\infty\ge \tfrac12(G')^{-L'}\rho(x,y).
\tag{3}
$$
Indeed at the first different digit, the leading difference in some coordinate has magnitude at least one digit unit, whereas all later digits in that coordinate can differ in total by at most half a unit, by the leading zero in each block. The source distance satisfies the claimed bound by the delay property.

The forward prefix property persists under regrouping: $G^{-j}=(G')^{-j b/b'}$, and the old prefix through $j b/b'$ is exactly the new prefix through $j$. We next check **all** initial count constraints for the new grouping. Consider any occupied cell at new depth $j$; its images lie in a cube of side $G^{-j}/2$ by the leading zeros. Put $h=j+1-L$. Representatives of distinct source classes at level $h+\nu$, for $0\le\nu\le L-1$, are separated in sup norm by strictly more than
$$
\tfrac12(G')^{-L'}G^{-h-\nu}.
$$
Thus the ratio of the cell side to this separation threshold is
$$
R_\nu=(G')^{L'}G^{1-L+\nu}.
$$
From (1) we have $s^{1/d}\le G$. Hence (2) gives
$$
R_\nu\le \tfrac12 s^{\nu/d}.
$$
For $\nu=0$ there can be only one class. For $\nu\ge1$ the number of representatives is at most $(1+R_\nu)^d\le s^\nu$ by disjoint equal-cube packing and $s\ge2^d$. This proves the entire invariant for the seeds, not merely a count at the root scale.

By (1) and the fresh alphabet at every cell, the delayed-prefix rule now works through the current epoch. During the epoch, including for pairs of old points, its forward and delayed prefix properties give
$$
\tfrac12 G^{-L}\rho(x,y)\le\|F(x)-F(y)\|_\infty
                \le \tfrac12 G\,\rho(x,y).
$$
Here the lower bound is as in (3), and the upper bound follows from the common prefix in the source and the leading zeros. Thus throughout this epoch Euclidean distortion is at most $\sqrt d\,G^{L+1}$.

## 3. An explicit schedule

Use base-two logs in this section. Take
$$
\ell=\log_2 t,\quad Q_t=t^{4096 d t^2},\quad H_t=\log_2 Q_t,
\qquad b_t=2^{\lceil\log_2(128t\ell)\rceil}.
$$
Write
$$
J=d+\lceil16\ell\rceil,\qquad
s=2^{db-J},\qquad L=\left\lceil\frac{H_t}{db-J}\right\rceil .
$$
The block lengths are aligned as required. These choices are deterministic; integer comparisons of powers suffice, for example to find the smallest power of two $b$ with $2^b\ge t^{128t}$.

We have $128t\ell\le b<256t\ell$, $J\le18d\ell$, and $L\le34t$ for $t\ge64$. Also $u\le\ell+1$, so $b\ge2u+2$ and $2^{J-d-2u-1}\ge 2^{14\ell-3}>L$. This proves (1). The ceiling defining $L$ gives
$$
db L\le H_t+db+JL\le H_t+870d t\ell,\qquad
(L-1)\log_2 s\ge H_t-db\ge H_t-256d t\ell.
$$
For $t>64$, $H_t-H_{t-1}\ge4096d t\ell$. The last two estimates imply (2) with room to spare.

Finally, for $Q_{t-1}<q\le Q_t$, $t>64$,
$$
\log_2(\sqrt d\,G^{L+1})\le H_t/d+O_d(t\log t)
                   \le (\log_2 q)/d+O_d(t\log t),
$$
since $H_t-H_{t-1}=O_d(t\log t)$. Here $t\log t=O_d(\sqrt{\log q\,\log\log(3q)})$ by the lower endpoint of the epoch. The finite initial epoch can be absorbed into the dimension-dependent constant. The very large numerical parameters are only for simplicity; no efficiency or best subpower-factor claim is made.
