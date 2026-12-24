# Compressing symmetric rendezvous strategies

Use the model of [the deadline note](../r122-symmetric-rendezvous-at-the-deadline/PROOF.md). Let $M_n$ denote the
minimum mean first meeting day over infinite strategies, counting the
first visit as day one. Write $c=\lim M_n/n$ and
$f(t)=\lim F_n(\lfloor tn\rfloor)$.

**Claim.** Both limits are computable, with the following effective rates
for $n\to\infty$ and each fixed positive integer $A$.
$$
 |M_n/n-c|=O((\log\log n)^2/\log n),\qquad
 \sup_{0\le t\le A}|F_n(\lfloor tn\rfloor)-f(t)|
 =O_A(\log\log n/\log n).
$$

[Du, §14](https://arxiv.org/abs/2612.11388) asks about existence and
the exact mean coefficient. [Long](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/asymptotic-limit.md)
already gives existence and a template infimum, with a much faster
[one-sided estimate](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/finite-size-rate.md)
for $c-M_n/n$. Here the additional direction is from arbitrarily large
games down to $n$. We give a common comparison for all source sizes
$N\ge n$.

## Parameters and approximation

Use natural logarithms. For a horizon $K$ in normalized time, a positive
integer, put
$$
 b=\lceil(\log n)^2\rceil,\quad H=Kb,\quad
 k=\lfloor\log n/(8\log\log n)\rfloor,\quad
 R=kH+K+2,\quad L=Kb(H+1)^k.
$$
We will take $K$ fixed or $K=\lceil 2\log\log n\rceil$. Then
$L\le n^{1/2}$ eventually. All estimates below may be used when $k\ge2$,
$n\ge 16$, $n\ge 8(H+1)^2$, $n\ge 2HR$ and $R\le n/b$.

In an $m$-letter game call at most $H$ specified letters anchors and the
others light. Assume every light letter occurs at most $m/b$ times.
For two words length $Km$ and any prefix, form
$$
 D=\prod_a(1-d_a/m)\prod_{a'}(1-d'_{a'}/m)\exp(-z/m),
$$
where $d_a$ counts distinct light letters visited opposite anchor $a$,
and $z$ counts distinct light-light pairs. By the argument of
[Du, Lemma 2.2](https://arxiv.org/abs/2612.11388) with Long's quantitative
sparse estimate, survival differs from $D$ by at most
$$
 E_m=4H^2/m+2/m+4/b+8K/m+8KH/m.                       \tag{1}
$$
Indeed conditioning away anchor-anchor matches and replacing exposed
lists by independent samples costs at most $4H^2/m$. For the remaining
permutation of size $r\ge m/2$ with $z'$ remaining forbidden pairs,
Long's inequality (2) costs at most
$1/r+2m/(br)+Km/(r(r-1))$. Under the conditioned injections each
light endpoint is removed with probability at most $2H/m$, so
$\mathbb E|z'/r-z/m|\le 8KH/m$. This expectation bound remains sufficient
when multiplying the error by the indicator of mixed avoidance.

## A finite menu and its witnesses

From any source law at size $N\ge n$, draw $k$ independent length-$KN$
words. Use anchors for letters occurring more than $N/b$ times in each
word, numbering them privately from 1 through at most $H$. Divide time
at $\lfloor jN/b\rfloor$, $0\le j\le Kb$. A cell consists of times
in the same interval having identical vectors of anchor indices across
the $k$ words, with zero used for a light visit. There are at most $L$
cells. Write $p_C$ for each cell size divided by $N$.

In each word $i$ and for each light letter retain only its first
occurrence opposite each particular anchor of each other menu word,
taking the union of these witnesses. There are at most $kH$ retained
visits per letter. Its record gives the number retained in each cell.
These records determine whether the letter was tested against any
given opposing anchor before any grid boundary. Include zero records
for unused letters and the anchors themselves.

For each $i$ separately take the empirical distribution of its $N$
records. Preserve the means of all cell counts and of all the
zero-one tests just described. By Carathéodory this takes a distribution
on at most
$$
 D_0=1+L+kH(Kb+1)
$$
records from the original distribution. In particular every record in
use still has total count at most $kH$.

## Rebuilding the menu

Give cell $C$ exactly $\lfloor n p_C\rfloor$ time positions, in grid
order. Within each grid interval the cells can be ordered arbitrarily.
Reserve $H$ letters per target word for anchors. For each retained record
of probability $v$ assign it $\lfloor(n-H)v\rfloor$ separate light
letters. Their requests fit in every cell since the source mean count
there is at most $p_C$. At any grid boundary, every normalized mixed
count is at least the corresponding source count divided by $N$ minus
$(H+D_0)/n$. Here the target boundary is the end of the corresponding
cells. Indeed a test preserved by a record survives every ordering
within its cells. Fill remaining light positions by cycling through
$n-H$ letters. Each letter gets at most $K+2$ additional visits by
the size assumptions. The missing fewer than $L$ days at the end of
the entire word can be filled with anchors.

Independently permute the positions of each word in each cell uniformly.
For different menu indices, the expected number of repeated light-light
pairs, counting every occurrence after the first, is at most
$3LR^2$. To check this, reveal cells successively. Against pairs from
earlier cells, condition on the first word in the current cell of
size $s$. Each of its letters has at most $R$ previous partners and
each such partner has probability at most $R/s$ in the second word.
This costs at most $R^2$ repetitions. Within the cell the expected
number of colliding pairs of positions is at most
$\binom{s}{2}(R/(s-1))^2\le R^2$ for $s\ge2$ by independence.
This estimate uses distinct menu indices, including when their original
words happened to be identical.

Consequently at a grid boundary the expected normalized loss of distinct
light-light pairs is at most $(L+3LR^2)/n$, measuring loss by its
positive part. Indeed the source distinct count is at most the number
of light-light positions. Each corresponding target position is present
up to cell rounding, with only repeats to subtract. Products on the
unit cube and the decreasing exponential on the nonnegative axis have
coordinatewise Lipschitz constant one in the normalized counts.
So by (1) the expected target survival for different indices exceeds
source survival by at most
$$
 2E_n+[2H(H+D_0)+L+3LR^2]/n .
$$

## Passing to optima

For each realization of this construction use the same fixed menu for
both players, with independent uniform choices of index. The diagonal
costs at most $1/k$. Averaging over menus, different source indices
have the original independent law. Survival changes by at most $1/m$
per day at size $m$, since the unconditional meeting probability on
each day for fixed words is $1/m$. Comparing at any $0\le t\le K$
to the previous grid point and allowing for all the rounded cells,
the excess of average target survival at $\lfloor nt\rfloor$ over
source survival at $\lfloor Nt\rfloor$ is at most
$$
 B_n=1/k+2E_n+[2H(H+D_0)+2L+3LR^2+4]/n+2/b .
$$
No shared randomness is required. For each objective some deterministic
menu has cost at most this average. In particular the deadline optimum
at size $n$ exceeds that at $N$ by at most $B_n$.

For the other direction Long's dilation and (1) give
$f(t)\le F_n(\lfloor nt\rfloor)+ E_n+1/n$ by expanding each day
into an equal length block, letting the target tend to infinity,
and using the same classification as above. For clarity, an anchor
stays fixed, and each light letter scans its own disjoint group of
$\lfloor N/n\rfloor$ clones in the same order every time. At block
boundaries all mixed and distinct light-light counts scale exactly by
the group size. The fine error tends to zero by Du's lemma at fixed
base size, or by (1) with fixed anchor count and light frequency
at most $Kn/N$.

For the mean take a source minimizer of
$\mathbb E\min(\tau,KN+1)$, where $\tau$ is first meeting day.
Its final survival is at most $e^{1-K}$ by Long's truncation argument.
Indeed writing $U_j=\sum_{a=j}^{KN}\Pr(\tau>a)$, switching at $j$
to independent uniform visits implies $U_j\le N\Pr(\tau>j)$ by
optimality. Thus $U_{j+1}\le(1-1/N)U_j$, $U_0\le N$, and the
last $N$ terms bound the final survival. After $Kn$ target days
use independent uniform visits, costing exactly one additional unit
conditional on failure. Integrating the step survival functions and
adding the terminal survival gives
$$
 M_n/n\le M_N/N+(K+1)B_n+e^{1-K}.
$$
Let $N\to\infty$. Conversely Long's dilation gives
$c\le M_n/n+(K+1)E_n+e^{1-K}$ by the same truncation.
The stated rates follow.

All finite-horizon minima here are minima of rational quadratic forms
on finite simplices, computable to any accuracy by finite grids.
The explicit errors and the same truncation estimate therefore yield
arbitrary precision for $c$ and for $f$ at rational times, with the
unit Lipschitz bound extending the latter to computable times. The
algorithm has no practical efficiency guarantee.
