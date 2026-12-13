# Deterministic constructions at the optimal alphabet order

Companion to [the endpoint theorem](ENDPOINT.md). We give two versions.

* For finite length $n$ and rational $0<\epsilon<1$ there is a
  **deterministic** algorithm for an $\epsilon$-synchronization string
  on $O(\epsilon^{-3/2})$ symbols in time polynomial in $n$,
  $1/\epsilon$ and the input bit length.
* For every **fixed** $\epsilon$ there is a highly explicit infinite
  string over $O(\epsilon^{-3/2})$ symbols. The first $n$ symbols take
  $O_\epsilon(n)$ time, and a window of length $O(\log(i+2))$
  starting at $i$ takes $O_\epsilon(\log(i+2))$ time, in the same model
  as [Cheng et al., Theorem 1.3](https://arxiv.org/pdf/1803.03530#page=4).
  No polynomial dependence on $1/\epsilon$ is asserted for these
  linear and local running times.

Both versions use the weak matching theorem of the endpoint note
with a different choice of templates. The constants are large; the
algorithmic assertions are asymptotic.

## 1. A deterministic template table

Keep the notation $k,p,t,b,M,L_0,N$ from §4 of the endpoint proof.
In particular $p>2^{512}$ and $b=\lfloor p/2^{30}\rfloor$.
We construct a table of $p^{32}$ templates such that
$$
     T(z,z')\le8192 b p^{1/3}\quad\text{for all different
          table entries }z,z'. \tag{1}
$$
This takes time polynomial in $p$.

Choose by Bertrand's postulate an odd prime
$p^{1/3}\le r\le4p^{1/3}$. First construct a family of $r^{96}$
orders on $r$ symbols with any two distinct members having common
subsequence length at most $4\sqrt r$. For each new order, forbid
common subsequences of length $h=\lceil4\sqrt r\rceil$ with all
previous orders. For a uniform random order the expected total
number of witnesses against the previous orders is at most
$$
 r^{96}\binom rh/h!\le r^{96}(e^2/16)^h<1.
$$
The inequality holds for $r>2^{170}$, since
$96\log r<\sqrt r$ there and $e^2/16<e^{-1/2}$.

Build the new order greedily by conditional expectations.
Against a fixed old order, assign its ranks to the symbols.
For a given new prefix, count by dynamic programming all increasing
subsequences of the prefix by length $j\le h$ and final rank $u$.
Include the empty subsequence with rank zero. For each such subsequence
let $a$ be the number of unused ranks greater than $u$.
In a uniform completion its expected number of extensions to length
$h$ is $\binom{a}{h-j}/(h-j)!$: a given subset of those ranks appears
in increasing order with probability $1/(h-j)!$.
Summing over prefix subsequences and previous orders computes the
conditional expectation exactly. Choose a next letter that does not
increase the sum. At completion the integer count is zero.
All quantities have polynomial bit length, for example after clearing
denominators with $h!$. The construction is polynomial because the
number of requested orders is a fixed power of $r$.

Index these orders by the $r^{96}$ polynomials $f\in\mathbb F_r[X]$
of degree at most 95 (including the zero polynomial); call the order
$\pi_f$. The template indexed by $f$ uses the following order in
slot $j=0,\ldots,b-1$: apply the prime-cube construction in
[endpoint Lemma 4](ENDPOINT.md) with index $f(j\bmod r)$ and **both**
primary and innermost orders equal to $\pi_f$. Restrict to a common
fixed $p$-letter subset of the $r^3$ letters and relabel.
This is deterministic; independence of the two orders was needed
for the mean in Lemma 4, not for its pointwise comparisons.

For $f\ne g$, the indices agree in at most $95\lceil b/r\rceil$
slots by the root bound. Since $b\ge95r$, this is at most $96b/r$.
The common subsequence length in any other slot is at most $4r$
by the different-index argument of Lemma 4. In a slot with the same
index the deterministic product bound there gives at most
$r(4\sqrt r)^2=16r^2$. Therefore
$$
 T(z_f,z_g)\le 4br+(96b/r)16r^2
             =1540br\le6160 b p^{1/3}.
$$
Restriction cannot increase these costs. As $r^{96}\ge p^{32}$,
choose the first $p^{32}$ entries for (1).

## 2. Turning ordinary synchronization into weak matching

We need a template-index sequence on at most $p^{32}$ symbols such
that every weak matching in any interval $J$ has length at most
$6p^{-2}|J|$. It suffices to have a word in which every pair of
adjacent substrings of combined length $m$ has common subsequence
length **less than** $m/p^2$.

Indeed, occurrences of the same symbol at different positions must
be separated by distance at least $p^2$: a pair at distance $d$
gives a common letter across a cut of a length-$(d+1)$ interval,
forcing $d+1>p^2$. In a weak matching within $J$, every step repeating
the first coordinate therefore increases the second by at least
$p^2$. There are at most $|J|/p^2$ such steps, and the same bound
for steps repeating the second coordinate. Keep the first pair and
only subsequent pairs whose step from their immediate predecessor
increases **both** coordinates. This leaves a strictly increasing
matching at a loss of at most $2|J|/p^2$ pairs.

Orient the remaining pairs with the earlier position first, preserving
strict increase of both coordinates. As in §5 of the endpoint proof,
partition into batches cut at the first second-coordinate of each
batch. The total span length is at most $2|J|$, and each batch is
a common subsequence across a cut in its span. This argument uses
only strict increase on both sides and no identity pairs; the two
sides need not be disjoint as sets. Thus the strict part has length
at most $2|J|/p^2$. In particular the required bound with constant
6 holds.

## 3. Uniform finite algorithm for the template indices

For length $N$, use a product alphabet of two coordinates each of
size $Q=p^{16}$. For any two adjacent substrings of combined length
$m$ put $h=\lceil m/p^2\rceil$. A witness consists of $h$ positions in
each substring, paired in increasing order. In one random coordinate,
with independent uniform letters, a specified witness has matching
letters on all its pairs with probability $Q^{-h}$. All $2h$ variables
are distinct. There are at most
$\binom mh^2\le(e p^2)^{2h}$ witnesses for the fixed substrings.
Let $H$ be the smallest positive integer with $p^H>N$.

### 3.1 Short witnesses: deterministic local lemma

Use the first coordinate to forbid all witnesses with $h\le H$.
The event list is polynomial in $N,p$: there are at most $N^3$ choices
of two adjacent nonempty substrings, and
$(e p^2)^{2H}\le p^{6H}\le(pN)^6$.
The conditional probability of an event after arbitrary individual
letters have been set is easy to compute exactly. A conflicting
assigned pair gives zero, and otherwise each pair not completely
assigned contributes $1/Q$ independently.

Apply [Harris, Theorem 3.7(2)](https://arxiv.org/pdf/1909.08065v6#page=11)
with its slack parameter $1/4$ and its $\lambda=1$.
For any chosen variable, at fixed $h$ there are at most $(hp^2)^3$
choices of start, length and split of an interval containing it,
since $m\le hp^2$. Thus the theorem's sum over events using this
variable is bounded by
$$
 \sum_{h=1}^H (hp^2)^3(e p^2)^{2h}
              (p^{-16h})^{3/4}2^{2h}
 \le p^6\sum_{h\ge1}h^3(36p^{-8})^h < 1.
$$
For example $h^3\le8^{h-1}$ suffices for the last bound.
The scope size is at most $2H$, so the theorem's extra runtime
parameter $2^{2H}$ is polynomial in $p,N$. The number of events,
number of variables, alphabet size and partial-expectations oracle
runtime are polynomial as well. If the oracle is required to run
in time polynomial in the number of variables alone, pad with
unused variables up to $N+p$. This gives the required first
coordinate deterministically in polynomial time.

### 3.2 Long witnesses: conditional expectations

Use the second coordinate to forbid all witnesses with $h>H$.
Their total expected count in one random coordinate is at most
$$
 N^3(e^2p^{-12})^{H}<1
$$
since $p^H>N$ and $p>2^{512}$. To compute the conditional expectation
without enumerating these witnesses, fix a pair of adjacent substrings
and form the matrix $w_{ij}$ of conditional probabilities that a
position on the first side agrees with one on the second side.
Each entry is $0$, $1$, or $1/Q$. For any particular increasing
matching the pairs use disjoint variables, so its probability is the
product of its entries. Sum these products by the recurrence
$$
 A_1(i,j)=w_{ij},\qquad
 A_l(i,j)=w_{ij}\sum_{a<i,\ b<j} A_{l-1}(a,b).
$$
The sum of $A_h$ is precisely the expected witness count for these
substrings. Sum over the polynomially many adjacent substring pairs
with $h>H$. Rational arithmetic has polynomial bit complexity, since
denominators divide $Q^N$ and the total number of candidate position
lists has polynomial bit length. Assign each next symbol to keep the
conditional expectation from increasing. This constructs the second
coordinate with zero long witnesses in deterministic polynomial time.

In the product sequence any common subsequence of length
$\lceil m/p^2\rceil$ would be forbidden in one of the two coordinates.
Thus §2 applies.


## 4. Inserting the deterministic templates at the endpoint

Run the induction of [the endpoint proof, §4](ENDPOINT.md) with its
same constants $t=2^{30}$, $k_0=C=2^{1600}$. At each nonbase stage,
in place of its template resampling, construct the template-index
sequence from §3 and substitute the corresponding deterministic table
entries of §1. The atom-label sequence is independently obtained
by one smaller **deterministic** recursive call. No statistical
independence between the two resulting sequences is needed.

The different-atom comparison is still at most two. The sublist
with equal atom labels still contains at most $C |J| M^{-2/3}$ pairs,
each charged $8192 b p^{1/3}$ when the table indices differ. Block
pairs with equal table indices form a weak matching in the
template-index word and so number at most $6p^{-2}|J|$.
Charge them the full $L_0$ additionally. The endpoint interval
calculation (7) is replaced by
$$
 \begin{aligned}
 \frac3{L_0}\left(4+C M^{-2/3}\,8192 b p^{1/3}
                        +6p^{-2} L_0\right)
 &\le (24t+24576 C t^{-2/3}+18)p^{-2}\\
 &\le \big(32(24t+18)+(3/4)C\big)k^{-2/3}\\
 &\le C k^{-2/3}.
 \end{aligned}
$$
This proves the same weak matching estimate. Each stage is polynomial
in the current $n,k$, the next length never increases, and the next
alphabet size strictly decreases. Thus the whole algorithm runs in
deterministic time polynomial in $n,k$. Choosing an integer
$k\ge(4C/\epsilon)^{3/2}$ within a constant factor gives the finite
algorithm stated above. Integer roots, trial division for primes and
rational arithmetic suffice. This construction also produces the
endpoint upper bound on twins deterministically.

## 5. Highly explicit infinite words for fixed parameters

For fixed $k$ use the same deterministic table but replace §3 by the
highly explicit infinite synchronization strings of
[Cheng et al., Theorem 1.3](https://arxiv.org/pdf/1803.03530#page=4)
with parameter $\eta=p^{-2}$. These have alphabet size
$O(\eta^{-3})=O(p^6)$, at most $p^{32}$ for sufficiently large
$p$. Increase the fixed base cutoff and $C$ by an absolute amount
if necessary, so every nonbase call has a prime in this range.
The adjacent-substring hypothesis of §2 then holds with room to spare.
Use the recursion directly on infinite words: the base case is a
constant infinite word, and every higher level expands its recursively
constructed infinite atom sequence by the corresponding infinite
template-index sequence. The same interval proof applies.

For a fixed output alphabet size all tables, block lengths and the
recursion depth are constants. To generate a prefix, request the
needed prefix of atom labels and of the highly explicit template
sequence, substitute blocks and take a prefix. This takes $O_k(n)$
time inductively. To answer a window query at position $i$ of length
$O(\log(i+2))$, request the covering block interval in the atom and
template sequences. Its length is $O_k(\log(j+2))$ at block position
$j=\lfloor i/L_0\rfloor$ (zero-based indexing). It is covered by a
constant number of the available logarithmic-window queries at that
level, with bounded initial indices handled by prefix access.
Division by fixed block lengths, parity tags and substitution cost
$O_k(\log(i+2))$ in total using the same model of computation as the
input construction. Induction over the fixed depth gives the desired
window access. Choosing $k$ of order $\epsilon^{-3/2}$ as in the
endpoint proof completes this second version.

