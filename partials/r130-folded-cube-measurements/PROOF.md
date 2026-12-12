# Optimal nonadaptive sign measurements on the folded cube

**Research draft · 12 December 2026 · AI-assisted · unrefereed.**
This proposes answers to the first two parts of [Lü and Ye, Question 7.2](https://arxiv.org/abs/2012.00396v2)
(*Discrete Applied Mathematics* 309 (2022), 147–159). The construction works for
both parities. The third limit and the additive bound in Conjecture 7.1 remain open here.

## Result

Let $F_n$ be the antipodal quotient of the binary cube. Its metric dimension
$\beta$ and doubly resolving number $\Psi$ satisfy

$$
\beta(F_n)\sim\Psi(F_n)\sim\frac{2n}{\log_2 n}.
$$

In particular **both** $\beta(F_{2j})/\beta(F_{2j-1})$ and
$\Psi(F_{2j})/\Psi(F_{2j-1})$ **tend to 1**. The authors predicted 2
for each. We also obtain $\varphi(F_n)=O(n^{2/3}\log n)$ for their
local parameter (defined after Lemma 2.1). The [companion proof](../r175-local-folded-cube-parameter/PROOF.md) improves this to the sharp order $\Theta(n^{2/3})$.

Equivalently, one can recover any unknown sign vector up to global sign
from $(2+o(1))n/\log_2 n$ nonadaptive measurements

$$
|a\cdot x|+c,\qquad a\in\{-1,1\}^n,
$$

even for an unknown real offset $c$ common to all measurements. Indeed
$d([a],[x])=(n-|a\cdot x|)/2$. Resolving means that exact distances
determine the vertex. Double resolution means that distances determine it
even modulo an additive constant.

The lower bound is standard. A uniform vertex has entropy $n-1$ bits.
Each distance is a function of a binomial $(n,1/2)$ variable and therefore
has entropy at most $\tfrac12\log_2 n+O(1)$ (add independent uniform
noise on a unit interval and use Gaussian maximal entropy).
Apply subadditivity and $\beta\le\Psi$.

The proof of the upper bound has three ingredients. A small calibration
family removes the common offset. A variant of a coin-weighing matrix has
almost full capacity while its outputs modulo a small power of two can be
interpolated from very few rows. These residues determine the signs of
most readings. Finally we recover missing readings by summing across
disjoint blocks. All choices of queries precede the observations.

## 1. Removing the offset

Partition the coordinates into $r=\lceil 10 n^{2/3}\rceil$ blocks, each
of odd size except possibly one, of maximum size $L\le n/r+2$. For large
$n$ this is possible by distributing pairs after assigning one coordinate
to each block and, if necessary, one extra to the last. For a vector $x$
write $u$ for its block sums. A block-constant random sign query gives
$|z\cdot u|$, for independent fair signs $z_i$.

For any two possible profiles $u,v$ and any fixed nonzero integer $h$,
we claim

$$
\Pr\bigl(|z\cdot u|-|z\cdot v|=h\bigr)\le 1-\epsilon
$$

for some absolute $\epsilon>0$. The event implies that one of
$z\cdot(u\pm v)$ equals $\pm h$. One of $u\pm v$ has at least
$(r-1)/2$ nonzero coordinates, so its contribution is $O(r^{-1/2})$
by the Littlewood–Offord bound (after orienting weights positively, the
subsets giving a fixed sum form an antichain). If the other has at least
two nonzero coordinates, condition on all but two of them. At least
three distinct sums occur, so at most three of four choices work. Zero
support cannot work.

In the remaining case, negate $v$ if necessary so $u,v$ agree except
at $i$. Put $W=\sum_{j\ne i}z_j u_j$. Its variance $V\ge r-2$ and
$\mathbb E W^4\le 3V^2$ give
$\Pr(|W|\ge\sqrt{V/2})\ge1/12$ by Paley–Zygmund.
Here $\sqrt{V/2}>L$. On this event the difference is
$\operatorname{sgn}(W)z_i(u_i-v_i)$, which has either sign equally often.
This proves the claim.

There are at most $(2L+1)^{2r}(2n+1)$ profile pairs and relevant shifts.
A union bound gives $O(r\log n)$ queries that rule out every nonzero
shift. Thus the offset is determined, even if the vertex is still
ambiguous. One may include the all-positive query. Relative to it, all
distance differences now determine the distance to it, proving the bound
on $\varphi$ by vertex transitivity.

Henceforth orient $x$ by $x_1=1$. At cost two absolute queries we may
request any signed sum $T$ on the remaining coordinates with coefficients
$\pm1$, since $|T+1|^2-|T-1|^2=4T$. In particular, after learning the
total, any subset sum off coordinate 1 costs at most two queries by
flipping exactly that subset. We will use this privilege only $o(n/\log n)$
times.

## 2. A detecting matrix with low degree modulo powers of two

Write $m=2^k$, $w=\lceil k^{2/3}\rceil$, $t=\lceil 10\log_2 k\rceil$,
and $D=\lfloor k/2-w\rfloor$. Rows are points $y\in\{0,1\}^k$.
For each nonempty $S\subseteq[k]$ with $|S|\le k/2+w$ and each integer
$3w\le j<|S|$, choose $P\subseteq S$ of size $j+1$, for example its
first $j+1$ elements. Use the binary column

$$
f_{S,j}(y)=\left(\prod_{i\in S\setminus P}y_i\right)
\frac{1-\prod_{i\in P}(1-2y_i)}{2}.
$$

The number $p=p(k)$ of columns is $(1/2+o(1))km$.
Indeed $\sum_S |S|=km/2$, the discarded upper tail costs at most
$km\exp(-2w^2/k)$ by Hoeffding, and at most $3wm$ further columns
are discarded.

For arbitrary sign inputs $x_{S,j}$ in one block, put
$F(y)=\sum x_{S,j} f_{S,j}(y)$. Two facts are essential.

* **Detection.** All values of $F$ determine the inputs. Its multilinear
  coefficients are obtained by Boolean lattice inversion. Process sets
  $S$ in descending size, subtracting already recovered contributions.
  The coefficient on the monomial indexed by $S$ is then
  $\sum_j(-2)^j x_{S,j}$. Two different sign assignments cannot give
  the same sum since the highest differing power dominates all smaller
  ones together. The same proof allows any subset of the columns.
* **Interpolation.** Modulo $2^t$, each column has degree at most $D$
  for large $k$. A term using $s\ge1$ variables of $P$ has coefficient
  $(-2)^{s-1}$, so only $s\le t$ need be kept. The degree is at most
  $|S|-j-1+t\le D$. Thus the values of $F$ on points of weight at most
  $D$ determine all its residues by the same inversion, which uses no
  division. The number of these points is
  $M\le m\exp(-2w^2/k)=o(m/k^A)$ for every fixed $A$.

## 3. Converting absolute values into signed data

Reserve $q=k^{24}$ helper coordinates in addition to coordinate 1.
Their signs are learned by subset queries. Divide the other coordinates
into $b$ blocks of at most $p$ columns, learning their totals as well.
Section 5 chooses $k$ so $b=\Theta(k^3)$.

For each block and each row $y$ use just **one** absolute query. Put
$+1$ outside the block and the helpers, $1-2f_{S,j}(y)$ inside the block,
and independent fair signs $a_{y,i}$ on the helpers. Its signed value is

$$
U(y)=C-2F(y)+\sum_{i=1}^{q} a_{y,i} x^{\rm help}_i,
$$

where $C$ is the known sum of all nonhelper coordinates including coordinate 1.
The $M$ low-weight values of $F$ are learned separately by subset queries.
Consequently $U(y)\bmod 2^t$ is known everywhere. Together with $|U(y)|$
this gives $U(y)$ and hence $F(y)$ unless $2^{t-1}\mid U(y)$.
Mark all such rows as erased.

There is a fixed choice of helper signs leaving at most $m/k^5$ erasures
per block **simultaneously for all inputs**. To see this, fix the residues
of $C$, the $M$ interpolation values and the helper input signs. These
specify at most $2^{t(M+1)+q}$ cases per block. For one case the
erasure events are independent across rows. The probability of any
specified residue modulo $2^{t-1}$ for a sum of $q$ independent signs
is $O(2^{-t}+q^{-1/2})=O(k^{-10})$. Indeed on the binomial count scale
one sums a unimodal mass function along a progression of spacing
$2^{t-2}$. Apart from the two terms bracketing the mode, each term is
bounded by the average on a disjoint interval of that length towards
the mode. The maximum atom is $O(q^{-1/2})$.

With $s=\lceil m/k^5\rceil$, the chance of at least $s$ erasures is at
most $\binom ms O(k^{-10})^s=\exp(-\Omega(s\log k))$.
Since $t(M+1)+q=o(s)$, a union bound over cases and blocks proves the
assertion. The small number of residue patterns is crucial here.

## 4. Repairing arbitrary sparse erasures

Arrange the $bm$ values $F$ in $b$ lists of length $m$. In one round,
permute each list independently and uniformly and take the $m$ sums
across lists in corresponding positions. Each sum is a single subset
sum of inputs, since the blocks are disjoint.

There exist $k$ rounds such that every nonempty set of
$e\le bm/k^5$ entries has a sum containing exactly one member of the
set. Indeed, failure for a fixed set in one round forces its positions
into at most $l=\lfloor e/2\rfloor$ of the $m$ slots. For $e=1$ failure
is impossible. Otherwise its probability is at most

$$
\binom ml(l/m)^e\le (\mathrm e\,e/(2m))^{e/2}.
$$

Here $\mathrm e$ denotes Euler's number. Sampling without replacement
within each list can only decrease the probability of containment.
Since $e/m=O(k^{-2})$, failure in all rounds has probability
$\exp(-\Omega(ke\log k))$. There are at most $(bm)^e=\exp(O(ke))$
choices. Summing over $e$ proves existence.

Take these sums in advance. A sum containing just one current erasure
recovers that entry. Repeat until all values are known. Section 2 then
recovers every block.

## 5. Accounting

Choose the largest integer $k$ with $2^k k^4\le n$ and take
$b=\lceil(n-1-q)/p(k)\rceil$, truncating the last block as needed.
Then $k\sim\log_2 n$, $b=\Theta(k^3)$, and
$bm=(2+o(1))n/\log_2 n$. The total query count is at most

$$
bm+O(n^{2/3}\log n+q+b+bM+km)=(1+o(1))bm.
$$

Repeated landmarks can be collapsed. This finishes the proof.

## Context and checks

Lü and Ye already prove the sharp first order for ordinary resolution
in odd dimension. The [earlier Kiwi partial](../wave-16-8-folded-cube-doubly-resolving/PROOF.md)
gives upper constant 4 for double resolution and uses odd blocks for
sparse pairs. Section 1 uses the same block principle for a different
purpose. Section 2 adapts the classical Lindström detecting-family idea
(see Lü and Ye, Theorem 6.1). The additional ingredients are the degree
cutoff, the uniform control of sign ambiguity and the disjoint-block
repair. The choices of queries are existential. No finite-size efficiency
or priority guarantee is claimed.

Run `python3 checks/replay.py` from this directory for finite checks of
the algebra and the recovery steps. The asymptotic estimates above are
independent of these checks.
