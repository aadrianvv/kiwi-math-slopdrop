> **ID:** `Wave 35.6` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [MathOverflow 511038](https://mathoverflow.net/q/511038)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-35-6.md)

---

# A linear lower bound for the word version of de Bruijn–Erdős

**Scope.** In [martin's MathOverflow question MO511038](https://mathoverflow.net/questions/511038/is-there-a-de-bruijn-erdos-theorem-for-words),
an alphabet of $`p`$ letters is to be covered by words of length at most
$`p`$, so that each ordered pair (including identical letters) occurs
as a subsequence in exactly one *word*, though it may occur more than
once there. We show that at least $`p/500`$ words are needed for $`p\ge3`$.
Together with the published construction of $`p-1`$ words for $`p\ge5`$,
this determines the asymptotic order, $`\Theta(p)`$. The exact minimum
and optimal constant remain open in this work.

**Statement.** Let $`p\ge3`$ and let $`F`$ be a family of $`m`$ words over a
$`p`$-letter alphabet, each of length at most $`p`$, such that for every
ordered pair $`(x,y)`$ of letters (including $`x=y`$) exactly one word of
$`F`$ contains $`xy`$ as a (not necessarily contiguous) subsequence; the
word may contain it more than once. Then $`p\le500m`$, i.e. $`m\ge p/500`$.
With the construction of $`p-1`$ words for every $`p\ge5`$ (Chow's
MathOverflow answer, below), the minimum $`m(p)`$ is $`\Theta(p)`$. The source
asks for a minimal family; only its order of growth is determined here.

## 1. Supports and occurrence intervals

For each letter $`x`$, let $`A_x`$ be the words containing it. Its unique
*home* is the word containing $`xx`$, equivalently where it occurs at least
twice. In each word, its occurrence interval is the closed interval
from its first to its last occurrence. The interval is a point in a
non-home word.

The supports of two different letters intersect in one or two words:
each common word supplies at least one of the two orders, and both
orders are required exactly once. Their occurrence intervals overlap
in a word exactly when that word supplies both orders. Consequently a
support intersection has size one exactly when the two intervals overlap
in the sole common word. Call these pairs *overlap pairs*, and charge
each to that word. Endpoints of different letters are distinct.

Every support has size at least two. A letter occurring in just one
word would force it to contain every letter and a duplicate, exceeding
length $`p`$. All supports are distinct. A repeated support for $`x,y`$
could only consist of the same two words. In each of those words, their
intervals are disjoint, or one word would supply both orders and the
other would supply at least one. Every other letter $`z`$ must occur at
least twice across the two words: a single occurrence would have to
lie in both of the disjoint intervals of $`x,y`$ in its one word.
Counting at least three occurrences apiece of $`x,y`$, including their
duplications, gives total length at least $`2p+2`$, impossible.
In particular, at most $`m`$ letters have support size two in a
family of $`m`$ words: their distinct pairs are pairwise intersecting,
so form a star or a triangle. For $`p\ge3`$ this also gives $`m\ge3`$.

## 2. A two-way interval decomposition

Retain for the moment only letters with $`r_x:=|A_x|\ge3`$, and define
$`d_x=r_x-2>0`$. On these letters let $`A`$ be the support-incidence
matrix (words are rows), let $`J`$ be the all-ones matrix, and let $`W`$
be diagonal with entries $`w_x=d_x^{-1/2}`$. The symmetric matrix

```math
K=W(A^{\mathsf T}A-2J)W
```

has diagonal 1, entry $`-w_xw_z`$ at each overlap pair, and 0 otherwise.
Its rank is at most $`m+1`$.

We will use the following property of *any* subset $`S`$ of letters
occurring in a given word. The principal submatrix $`K[S]`$ has at most
one negative eigenvalue, since before scaling it equals the Gram matrix
of the supports with that common word removed, minus $`J`$.
I claim that one can retain at least half the letters of $`S`$ such that
their principal submatrix is positive semidefinite, **or** their intervals
are all through one point. If $`K[S]`$ is positive semidefinite there
is nothing to do. Otherwise sweep right endpoints and let $`a`$ be the
first endpoint at which the induced principal matrix of intervals
ending at or before $`a`$ has a negative eigenvalue. The set ending
strictly before $`a`$ is positive semidefinite by definition. The set
starting strictly after $`a`$ is also positive semidefinite: it is
disjoint in intervals, and hence orthogonal in $`K[S]`$, to the set
ending at or before $`a`$, so another negative direction would
contradict the one-negative-eigenvalue property. The two strict
sets together thus give a positive semidefinite matrix. The remaining
intervals contain $`a`$; whichever of these two parts is larger
has size at least $`|S|/2`$. Both conclusions survive taking
subsets later.

## 3. Make the anchor words tractable

Let $`q`$ be the number of letters with $`r_x\ge3`$. If none, $`p\le m`$.
Otherwise choose an anchor letter $`y`$ of minimum support size among
these letters, and discard $`y`$ itself. The anchor words are $`A_y`$.
Color them red and blue independently and uniformly. Keep every other
letter belonging to only one anchor word, and keep a letter belonging
to two only if the two have opposite colors. Some coloring retains
at least $`(q-1)/2`$ letters. Thus each retained letter belongs to at most
one word of each anchor color.

Apply the two-way interval decomposition to each red block, retaining at
least half the letters in each block (and all letters in no red block).
Then do the same for blue blocks among the letters that remain. The red
conclusions persist. The final set has size $`t\ge(q-1)/8`$, and each
anchor block induced on it is positive semidefinite or consists entirely
of mutually overlapping intervals. If $`t=0`$ the bound is immediate.

An anchor block whose matrix is positive semidefinite contributes to the
off-diagonal portion of $`K`$ as $`-M_w`$, where $`M_w`$ is entrywise
nonnegative, symmetric, and has zero diagonal. Indeed its principal
matrix is $`I-M_w`$, since a pair occurring in this word cannot be
charged to a different word. Positivity implies $`\lambda_{\max}(M_w) \le1`$; nonnegativity and symmetry imply that every eigenvalue has
absolute value at most this maximum (apply the Rayleigh quotient to
the entrywise absolute value of a vector). Therefore
$`\|M_w\|_F^2\le |S_w|`$, the size of the block. The bound sums to at most
$`t`$ for the red positive semidefinite blocks, and at most $`t`$ for blue.

For an anchor block $`S_w`$ of mutually overlapping intervals, set
$`v_w=(w_x\mathbf1_{x\in S_w})_x`$ on the final set. Its entire off-diagonal
contribution $`-w_xw_z`$ is canceled by adding $`v_wv_w^{\mathsf T}`$.
Thus add this rank-one matrix for each such anchor block to $`K`$
restricted to the final set, forming $`Y`$. Its rank is at most
$`m+1+|A_y|\le2m+1`$. Its new diagonal lies between 1 and 3:
each letter belongs to at most two anchor blocks, and $`w_x^2\le1`$.

## 4. Control the non-anchor words and conclude

Fix a non-anchor word $`w`$ and a point of that word. Let $`X`$ be the
letters with intervals containing that point. All these intervals
overlap, so the sets $`A_x\setminus\{w\}`$, $`x\in X`$, are pairwise
disjoint. The anchor letter $`y`$ is absent from $`w`$, and must meet
every $`x\in X`$ in another word. For all but at most two of them the
support intersection has size two:

- At most one interval containing the point can be a singleton, because
  occurrences of different letters have different positions.
- All the other $`x`$ have home $`w`$. If their support intersects that
  of $`y`$ only once, then that common word must be the home of $`y`$;
  otherwise neither letter is repeated there, and both orders cannot
  occur there. At most one $`x\in X`$ can use that word, by the pairwise
  disjointness of $`A_x\setminus\{w\}`$.

It follows that $`2|X|-2\le |A_y|=:r_y`$. Charge each overlap pair in
$`w`$ to its later left endpoint. At the endpoint for $`x`$, the sum
of the squared entries charged there is at most

```math
w_x^2\frac{r_y/2+1}{r_y-2}\le \frac{5}{2}\,w_x^2,
```

because $`r_z\ge r_y\ge3`$ for every other retained letter $`z`$.
Summing over the $`r_x`$ words containing $`x`$ costs at most $`15/2`$
per letter, since $`r_xw_x^2=r_x/(r_x-2)\le3`$. With the symmetric
entries included, the squared Frobenius norm from all non-anchor
overlap pairs is thus at most $`15t`$.

The positive semidefinite red/blue contributions and non-anchor
contributions have disjoint off-diagonal supports, by uniqueness of the
word to which an overlap pair is charged. The diagonal contributes at
most $`9t`$. Hence $`\|Y\|_F^2\le 9t+t+t+15t=26t`$, and
$`\mathrm{tr}Y\ge t`$. Cauchy–Schwarz on the nonzero real eigenvalues
gives $`t^2\le\mathrm{rank}(Y)\|Y\|_F^2\le(2m+1)26t`$.
Consequently $`q\le 8t+1\le 208(2m+1)+1`$. Adding at most $`m`$
letters of support size two and using $`m\ge3`$ yields $`p\le500m`$.

## Prior work and what is new

- [Huynh's MathOverflow answer](https://mathoverflow.net/a/511061) (7 May 2026)
  proves $`|A_x\cap A_y|\in\{1,2\}`$, that the supports $`A_x`$ are distinct
  (his Claim 1; §1 proves it by a different length count), and
  $`m=\Omega(\sqrt p)`$ via the Frankl–Wilson bound. An edit of that answer
  made on 11 Dec 2026 (after this collection's public release; a later
  record) adds $`m=\Omega(p^{2/3})`$; this is weaker than the linear bound here.
- [martin's answer](https://mathoverflow.net/a/511059) gives $`p`$ words for
  $`p\ge3`$ (stated for $`p\ge4`$), and
  [Chow's answer](https://mathoverflow.net/a/511112) (8 May 2026) gives $`p-1`$
  words for $`p\ge5`$; Peter Taylor's comments on the question give the exact
  minima for $`p\le5`$ by exhaustive search.
- The matrix $`K`$, the interval decomposition and the rank–Frobenius
  (Cauchy–Schwarz) argument of §§2–4 are not taken from a located source.
  Targeted searches (MathOverflow thread including all answers and comments,
  arXiv, Zenodo, web) did not locate a linear lower bound; this writeup adds
  $`m\ge p/500`$ and hence the order $`\Theta(p)`$. The exact minimum asked in
  the question is not solved.

No computation is used; the argument is a pure proof.
