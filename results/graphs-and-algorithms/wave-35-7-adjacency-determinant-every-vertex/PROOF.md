> **ID:** `Wave 35.7` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [MathOverflow 294458](https://mathoverflow.net/q/294458)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared as stronger follow-up] Credits Lampe’s 6-vertex seed for original single-vertex question; retained scope is Heinig’s every-vertex deletion identity and minimal circulant order 26 (minimum among circulants, not all graphs).
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-35-7.md)

---

# A circulant whose nonzero adjacency determinant survives every vertex deletion

**Result.** In the [2018 MathOverflow discussion MO294458](https://mathoverflow.net/questions/294458/does-there-exist-a-nonsingular-graph-for-which-the-determinant-of-its-adjacency),
Noam D. Elkies distinguishes finding a pair $`(G,v)`$ from finding one
graph that works at *every* vertex. The first is already answered in
the thread. The second has a positive answer, even for connected
circulants: take the graph on $`\mathbb Z/26\mathbb Z`$ with edges at
differences $`\pm1,\pm3,\pm5,\pm6,\pm8`$.
Its adjacency determinant and every vertex-deleted adjacency determinant
are all $`-12500`$. More generally tensor powers give infinitely many
connected graph orders with the stronger property. We also answer
Heinig's separate all-orders question for the one-vertex property:
there is a connected example for every order $`n\ge6`$.

## The main witness, with a short exact certificate

Let $`A`$ be the stated adjacency matrix, and let $`c`$ be the symmetric
sequence modulo 26 with $`c_{-i}=c_i`$ and values at indices $`0,\ldots,13`$
given by

```math
(10,\ 3,\ -10,\ -9,\ 4,\ 15,\ 6,\ -9,\ -10,\ -1,\ 6,\ 5,\ -2,\ -5).
```

Direct integer convolution gives

```math
\sum_{s\in\{\pm1,\pm3,\pm5,\pm6,\pm8\}} c_{i-s}
=\begin{cases}10&i=0,\\0&i\ne0.\end{cases}
```

For a compact reproducible check, one needs just the 14 indices
$`0,\ldots,13`$; reflection gives the rest. Equivalently the circulant
matrix $`C_{ij}=c_{i-j}`$ satisfies $`AC=10I`$, so $`A^{-1}=C/10`$
has every diagonal entry 1. The adjugate identity now gives
$`\det A_{\widehat i,\widehat i}=\det A\ne 0`$ for every $`i`$.
The value $`-12500`$ is additional exact arithmetic and is not needed
for the existence proof.

The graph is connected because the difference 1 is allowed, and has
a triangle $`0,3,6`$. The direct (categorical) product of connected
nonbipartite graphs is connected: one can realize both parities of
walk length between arbitrary endpoints using an odd closed walk, and
then extend either parity by pairs of backtracking steps until the
chosen walk lengths agree. Its adjacency matrix is a tensor product,
so its inverse diagonal is also the tensor product of the original
inverse diagonals. Powers of the witness give connected examples on
$`26^k`$ vertices for every $`k\ge1`$.

## The weaker one-vertex property in every order at least 6

Use the already public six-vertex seed: $`K_5`$ on vertices $`1,\ldots,5`$,
together with vertex $`0`$ joined to vertices 1 and 2. At vertex 0 both
determinants are 4. For order 7 use edges

```math
01,\ 04,\ 05,\ 16,\ 24,\ 26,\ 35,\ 36,\ 45,\ 46
```

on $`0,\ldots,6`$; its determinant and vertex-1-deleted determinant
are both $`-4`$, by exact elimination.

At any vertex other than the distinguished vertex attach a new
two-vertex path via one endpoint. The new block $`D=\begin{pmatrix}0&1\\1&0\end{pmatrix}`$
has determinant $`-1`$, and its inverse has zero diagonal entries. The
Schur complement at the old vertices is therefore exactly the old
adjacency matrix, since the connection to the new block uses only
one of its endpoints. This remains true upon deleting the
distinguished old vertex. Both determinants are negated, preserving
their equality and nonzero value, while order increases by two
and connectedness is preserved. The two seeds cover both parities.

## Exact minimum within circulants (not within all graphs)

The accompanying finite certificate ([`checks/check_every_vertex_determinant.py`](checks/check_every_vertex_determinant.py), added in the verification campaign; the original search code was not bundled) checks every ordinary undirected
simple circulant of order at most 26, and shows that 26 is the first
order with the all-vertices property **among circulants**. At order 26,
there are twelve successful distance masks in precisely two multiplier
orbits of size six, represented by $`\{1,3,5,6,8\}`$ and
$`\{3,4,7,8,9\}`$. The characteristic polynomials differ, so the two
orbits represent two nonisomorphic circulant graphs. At a fixed
order $`n`$ every candidate is a subset of the allowable circular
distances $`1,\ldots,\lfloor n/2\rfloor`$. For such a subset let $`f(X)`$
be its symmetric sum of monomials reduced modulo $`X^n-1`$.
Over characteristic zero, the eigenvalues are $`f(\zeta^j)`$ for
an $`n`$th root $`\zeta`$; singular candidates are exactly those with
$`f`$ divisible by some cyclotomic polynomial $`\Phi_d`$, $`d\mid n`$.
The code performs those tests on integer remainders.

For a nonsingular candidate let $`P(t)=\det(tI-A)`$. Transitivity makes
the equal-minor test $`P'(0)+nP(0)=0`$. As a safe rejection test, reduce
modulo three primes $`q\equiv1\bmod n`$, so the circulant still
diagonalizes. If the reduced eigenvalues of $`-A`$ are all nonzero,
the test is $`n+\sum_j1/(-f(\zeta^j))=0`$ in the field. Exactly one
zero eigenvalue makes the derivative nonzero; two or more zeros are
inconclusive. Every surviving mask is then tested with exact
integer determinants. The 26-vertex existence proof does not depend
on the exhaustiveness or on that modular check.

An elementary necessary condition in every graph order is that the
common determinant is even. Otherwise the adjacency matrix is an
invertible alternating matrix over the field of two elements. Its
inverse is alternating as well (write any vector as $`Av`$, and
$`(Av)^TA^{-1}(Av)=v^TAv=0`$), contradicting an inverse diagonal of 1.

**Prior-art boundary.** The question's prior answers include graphs
with a distinguished qualifying vertex, and discuss large searches
for a graph qualifying at every vertex; no such graph was reported
there. Targeted searches by original post ID, vertex number, generator
set, exact determinant, and public proof registries did not locate
a matching all-vertices solution. The stronger quantifier and the
all-orders extension should not be counted as a second answer to the
already solved single-pair existence question. No external post was made.

## Prior work and what is new (verification campaign)

The question is MathOverflow [294458](https://mathoverflow.net/q/294458) (R. Singh, 5 March 2018). N. D. Elkies asked in a comment whether a single graph should work for every deleted vertex; P. Lampe's accepted answer gives the six-vertex pair $`(G,v)`$ used above, and P. Heinig's answer (edited 14 March 2018) determines the two six-vertex examples, states the every-vertex version as an open problem, asks whether the one-vertex property occurs at every order $`n\ge6`$, and reports that about $`10^6`$ random circulants on 11 to 100 vertices gave no every-vertex example, with the expectation that none exists. Ingredients that are standard: the adjugate identity $`\det A_{\widehat i,\widehat i}=\det A\,(A^{-1})_{ii}`$, diagonalization of circulants, and connectivity of the direct product of connected nonbipartite graphs (P. M. Weichsel, *The Kronecker product of graphs*, Proc. Amer. Math. Soc. 13 (1962) 47–52). What this writeup adds: an explicit every-vertex example (a circulant of order 26), the minimality of order 26 among circulants (computer search), infinitely many orders via direct powers, connected one-vertex examples at every order $`n\ge6`$, and the parity obstruction. A search in December 2026 (the MathOverflow thread and its comments, Zenodo, web) found no earlier every-vertex example; the question whether a non-circulant graph of order below 26 has the every-vertex property is not addressed.

## Reproducibility (verification campaign)

`python3 checks/check_every_vertex_determinant.py` (about 1 s; Python with numpy, networkx, sympy) checks the certificate $`AC=10I`$, $`\det A=-12500`$ and all 26 vertex-deleted determinants exactly; searches all circulants of order at most 26 (modular eigenvalue test with three primes $`q\equiv1 \pmod n`$ whose product exceeds the Hadamard bound, so the congruences are decisive, then exact confirmation), finding the property first at order 26 in 12 masks forming two multiplier orbits with different characteristic polynomials; and checks the one-vertex construction for every order 6 to 30. The existence results are pure proofs (computation SANITY-ONLY); the minimality among circulants rests on the search (THEOREM-CRITICAL). Expected last line: `ALL CHECKS PASSED`.
