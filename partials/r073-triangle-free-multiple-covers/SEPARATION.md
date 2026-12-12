# A fixed-factor separation of triangle covers from binary codes

Use the notation of the [parity note](PROOF.md) for [Stein's Barbados 2018 problem](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html). For $s=18l-1$ with $l$ any power of two,
$$
 n(s,2s-1)\ge20l=\tfrac{10}{9}(s+1).
$$
By contrast, if each graph is required to be bipartite, the bound is at most $s+1$ for odd $s$. Indeed complete each graph to a cut and encode each vertex by its side bits. The resulting binary code has length $2s-1$ and minimum distance at least $s$. Appending the parity bit gives length $2s$ and minimum distance at least $s+1$. Summing distances over the pairs of $N$ words gives $(s+1)\binom N2\le 2sN^2/4$, proving the claim. The construction thus separates set-coloring Ramsey numbers from codes by a factor bounded away from one at distance just above the zero-rate threshold.

## Construction

Index 20 points by $\mathbb Z/5\times\mathbb Z/4$, grouped by the first coordinate. Use three sign functions below, in order of increasing first coordinate, each group listed in order of increasing second coordinate.
```
-+-- +-+- -+-- -+++ -+++
-+-+ -+-+ -+-+ -+-+ -+-+
-++- +--+ +--+ -++- --++
```
Take the distinct translates of each function, identifying global negatives, as columns of a sign matrix $X$. There are respectively 20, 1 and 10 such columns. For verification, the three contributions to the inner products between row zero and the rows with first coordinates 0,1,2 are
```
20 -4   4 -4     0 0 -4 0     0 0 -4 0
 1 -1   1 -1     1 -1 1 -1    1 -1 1 -1
10  0 -10  0    -2 0  2 0    -2 0  2 0
```
These follow by multiplying signs and summing over translations divided by the stabilizer order up to sign. Translation invariance and negation of the displacement cover all pairs. Thus distinct rows have inner product $-5$ in one group and $-1$ in different groups.

Replace each row $u$ by $l$ copies indexed by $a$. To row $(u,a)$ append the tensor product of row $u$ of a Hadamard matrix of order 36 (use its first 20 rows) with row $a$ of a Hadamard matrix of order $l$ with its all-ones column deleted. The matrices exist by Paley's second construction at prime 17 and Sylvester's construction respectively. The appended segment has length $36(l-1)$. Two rows with distinct old indices have appended inner product zero. Two distinct copies of the same row have appended inner product $-36$, giving total inner product $31-36=-5$ as needed.

The $36l-5$ columns define cuts, covering a pair from one group $18l$ times and a pair from two groups $18l-2$ times. Add the two blow-ups on the five groups of the complementary five-cycles with steps one and two. Both graphs are triangle-free and each between-group pair gains one incidence. This gives multiplicity at least $18l-1$ with $36l-3$ graphs.

## Scope and precedent

[Conlon, Fox, Pham and Zhao, version 2, page 2](https://arxiv.org/pdf/2305.14132v2#page=2) suggest just after Theorem 1.2 that equality might hold in Theorem 1.1 for $s$ sufficiently close to $(1-1/q)r$. The example above shows that equality can fail by a fixed factor for $q=2$ and $s-r/2=1/2$, the smallest possible positive offset. This rules out a two-sided interpretation of their suggestion. Their Theorem 1.2 assumes $s\le r/2$ in the binary case, and the example leaves that side open. The product construction in [Set-coloring Ramsey numbers via codes, Theorem 2.1](https://arxiv.org/abs/2206.11371) provides a related precedent. The present construction uses a mixed collection of binary and five-valued positions. The binary positions carry different prescribed distances depending on the five-valued position.

The three seeds were found by finite integer optimization on cyclic translation orbits. The displayed correlations can be verified without a solver, or by the [Python check](check.py). Run `python3 partials/r073-triangle-free-multiple-covers/check.py` from the repository root with assertions enabled. Prior screening used the same sources as the parity note, including both local collections, with no matching separation located. This is not a guarantee of priority.
