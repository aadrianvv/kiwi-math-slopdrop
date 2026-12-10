# Generating the symmetric group by three prefix reversals: the first diagonal

**Theorem.** For $`2\le k<m<n`$ and $`m+k=n+1`$, put $`a=n-m=k-1`$.
Then $`\langle r_n,r_m,r_k\rangle=S_n`$ if and only if

```math
\gcd(a,n-1)=1 \qquad\text{and}\qquad
\{n,m,k\}\cap \{j:j\bmod4\in\{2,3\}\}\ne\varnothing.
```

If the gcd is 1 and all generators are even, the group is $`A_n`$.
In particular for $`a=3`$ and $`n\ge8`$, generation holds exactly when
$`n\not\equiv1\pmod3`$ and $`n\not\equiv0\pmod4`$.
The result classifies a whole diagonal, not all triples.

## The single-overlap criterion

Use positions $`0,\ldots,n-1`$, let $`p=r_nr_m`$ and $`a=n-m`$.
Direct composition gives $`p(x)=x+a`$ for $`x<m`$ and
$`p(x)=n-1-x`$ otherwise. With $`a=n-m`$ but now for any $`k<m`$,
conjugating $`r_k`$ by nonwrapping powers of $`p`$ gives the length-$`k`$
interval reversal starting at any position in

```math
\{ta:0\le ta\le n-k\}\ \cup\
\{n-k-ta:0\le ta\le n-k\}.
```

In the second family first use $`r_n`$ to map the prefix to the suffix
and then use backward powers of $`p`$. If two starts $`u,v`$ in this set
have $`v-u=k-1`$, the two intervals overlap at their common endpoint
$`v`$. The commutator is one 3-cycle on $`\{u,v,v+k-1\}`$: all disjoint
transpositions cancel, and the two transpositions through $`v`$ give the
cycle. This is a sufficient certificate that the group contains a 3-cycle.

For any 3-cycle found this way, take the orbit of its support as a
3-uniform hypergraph on the $`n`$ positions. Each connected component of
size at least 3 supports its full alternating group inside the original
group. Indeed, a 3-cycle meeting a set $`X`$ already supporting $`A_X`$
in two vertices extends to $`A_{X+v}`$: conjugate by $`A_X`$, transitive
on unordered pairs, and take inverses to generate every 3-cycle.
When a new 3-cycle meets $`X`$ in one vertex $`x`$, conjugating it by an
element of $`A_X`$ moving $`x`$ to another point gives two cycles sharing
the outside pair. They first generate $`A_4`$ on their union by the
two-vertex argument, and then one can attach both outside vertices to
$`X`$ using cycles with two vertices in $`X`$. Induction over the edges
of a connected component proves the assertion. If the hypergraph is
disconnected it is invariant under the group and has edges, so the group
cannot equal $`S_n`$, whose action on triples is transitive. If connected,
the group contains $`A_n`$, and it equals $`S_n`$ exactly when some
generator is odd. This is an exact test on every triple admitting the
single-overlap certificate. The component partition is the least
generator-invariant equivalence relation identifying two vertices of the
seed, since its 3-cycle sends that pair around the other pairs.
Use a disjoint-set structure, initially joining the chosen pair.
Put every successful union's original endpoint pair on a queue. When
popping a pair, try joining the images of both endpoints under each of
the three generators. There are at most $`n-1`$ successful unions. At
termination the image of every forest edge used to build the partition
joins vertices already in the same component, so the equivalence
relation is invariant. Every union is forced by invariance; thus the
algorithm gives the least such relation. It runs in $`O(n\alpha(n))`$
time with union by rank and path compression, and $`O(n)`$ space.
Finding the start pair takes $`O(n)`$ by a table of admissible starts.

## Proof on $`m+k=n+1`$

Here $`k=a+1`$ and $`n\ge2a+2`$. The start positions 0 and $`a`$
give the hyperedge $`\{0,a,2a\}=\{0,p(0),p^2(0)\}`$.
Its successive images by $`p`$ connect the entire $`p`$-orbit of 0
inside a single component $`C`$, so $`pC=C`$. This orbit contains every
multiple of $`a`$ below $`n`$ by stepping up by $`a`$; at the last
multiple $`ta`$, $`p(ta)=n-1-ta=r_n(ta)`$ because $`ta\ge m`$. Thus $`r_n C`$ intersects $`C`$, so the
two components are equal. Also $`r_k(2a)=2a`$, so $`r_k C=C`$.
This makes $`C`$ invariant under all three generators, as
$`r_m=r_np`$. Conversely, the orbit of 0 contains $`C`$: along an edge, its
conjugate 3-cycle moves any vertex to the other vertices.
Consequently $`C`$ is exactly the orbit of 0.

Each intersection of $`C`$ with a residue modulo $`a`$ includes that
whole residue, because powers of $`p`$ connect consecutive members
regardless of what happens at the last one. On residues $`r_n`$ induces
$`r\mapsto n-1-r`$; $`r_k`$, applied to the least representative $`r`$,
enables $`r\mapsto-r`$. Therefore the residues in $`C`$ contain all
multiples of $`n-1`$ modulo $`a`$. Conversely every generator preserves
divisibility by $`d=\gcd(a,n-1)`$: the reflection constants of
$`r_n,r_m,r_k`$ are $`n-1,m-1,a`$, all divisible by $`d`$.
Thus the orbit is all positions exactly when $`d=1`$.
Finally $`r_j`$ is odd exactly when $`j\equiv2,3\pmod4`$.

## Literature and scope

[Blanco–Golubyatnikov–Konstantinova–Maslova–Nikiforov (2025 preprint,
2026 publication)](https://arxiv.org/abs/2511.16959)
classify the families containing $`r_2,r_3,r_{n-2},r_{n-1}`$, and use
explicit 3-cycles as part of their argument with $`r_{n-1}`$.
[Lei–Zhao–Zhu–Wu (2026)](https://arxiv.org/abs/2610.30892) prove two shift
theorems and parity-sensitive exclusion regions; these are not counted
as contributions here. The exact diagonal criterion and interval-overlap
test did not turn up in targeted literature and registry searches.
The formalized gcd-of-differences obstruction
([AFTD](https://rainwangphy.github.io/aftd-platform/d/prefixReversal/))
reduces on this diagonal to the stated gcd necessity; the contribution
is sufficiency there and the orbit test above, not the obstruction
by itself. The full classification and the source's row-size conjecture
remain beyond this draft. The triple-count asymptotics conjecture is
[already contradicted](https://the-omega-institute.github.io/trureturing-mdbook/Problems/prefix-reversal-triple-count.html).

Replay: Checks/replay_pancake_overlap.py compares the exact criterion
with independent permutation group order and checks each commutator.

## Companion: exact point-orbit count on the entire region $`m+k\ge n`$

For $`k\ge a=n-m`$, put $`d=\gcd(n-m,n-k)`$. Point orbits are indexed
by the orbits of the involution $`r\mapsto n-1-r`$ on residues modulo
$`d`$. In particular there are

```math
\tfrac12\bigl(d+\#\{r\bmod d:2r\equiv n-1\bmod d\}\bigr)
```

point orbits. The action is transitive exactly if $`d=1`$, or $`d=2`$
and $`n`$ is even. This is a transitivity result, not a generation
criterion off the diagonal.

Indeed every orbit is a union of whole residue classes modulo $`a`$,
since $`p`$ connects consecutive members of each such class. On this
quotient the generator edges are those of the reflections
$`r\mapsto n-1-r`$ and $`r\mapsto k-1-r`$, plus loops: the second is
available on every residue because $`r_k`$ acts on the least
representative $`0\le r<a\le k`$; $`r_m`$ adds no other edges.
The two reflections generate translations by $`n-k`$ modulo $`a`$,
which in turn give all increments divisible by $`d`$, followed by an
optional reflection. The formula results by counting the orbits of
that involution modulo $`d`$. For $`k<a`$, the same residue graph
description applies except that the second reflection is available only
on the residues with representative below $`k`$; the closed count
is not asserted there.
