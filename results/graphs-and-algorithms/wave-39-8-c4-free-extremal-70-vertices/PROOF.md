> **ID:** `Wave 39.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [TheoremDB P4426](https://theoremdb.org/statements/P4426/)
> **Verification Status:** ✅ Lean 4 proves the exact extremal number. A single degree-eight cut excludes 302 edges, and the kernel checks a 70-vertex, 301-edge witness. [Lean theorem](../../../formalization/KiwiLean/Wave39_8Exact.lean) · [Replay](../../../formalization/replays/check-wave39-8.sh).
> **Scope & Prior-Work Credit:** Credits classical lower construction; retained contribution is the exact n=70 upper certificate (distinct from bipartite Zarankiewicz).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-39-8.md)

---

# The exact C₄-free extremal number on 70 vertices is 301

**Statement (added in verification).** $`\mathrm{ex}(n,C_4)`$ is the maximum number of edges of a finite simple graph on $`n`$ vertices with no (not necessarily induced) 4-cycle; equivalently, no two distinct vertices have two common neighbours. [TheoremDB P4426](https://theoremdb.org/statements/P4426/) asks: "Determine $`\mathrm{ex}(70,C_4)`$, the maximum number of edges in a finite simple graph on 70 vertices containing no cycle of length four" (status *open*, no references recorded, page read 2026-12-10). The claim is $`\mathrm{ex}(70,C_4)=301`$. Throughout, $`n=70`$, $`d(v)`$ is the degree of $`v`$, $`N(v)`$ its neighbourhood, and $`[P]`$ is 1 if $`P`$ holds and 0 otherwise. The original upper-bound proof enumerates degree multisets. The kernel-checked proof below uses one of its degree cuts.

**Theorem.** A simple C₄-free graph on 70 vertices has at most **301 edges**, and this is attainable. This answers [TheoremDB P4426](https://theoremdb.org/statements/turan-number-ex-70-c4-exact/).

The upper bound is a reproducible finite degree-profile certificate. It never searches over labeled graphs. Its ingredients are degree parity, local neighbor degree budgets, and both sides of each degree cut. The lower bound is a standard truncated polarity construction.

## A graph with 301 edges

Take projective points of F₈³, joining distinct points when their dot product is zero. The nondegenerate form makes two different points have distinct perpendicular lines, so they have at most one common neighbor. There are 73 projective points. The nine absolute points lie on the line x+y+z=0 and have degree 8 (their own point is excluded); the other points have degree 9. Thus there are (9·8+64·9)/2=324 edges.

Delete (1,1,1), (1,0,1), (1,1,0). The first has degree 9 and is adjacent to both others. The latter two have degree 8 and are not adjacent, as checked by their dot product. Exactly 9+8+8−2=23 edges disappear, leaving 301. Field arithmetic and the result are also checked directly in the replay.

## Local inequalities

Suppose a graph with 302 edges exists; deleting edges shows that it suffices to rule out exactly 302. Let d(v) be degrees, n=70. For every v, the sets N(u)\{v}, u∈N(v), are pairwise disjoint, since otherwise v and a second vertex would have two common neighbors. Their union has size Σ_{u∈N(v)}(d(u)−1). If d(v) is odd, at least one of v's neighbors is not in this union. Indeed, the graph induced by N(v) is a matching plus isolates: a vertex with two neighbors there would itself have two common neighbors with v. Hence an odd neighborhood has an isolate. We obtain the local capacity

```math
\sum_{u\in N(v)}(d(u)-1) \le 69 - [d(v)\text{ odd}].
```

Summing gives Σ d(d−1)+number of odd degrees≤4830 (the double sum $`\sum_v\sum_{u\in N(v)}(d(u)-1)`$ counts each u exactly d(u) times). With Σ d=604 and n=70, and $`(d-8)(d-9)=d(d-1)-16d+72`$, so that $`\sum_v(d(v)-8)(d(v)-9)=\sum_v d(v)(d(v)-1)-16\cdot604+72\cdot70=\sum_v d(v)(d(v)-1)-4624`$, this says

```math
\sum_v (d(v)-8)(d(v)-9) + \#\{v : d(v)\text{ odd}\} \le 206.
```

The cost (d−8)(d−9) is nonnegative, so any d other than 8 and 9 with nonzero count can be enumerated with a bounded budget. The counts at 8 and 9 are then determined by the two linear equalities. This enumerates all necessary degree profiles with no heuristic pruning.

For two inexpensive preliminary tests put f(u)=9−d(u). The local capacity implies Σ_{u∈N(v)}f(u)≥8d(v)−69+[d(v) odd]. For all vertices of degree at least nine sum that lower bound and compare to Σ_{d(u)≤8} d(u)(9−d(u)), obtained by dropping negative terms and overcounting every positive neighbor contribution at most d(u) times. For v of degree at least ten use the additional upper bound Σ_{u∈N(v)}f(u)≤d(v)+Σ_{u∈N(v),d(u)≤7}(8−d(u)); sum again to get the second preliminary test. Both are necessary.

## Degree cuts and two-neighbor budgets

For a degree threshold a let L be the vertices with d≤a. Let H be a disjoint upper threshold group, possibly the full complement of L. Write D_H=Σ_{v∈H} d(v), D_L similarly, and e=e(H,L). With all other vertices of degree at least a+1, the local capacity gives

```math
e \ge a D_H - 69|H| + \#\{v\in H : d(v)\text{ odd}\} - \sum_{u\in L} d(u)(a-d(u)).
```

To see this, lower-bound Σ_{u∈N(v)}d(u) by (a+1)d(v)−|N(v)∩L|−Σ_{u∈N(v)∩L}(a−d(u)), then sum over H. The lower bound can be replaced by zero if negative.

For integers t>0,x≥0 let B(t,x) be the smallest possible sum of binomial(x_i,2) over t nonnegative integers of sum x. Balancing repeated entries differing by at least two proves that, for x=tq+r with 0≤r<t, B(t,x)=t·binomial(q,2)+rq. It is nondecreasing in x. For an upper/lower threshold pair, the inequalities

```math
B(|H|,e) \le \binom{|L|}{2},\qquad B(|L|,e) \le \binom{|H|}{2}
```

are necessary, because no pair has two common neighbors. It suffices to check them at the lower bound for e, and also that this lower bound does not exceed min(D_H,D_L).

When L,H partition the vertices, check whether *any* integer e in the resulting range can satisfy both stronger inequalities:

```math
\begin{aligned} B(|H|,D_H-e)+B(|L|,e) &\le \binom{|H|}{2},\\ B(|L|,D_L-e)+B(|H|,e) &\le \binom{|L|}{2}. \end{aligned}
```

These count pairs internal to H and internal to L, respectively, whose common neighbor is anywhere in the graph. The available range also uses e≡D_H (mod 2), e≤|H||L|, and the requirement that the internal degree totals cannot exceed twice the corresponding numbers of pairs. These are all necessary, so a failed threshold excludes the profile.

*Thresholds actually tested (made explicit in verification; read off the C++ source).* Disjoint groups: $`L=\{v:d(v)\le a\}`$ and $`H=\{v:d(v)\ge j\}`$ for $`1\le a\le14`$ and $`\max(a+1,\lfloor69/a\rfloor+1)\le j\le16`$, skipping pairs with $`L`$ or $`H`$ empty; the profile is rejected if the lower bound $`e_0=\max(0,\ aD_H-69|H|+\#\{v\in H:d(v)\text{ odd}\}-\sum_{u\in L}d(u)(a-d(u)))`$ exceeds $`\min(D_H,D_L)`$ or violates either balanced pair bound. Complementary cuts: $`L=\{v:d(v)\le a\}`$, $`H=V\setminus L`$ for $`1\le a\le15`$ (both nonempty); the profile is rejected if no integer $`e`$ with $`\max(e_0,\ D_L-2\binom{|L|}2,\ D_H-2\binom{|H|}2)\le e\le\min(D_H,D_L,|H||L|)`$ and $`e\equiv D_H\pmod 2`$ satisfies both displayed pair-count inequalities. Testing only a subset of thresholds is legitimate because each test is a necessary condition; an independent re-implementation that tests *every* threshold pair $`0\le a<j\le69`$ and every complementary cut $`0\le a\le68`$ also leaves 0 profiles (see Reproducibility).

The standalone C++ replay uses the displayed finite tests, giving the following successively surviving profile counts:

```text
parity and degree budget         19,515,506
first neighbor-budget test      12,660,670
second neighbor-budget test      3,426,307
disjoint degree-group tests          8,151
complementary degree-cut tests           0
```

> **Why the enumeration is exhaustive.** It is enough to exclude exactly 302 edges, since deleting edges preserves $`C_4`$-freeness. For each degree $`d\ne 8,9`$, assign its multiplicity using the nonnegative defect budget $`206`$, with cost $`(d-8)(d-9)>0`$ per occurrence. Degrees whose unit cost exceeds $`206`$ cannot occur. Let $`a`$ be the number of vertices assigned so far and $`b`$ their total degree. The only possible multiplicities of degrees 9 and 8 are $`z=604-b-8(70-a)`$ and $`70-a-z`$, respectively. Reject if either is negative or the total number of odd degrees exceeds the remaining budget. This enumerates each profile satisfying the necessary defect and degree-sum bounds exactly once.
>
> At each tested cut, an actual graph realizes an integer cross-edge count $`e`$ satisfying the displayed bounds. In particular both internal degree totals are even, since $`D_H+D_L=604`$ and $`e\equiv D_H\pmod 2`$. The two balanced pair-count bounds apply because a pair of vertices can have at most one common neighbor in the entire graph, not merely on one side of the cut. For disjoint thresholds the bounds may be checked at the lower bound on $`e`$ because $`B(t,e)`$ is nondecreasing. The verifier uses only the explicitly tested thresholds; testing every threshold is unnecessary because every tested condition is necessary. A zero survivor count therefore rules out **graphs**, not just one search heuristic.
>
> The Python replay verifies attainability independently of the upper bound. The C++ replay uses integer arithmetic and enumerates multiplicities, not labeled graphs.

The parity refinement in the defect bound is sound: the edges induced on $`N(v)`$ form a matching plus isolates; an odd neighborhood accordingly contributes at least one unused position among the $`69`$ possible endpoints of the disjoint length-two extensions from $`v`$. In the second preliminary filter, $`9-d(u)\le 1+\max\{0,8-d(u)\}`$ also holds when $`d(u)\ge 9`$; subtracting the first term's total gives the code's $`7d(v)-69+[d(v)\text{ odd}]`$. These justify the two possibly easy-to-misread pruning steps.

Thus every degree profile at 302 edges is impossible. No MILP, floating calculation or unproved structural assumption is used.

## Kernel-checked single-cut proof

Suppose a four-cycle-free graph on 70 vertices has 302 edges. Let the low side
consist of the vertices of degree at most eight. Write $l$ for its size,
$h=70-l$ for the high-side size, $D$ for the high-side degree sum, and $e$
for the number of crossing edges. Both sides are nonempty by the degree sum
604. We have $D\ge604-8l$ and $e\le\min(D,8l)$.

For low vertices set $s_v=8-d(v)$, and let $S=\sum s_v$ and $Q=\sum s_v^2$.
Then $D=604-8l+S$. The cut-demand bound below, specialized to threshold eight,
gives $e\ge2+5l+Q+o$, where $o$ counts the odd-degree high vertices.
Every high vertex has oddness indicator at least $10-d(v)$, with equality at
degrees nine and ten. Thus $o\ge10h-D=96-2l-S$. Since $Q\ge S$,
we obtain $e\ge98+3l$ and hence $l\ge20$.

Count ordered pairs of distinct high vertices with a common neighbor.
Their number is at most $h(h-1)$. For a group of $t$ potential common
neighbors with a total of $x$ incident edges from high vertices, its contribution
is at least $2qx-tq(q+1)$ for every integer $q$, by summing
$(z-q)(z-q-1)\ge0$ over its individual incidence counts $z$.
Use this inequality on the high group with $x=D-e$ and on the low group
with $x=e$. The following lower bounds for their combined contribution
minus $h(h-1)$ use $D\ge604-8l$ and $e\ge98+3l$.

| Low-side size | High and low choices of $q$ | Lower bound for excess |
|---|---|---|
| $20\le l\le25$ | 5 and 7 | $(l-20)(25-l)+2$ |
| $26\le l\le38$ | 4 and 6 | $(l-26)(39-l)+8$ |
| $39\le l$ | 0 and 5 | $980-h(h-1)\ge50$, since $h\le31$ |

Each row contradicts the pair budget. Deleting edges reduces any putative
larger example to 302 edges while preserving four-cycle-freeness. For the
matching lower bound, Lean checks the 70 adjacency rows of the truncated
polarity graph, including symmetry, zero diagonal, pairwise common-neighbor
counts at most one, and degree sum 602.

## Prior work and what is new

The standard second-neighborhood bound $`\sum_v\binom{d(v)}2\le\binom n2`$ alone gives at most 308 at this order (308 edges: degrees $`9^{56}8^{14}`$ give $`2408\le2415`$; 309 edges force $`\ge2424>2415`$).

- **Lower bound.** The orthogonal polarity (Erdős–Rényi–Sós 1966; Brown 1966) graph $`ER_q`$ on $`q^2+q+1`$ points with $`\tfrac12q(q+1)^2`$ edges; deleting vertices from it to get good lower bounds at $`n=q^2+q+1-k`$ is the classical method (e.g. Abreu–Balbuena–Labbate, *Des. Codes Cryptogr.* 55 (2010); see also Tait–Timmons, arXiv:1309.6350 and arXiv:1502.02722). For $`q=8`$, 301 is the best possible over all 3-vertex deletions of $`ER_8`$ (checked exhaustively in verification); no claim is made that it is new as a construction.
- **Neighbouring exact values.** Füredi (*J. Combin. Theory Ser. B* 68 (1996) 1–6, for $`q\ge14`$; earlier *JCTB* 34 (1983) 187–190 for even $`q`$, giving equality when $`q`$ is a power of two) gives $`\mathrm{ex}(q^2+q+1,C_4)=\tfrac12q(q+1)^2`$; for $`q=8`$ this is $`\mathrm{ex}(73,C_4)=324`$. Firke–Kosek–Nash–Williford (*JCTB* 103 (2013) 327–336, arXiv:1201.4912, Theorem 1) give $`\mathrm{ex}(q^2+q,C_4)\le\tfrac12q(q+1)^2-q`$ for every even $`q`$, so $`\mathrm{ex}(72,C_4)=316`$. Neither implies anything sharper than the trivial $`\mathrm{ex}(70,C_4)\le316`$. Their proofs use the same kind of degree / codegree counting as the certificate here; the method is classical, the specific finite certificate is new.
- **Computed tables.** Exact values are known for $`n\le31`$ (Clapham–Flockhart–Sheehan, *J. Graph Theory* 13 (1989) 29–47; Yang Yuansheng–Rowlinson, *Utilitas Math.* 41 (1992) 204–210) and, by B. McKay's computations, for $`n\le40`$ ([OEIS A006855](https://oeis.org/A006855), [McKay's extremal-graph tables](https://users.cecs.anu.edu.au/~bdm/data/extremal.html), which list only conjectural lower bounds for $`41\le n\le49`$ and nothing beyond). No table or paper found gives $`\mathrm{ex}(70,C_4)`$; TheoremDB lists P4426 as open with no references.

What this writeup adds: the matching upper bound $`\mathrm{ex}(70,C_4)\le301`$, via a finite degree-profile certificate whose ingredients (local capacity with the odd-neighbourhood refinement, neighbour-budget sums, and cut/pair-count bounds) are each proved above. This is a fixed-order exact answer and does not settle any general polarity-stability question (e.g. Lazebnik's question on $`q^2+q`$ quoted in FKNW). Searches run: OEIS A006855; McKay's tables; web/arXiv searches for "ex(70, C4)", "C4-free 70 vertices 301 edges", "q^2+q+1-k" exact Turán numbers for $`C_4`$; TheoremDB page. This is a negative search result, not a priority certificate.

## Reproducible replay & verification record

**Role of the computation.** The degree-profile enumeration (`c4free70_degree_certificate.cpp`) is **THEOREM-CRITICAL**: the upper bound is exactly the statement that it leaves 0 profiles. The witness scripts are THEOREM-CRITICAL for the lower bound (which is also checkable by hand from the description above). Verification campaign additions (see [`checks/REPLAY.md`](checks/REPLAY.md)): an independent re-implementation of the certificate written from the mathematics above (`independent_degree_certificate.cpp`, which reproduces the bundled stage counts exactly and also gives 0 survivors when *every* threshold is tested), a SANITY-ONLY run of the same necessary conditions for $`10\le n\le40`$ showing they never exclude the known value $`\mathrm{ex}(n,C_4)`$ from OEIS A006855, and an independent rebuild of the witness over a different model of $`\mathrm{GF}(8)`$ (`bash checks/replay_independent.sh`, about 3 minutes).

From the repository root:

```bash
d=results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices
bash "$d/checks/replay_c4free70.sh"
```

(Or `bash checks/replay_c4free70.sh` from this entry directory.) The shell script compiles the bundled C++17 source, performs the entire upper enumeration, diffs the exact log, then runs the independent $`\mathrm{GF}(8)`$ witness. A run of the Python witness alone is **not** a replay of the upper bound. No packages beyond a C++17 compiler, Bash, and Python 3 are needed.

**Observed fresh run (2026-12-09 correctness pass):** Linux x86_64, GCC 14.2.0, Python 3.12.16; exit 0, 8.78 s including compilation (byte-matched copy of the four bundled `checks/` files):

```text
302 edges: 19515506 12660670 3426307 8151 0
70 vertices, 301 edges, every pair has at most one common neighbor
```

SHA-256 of the four bundled inputs in `checks/` (LF line endings preserved via `.gitattributes`):

```text
dff5a4faa8eafad569b276eeeded75e88540ce6da5ba258da6f7e8a61da53210  c4free70_degree_certificate.cpp
23008ccbb3240b80ccc5ed343c9a253c2220a6370d6b577cbd574554d83f0a63  c4free70_degree_certificate.log
ecb6eea71db0f2dcdf7ac30b76c74aa9ce099b2e5be9828fecfc888176516343  c4free70_polarity_witness.py
6d379b05ef98426c9aaf6607570c360d422e2edf2da6fa4c70c89e6b24d13027  replay_c4free70.sh
```

**Positive control:** Compiling the same source and invoking the executable with `301` gave the successive counts `80,177,697 → 51,874,611 → 15,655,486 → 80,853 → 33` (surviving *profiles*, not 33 graphs). Independently, the Python witness has degree multiplicities $`n_7=7, n_8=14, n_9=49`$; a direct call to the C++ filter on that exact profile accepted it, confirming the exclusion at 302 is not a blanket rejection of the extremal example.
