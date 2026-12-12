> **ID:** `Wave 40.3` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** [Self-posed](https://theoremdb.org/statements/P5822/)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** Self-posed classification of χ(C_n(a,2a,b)) for all n, a, b. Known special cases: the square and cube of a cycle (Prowse–Woodall 2003; Heuberger 2003 for two jumps), every fixed jump set for n ≥ 4bc, i.e. n ≥ 8k here (Barajas–Serra 2009, whose regular-coloring method is used), the jump n/2 (Meszka–Nedela–Rosa 2008), and upper bounds in the non-unit case (Ahmed et al. 2026, Thm 1.1, Ex. 2.3). New: the exact value in the remaining range, with the four 5-chromatic exceptions, in one formula. Part of the proof is a finite computation for 8 ≤ n < 80. *(Added by the verification campaign, 2026-12.)*
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-40-3.md)

---

# Exact chromatic number of every circulant containing an arithmetic pair of jumps

**Theorem.** Consider the simple circulant with jumps ±a, ±2a, ±b, where b is nonzero modulo n and a has order at least 3. (Vertices are $`\mathbb Z_n`$, $`x\sim y`$ iff $`x-y\in\{\pm a,\pm2a,\pm b\}`$; coincident jumps, e.g. $`b\equiv\pm a`$, are allowed and then simply merge.) Divide n,a,b by their common gcd to reduce to a connected graph (the original is the disjoint union of isomorphic copies). Write g=gcd(n,a) and m=n/g in the reduced graph.

* If g≥2, the chromatic number is 3 when 3 divides m, 5 when m=5, and 4 otherwise.
* If g=1, put k=min(r,n−r), where r is the least positive residue of b/a modulo n. For k=1 or 2 the chromatic number is 3 when 3 divides n, 5 when n=5, and 4 otherwise. For k=3 the chromatic number is ceil(n/floor(n/4)). For k≥4 it is 3 if 3 divides n but not k; 5 for (n,k)=(10,4),(13,4),(13,6),(17,6); and 4 otherwise.

This is a self-posed classification, not a resolution of the general three-generator problem. The [TheoremDB instance P5822](https://theoremdb.org/statements/circulant-1291-1-10-20-chromatic-number/) is 4, but is already implied by Barajas–Serra (2009), Theorem 6(iii): sort its jump set as {1,10,20} and note 1291≥4·10·20 and 3 does not divide 1291. Do not count P5822 or other already implied finite instances as new published answers. The candidate contribution is the all-orders formula for the arithmetic pair family, especially the uniform bound and the nonunit case without a size restriction.

## Quarter (or fifth) arc coloring lemma

If t is an integer and the least nonnegative residues of t times every jump lie in [n/q,n−n/q], then c(x)=floor(q(tx mod n)/n) is proper. Two residues with the same color lie in the same half-open interval of length n/q, so their circular distance is strictly less than n/q.

The cycles of the jump a have m vertices. On each, the jumps a and 2a give the square cycle; in any coloring with three colors, each consecutive triple contains every color. Thus colors are periodic with period three and m must be divisible by 3. In particular every graph here requires at least three colors.

## Nonunit pair: g≥2

Here gcd(b,g)=1. Use coset representatives jb, j=0,…,g−1, and write vertices uniquely as jb+ua for u modulo m. For j<g−1 the positive b-edge changes j to j+1 and keeps u. Upon wrap it adds h to u, where h a≡g b mod n. If 3 divides m, choose δ_0,…,δ_(g−1) in {1,2} summing to h modulo 3. This is possible since varying the first two gives all residues. With φ_0=0 and φ_(j+1)−φ_j=δ_j for j<g−1, the coloring u+φ_j modulo 3 works on every cycle and on each b-edge, including the wrap. This proves precisely the claimed three-color regime.

For four colors when m is not divisible by 3 and m≠5, choose an integer s in [m/4,3m/8]. It exists for m=4,6,7 and for every m≥8 since the interval then has length at least 1. Its multiples s and 2s are in [m/4,3m/4]. Since a/g is a unit modulo m, the condition (a/g)t≡s mod m gives one residue class t modulo m, and hence g lifts modulo n. Their b-products are equally spaced modulo n with spacing m≤n/2; the closed arc [n/4,3n/4] must contain one. Both a and 2a then also have admissible product, so the lemma gives four colors. If m=5, the square cycle is a K5. Choose s=1 and q=5 instead: both 1 and 2 lie in [1,4], and the third-jump arc has length 3n/5≥m. This supplies five, hence equality.

## Unit pair: g=1

Multiplication by a^{-1} gives jumps 1,2,k. For three colors the forced period requires n divisible by 3 and k not divisible by 3, which also suffices by x mod 3. For k≤2 the square-cycle result follows from this, the same interval [n/4,3n/8] for n≥4 except n=5, and completeness at n=5. For k=3 the cycle is cubed and has n≥6. Each independent set has size at most floor(n/4) by cyclic gaps. Partition the cycle into floor(n/4) consecutive blocks with lengths differing by at most one; all have length ≥4. Number vertices within each block starting at zero, using that number as color. Repetitions have forward and backward gaps at least four, establishing the formula.

For k≥4 and n≥80 put A=ceil(n/4), B=floor(3n/8). The first two jumps are admissible for every t in [A,B]. For k=4 take t=ceil(5n/16), an integer in [A,B] with 4t−n in [n/4,3n/4]. For k≥5 consider the progression kA,k(A+1),…,kB without reducing modulo n. Its step k is at most n/2, but its span is strictly greater than k(n/8−2)≥n/2. If every term were outside the union of closed intervals [jn+n/4,jn+3n/4], all terms would have to remain in a single complementary open interval of length n/2 (the step cannot cross a closed interval of length n/2). The span rules this out. The lemma supplies four colors uniformly, also when k grows with n.

For 8≤n<80 and 4≤k≤floor(n/2), the finite integer test below finds an admissible multiplier in [A,B] except for the four displayed pairs. For those pairs, the five-color multipliers t are 2,4,3,4 in the stated order. The following independent-set bounds rule out four without a search. In (10,4) a three-set would have cyclic gaps 3,3,4, impossible. In (13,6) a four-set would have gaps 3,3,3,4, with adjacent 3s forming a forbidden gap 6. Double the residues modulo 13 to see (13,6) is isomorphic to (13,4). In (17,6) a five-set would have at least three of its five gaps equal to 3, since the total excess over 15 is only 2. Two of those gaps must be adjacent, again forbidden. Thus the respective independence bounds are 2,3,3,4; four colors would be insufficient.

This test is **theorem-critical**; it is bundled as part 1 of [`checks/check_arithmetic_pair_circulants.py`](checks/check_arithmetic_pair_circulants.py) (see Reproducibility below).

```python
exceptions = {(10,4), (13,4), (13,6), (17,6)}
assert {(n,k) for n in range(8,80) for k in range(4,n//2+1)
        if not any(n <= 4*((k*t)%n) <= 3*n
                   for t in range((n+3)//4,3*n//8+1))} == exceptions
```

## Prior-art boundary

The regular-coloring construction itself is classical; see [Barajas–Serra, 2009, §§2–4](https://doi.org/10.1016/j.disc.2008.04.041). Their Theorem 6 covers fixed three generators for n≥4bc, in this family n≥8k after unit normalization, not the unrestricted n,k region. Their summary of Meszka–Nedela–Rosa gives the separately known additive triples {x,y,x+y}, which includes the cube-cycle case, not general {a,2a,b}. Heuberger’s two-jump formula already gives the square-cycle case. The [2008 paper on 5-valent circulants](https://www.sciencedirect.com/science/article/pii/S0012365X07009776) already treats the special case when n/2 is a jump. [Ahmed et al., arXiv:2607.23841](https://arxiv.org/abs/2607.23841) study indispensable generators. Example 2.3 already gives exactly 4 for C(pq;p,2p,q) with distinct primes p and q, q≥7. Theorem 1.1 overlaps nonunit cases but sometimes only gives an upper bound and requires a normalization with its indispensable jump not dividing the chosen dispensable jump. For example, C(3p;p,2p,1) with prime p≥5 (and more generally any g≥2, m=3, and unit b) is directly covered by our explicit coset coloring; whether a specialized unit-extra-jump theorem also covers special families is separate. The uniform all-order unit-pair part with a unit a and all three generators dispensable does not follow from the indispensable theorem. Exact statement and normalized exceptions were searched along with publicly indexed Lean and agent-proof pages and our own past-wave files; no exact earlier all-orders arithmetic-pair formula was located. This is not a priority guarantee.

## Prior work and what is new

*(Added by the verification campaign, 2026-12.)*

- **Known cases.** For $`k\in\{1,2\}`$ the graph is the square of a cycle and for $`k=3`$ the cube; $`\chi(C_n^p)=\lceil n/\lfloor n/(p+1)\rfloor\rceil`$ is classical (see D. Prowse and D. R. Woodall, *Choosability of powers of circuits*, Graphs Combin. 19 (2003) 137–144), and the two-jump case is covered by C. Heuberger, *On planarity and colorability of circulant graphs*, Discrete Math. 268 (2003) 153–169. For a fixed jump set $`\{a<b<c\}`$ and $`n\ge4bc`$, J. Barajas and O. Serra, *On the chromatic number of circulant graphs*, Discrete Math. 309 (2009) 5687–5696, determine the chromatic number (here: $`n\ge8k`$ after normalizing to $`\{1,2,k\}`$); the arc ("regular") colorings used above are their method. The case where $`n/2`$ is a jump is in M. Meszka, R. Nedela, A. Rosa, *The chromatic number of 5-valent circulants*, Discrete Math. 308 (2008) 6269–6284. For a non-unit arithmetic pair, F. Ahmed et al., *Chromatic numbers of circulants with indispensable generators*, arXiv:2607.23841 (2026), Theorem 1.1, give upper bounds when the extra jump normalizes to a proper divisor of $`n`$, and their Example 2.3 gives $`\chi(C_{pq}(p,2p,q))=4`$.
- **What is new.** The exact value for every $`n,a,b`$, in particular the range $`n<8k`$ for unit pairs (with the four exceptions $`(10,4),(13,4),(13,6),(17,6)`$), and the non-unit case for every extra jump, including unit $`b`$, in one statement. No source giving this classification was found.

## Reproducibility

*(Added by the verification campaign, 2026-12.)* `python3 checks/check_arithmetic_pair_circulants.py` (Python 3, standard library; under 1 s) prints

```
part 1: multiplier test for 8<=n<80 leaves exactly [(10, 4), (13, 4), (13, 6), (17, 6)] ; five-colour multipliers verified
part 2: 1704 triples (n,a,b) with n <= 18 agree with brute-force chromatic numbers
```

Part 1 is the proof's finite test (**theorem-critical**). Part 2 (**sanity-only**) compares the formula with exact chromatic numbers by backtracking for all $`3\le n\le18`$, all $`a`$ of order $`\ge3`$ and all nonzero $`b`$; `python3 checks/check_arithmetic_pair_circulants.py 22` extends this to $`n\le22`$ (3190 triples, about 80 s).
