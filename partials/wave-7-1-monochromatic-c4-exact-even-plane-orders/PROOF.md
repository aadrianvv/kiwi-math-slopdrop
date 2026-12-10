> **ID:** `Wave 7.1` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2020
> **Target / Source:** [Nina Kamčev, Barbados 2020](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_c4_shared_pairs.py`](checks/replay_c4_shared_pairs.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/MONOCHROMATIC-C4-PARITY-REDUCTION.md`](supporting/MONOCHROMATIC-C4-PARITY-REDUCTION.md), [`supporting/MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md`](supporting/MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md), [`supporting/MONOCHROMATIC-C4-SPARSE-COLOR.md`](supporting/MONOCHROMATIC-C4-SPARSE-COLOR.md), [`supporting/MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md`](supporting/MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md), [`supporting/MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md`](supporting/MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md)
> **Scope & Prior-Work Credit:** Credits classical C_4 extremal/projective-plane ingredients; retained scope is the sharp complementary-packing leave asymptotic (Barbados 2020).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-7-1.md)

---

# The exact monochromatic four-cycle packing minimum at even projective-plane orders

## Statement and setup (added in verification)

**Source.** Kamčev, Barbados Graph Theory Workshop 2020 open problems ([problem list](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop)): with $`\eta_{C_4}(G)`$ the maximum number of edge-disjoint copies of $`C_4`$ in $`G`$, "what is the minimum of $`\eta_{C_4}(G)+\eta_{C_4}(G^c)`$ over $`n`$-vertex graphs $`G`$?" No conjectured value is given there.

**Notation.** For a red/blue colouring of $`K_n`$ with red graph $`G`$, the *total leave* is $`\binom n2-4(\eta(G)+\eta(\overline G))`$, the number of edges not covered by a maximum red packing and a maximum blue packing of edge-disjoint monochromatic 4-cycles. $`M(n)`$ is the maximum total leave over all colourings, so the source's minimum equals $`(\binom n2-M(n))/4`$. Every total leave is $`\equiv\binom n2\pmod 4`$. $`o(F)`$ is the number of odd-degree vertices of $`F`$. $`\mathrm{ex}(n,C_4)`$ is the Turán number of $`C_4`$.

**Theorem (scope of this entry).** There is an (ineffective) $`q_0`$ such that for every power of two $`q\ge q_0`$ and $`n=q^2+q+1`$,

```math
M(n)=\frac{q(q+1)^2+q^2}{2},\qquad \min_{G}\bigl(\eta_{C_4}(G)+\eta_{C_4}(\overline G)\bigr)=\frac{q^2(q^2+q-1)}{8}.
```

The ingredients are: (i) the unconditional parity-weighted Turán inequality (1) below, valid for every even $`q\ge4`$; (ii) the reduction of [`supporting/MONOCHROMATIC-C4-PARITY-REDUCTION.md`](supporting/MONOCHROMATIC-C4-PARITY-REDUCTION.md), which holds for sufficiently large even prime powers $`q`$ and in turn uses the three supporting files it cites. The constant $`q_0`$ comes from the $`O(\cdot)`$ and "large $`n`$" steps there (Taylor's decomposition theorem for large $`n`$, the random-orientation lemma, and the asymptotic absorption arguments) and is not computed. The value for any other $`n`$, and for small $`q`$, is not determined.

**Wave 7 #1, proof draft.** For all sufficiently large powers of two q, set n=q²+q+1 and let M(n) be the largest, over red/blue colorings of K_n, of the minimum number of edges left uncovered by monochromatic edge-disjoint four-cycles. Then

```math
M(n)=\frac{q(q+1)^2+q^2}{2}.
```

Equivalently the minimum in [Kamčev's 2020 Barbados question](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop) is $`q^2(q^2+q-1)/8`$ at these orders. This is an exact answer on the stated infinite subsequence; the question for arbitrary n is not answered.

## 1. Parity-weighted Turán theorem

In fact let q≥4 be any even integer and n=q²+q+1. For a C4-free graph F on n vertices let o(F) count its odd-degree vertices. Then

```math
e(F)+\frac{o(F)}2\le B:=\frac{q(q+1)^2+q^2}{2}. \qquad (1)
```

Because n is odd, o(F)=o(complement F), as required by the packing application. For an orthogonal polarity graph equality holds: there are q+1 vertices of degree q and q² of degree q+1.

### Maximum-degree cutoff

Suppose (1) fails. Since o(F)≤n−1, necessarily e(F)≥q(q+1)²/2−q/2+1. We show that its maximum degree D is at most q+2. This is the counting argument of [He–Ma–Yang, Claim 4.1](https://arxiv.org/pdf/1912.00986#page=8); it is included to check the threshold exactly.

Let x have degree D and count pairs outside N(x) that are contained in some common neighborhood. If b(v)=|N(v) minus N(x)| for v≠x, then

```math
\binom{n-D}{2}\ge\sum_{v\ne x}\binom{b(v)}2,\qquad
\sum_{v\ne x} b(v)\ge2e(F)-D-(n-1)\ge(n-1)(q-1)+q^2+2-D.
```

The two inequalities use that distinct vertices share at most one neighbor. For integer b the discrete tangent bound is $`\binom b2\ge\binom{q-1}2+(q-1)(b-(q-1))`$, since the difference is $`(b-(q-1))(b-q)/2\ge0`$. Substituting gives

```math
g(D):=D^2-(2q^2+3)D+2q^3+5q^2-5q+4\ge0.
```

But g(q+3)=−2q+4 and $`g(q^2+q)=-q^4+2q^3+3q^2-8q+4`$ are negative for q≥4; the latter follows from $`-q^2+2q+3\le-5`$. Convexity, and D≤n−1, exclude D≥q+3.

### Parity of missing codegrees

For each v put $`z(v)=q+1-d(v)`$, let S be the even-degree vertices, and put $`w(v)=z(v)+1_S(v)`$. Let a(v) count the vertices other than v with no common neighbor with v. Because distinct pairs have at most one common neighbor,

```math
a(v)=qz(v)+\sum_{u\in N(v)}z(u),\qquad
a(v)\equiv |N(v)\cap S|\pmod 2.
```

Indeed $`a(v)=n-1-\sum_{u\in N(v)}(d(u)-1)`$, and n−1 is even. Therefore

```math
p(v):=a(v)+|N(v)\cap S|=qz(v)+\sum_{u\in N(v)}w(u) \qquad (2)
```

is an even nonnegative integer. If d(v)=q+1, the subgraph induced by N(v) has maximum degree one (otherwise there is a C4 through v), so its odd order leaves an isolated vertex u. That u has no common neighbor with v, hence a(v)≥1 and p(v)≥2.

Let L, A, and H be the vertices with d≤q, d=q+1, and d=q+2, respectively. Their sizes sum to n. The weight w vanishes on A and H: on H the raw deficiency −1 is exactly offset by the even-degree indicator. On L, z≥1 and w≥2. Write W=∑w. If (1) fails then, by $`2e(F)+o(F)=(q+2)n-W`$, we have W<2(q+1); W is even so W≤2q. (Verification details: $`d(v)+[d(v)\text{ odd}]=d(v)+1-1_S(v)=q+2-w(v)`$, summed over v, gives the identity, and $`2B=(q+2)n-2(q+1)`$. Each $`w(v)`$ is even because $`1_S(v)\equiv d(v)+1`$ and so $`w(v)\equiv q+1-d(v)+d(v)+1=q+2\equiv0\pmod 2`$ for even q; in particular $`w\ge z\ge1`$ on L forces $`w\ge2`$ there.) Sum (2) over A∪H, using d_{A∪H}(u)≤d(u):

```math
2|A|\le -q|H|+\sum_{u\in L}w(u)d_{A\cup H}(u)
\le -q|H|+(q+1)W-\sum_{u\in L}z(u)w(u).
```

Since z(u)w(u)≥2 on L, rearranging gives

```math
2n\le(q+1)W-(q-2)|H|\le2q(q+1)=2n-2,
```

a contradiction. This proves (1). (Spelled out: the previous display and $`\sum_{u\in L}z(u)w(u)\ge2|L|`$ give $`2|A|+2|L|\le(q+1)W-q|H|`$; add $`2|H|`$ to both sides and use $`|L|+|A|+|H|=n`$, $`q\ge2`$ and $`W\le2q`$.)

## 2. Recover the exact packing minimum

The previous draft MONOCHROMATIC-C4-PARITY-REDUCTION.md reduces M(n), for sufficiently large even prime powers q, to the maximum of e(F)+o(complement F)/2 over C4-free F, rounded up to the congruence class of binom(n,2) modulo four. Its key inputs are the packing exchange and dense-core repair, the one-point-deleted Turán theorem of [Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912), and the [dense C4 decomposition theorem of Taylor](https://arxiv.org/abs/1607.06315). The parity-weighted theorem above evaluates that maximum as B: the matching witness is the C4-free orthogonal polarity graph over the even field. When q is divisible by 8, both B and binom(n,2) are multiples of four, so no rounding is necessary. Finally, subtract B from binom(n,2) and divide by four to obtain the claimed packing count.

*Verification notes on §2.* (a) $`\binom n2-B=q^2(q^2+q-1)/2`$, and $`q^2+q-1`$ is odd, so $`B\equiv\binom n2\pmod 4`$ exactly when $`4\mid q`$; every power of two $`q\ge4`$ qualifies, so "divisible by 8" is more than needed. (b) The external inputs, with the hypotheses actually needed: Füredi's theorem $`\mathrm{ex}(q^2+q+1,C_4)\le\tfrac12q(q+1)^2`$ for $`q\ge14`$ ([JCTB 68 (1996) 1–6](https://doi.org/10.1006/jctb.1996.0052); for even q already JCTB 34 (1983) 187–190), used to set $`E=\tfrac12q(q+1)^2`$; Firke–Kosek–Nash–Williford, [JCTB 103 (2013) 327–336, Theorem 1](https://arxiv.org/abs/1201.4912): $`\mathrm{ex}(q^2+q,C_4)\le\tfrac12q(q+1)^2-q`$ for **every even** q (only this upper bound is used); Taylor, [arXiv:1607.06315](https://arxiv.org/abs/1607.06315) (J. Graph Theory 2019): every sufficiently large graph G with all degrees even, $`4\mid e(G)`$ and $`\delta(G)\ge2|G|/3-1`$ has a $`C_4`$-decomposition — applied in the reduction only to graphs of minimum degree at least $`5|Y|/6`$, resp. $`7n/8-O(1)`$. (c) The reduction also needs that in an extremal colouring one colour class has density $`O(n^{-1/2})`$; this is proved in [`supporting/MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md`](supporting/MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md) from the marked-cycle exchange and the shared-pair packing lemma.

## Prior work and what is new

- **Polarity graph and extremal numbers.** Erdős–Rényi–Sós (1966) and Brown (1966) orthogonal polarity graphs; Füredi (1983, 1996) and Firke–Kosek–Nash–Williford (2013, Theorem 1) as above.
- **Maximum-degree cutoff.** The counting is that of He–Ma–Yang, [arXiv:1912.00986](https://arxiv.org/abs/1912.00986), Claim 4.1 (stated there for their stability setting); re-derived here with the exact threshold $`q\ge4`$.
- **Dense $`C_4`$-decomposition.** Taylor, arXiv:1607.06315 (exact threshold $`2n/3-1`$), building on Barber–Kühn–Lo–Osthus.
- **Missing-codegree identity** $`a(v)=n-1-\sum_{u\in N(v)}(d(u)-1)`$ and the "odd neighbourhood has an isolated vertex" observation are standard in $`C_4`$-free counting (e.g. Füredi 1983/1996, FKNW 2013).

What this writeup adds: the parity-weighted inequality (1) for every even $`q\ge4`$ (equality for orthogonal polarity graphs), the reduction of the packing problem to it (supporting files), and hence the exact value of Kamčev's minimum at all sufficiently large powers of two $`q`$, $`n=q^2+q+1`$, together with the unrestricted second-order asymptotics $`\min(\eta+\bar\eta)=n^2/8-n^{3/2}/8+o(n^{3/2})`$ in [`supporting/MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md`](supporting/MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md). Searches run: the Barbados 2020 problem list; web/arXiv searches for edge-disjoint monochromatic $`C_4`$ packings in 2-coloured $`K_n`$, "monochromatic C4 packing", and for the parity-weighted Turán formulation; no earlier treatment of the $`C_4`$ version of the question was found (the triangle version, n²/12, is the Erdős/Keevash–Sudakov line). This is a negative search result, not a priority certificate.

## Reproducibility

No computation is theorem-critical. [`checks/replay_c4_shared_pairs.py`](checks/replay_c4_shared_pairs.py) (Python 3 standard library, about 10 s) mechanically checks the shared-endpoint-pair packing construction of the supporting lemma on random small instances (SANITY-ONLY). [`checks/check_parity_weighted_algebra.py`](checks/check_parity_weighted_algebra.py) (added in verification, SANITY-ONLY, needs `sympy`) checks the polynomial identities behind $`g(D)`$, the identity $`2B=(q+2)n-2(q+1)`$, the value of $`\binom n2-B`$, negativity of $`g`$ on $`[q+3,q^2+q]`$ for small even q, and the residues modulo 4. Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
