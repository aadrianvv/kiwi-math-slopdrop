> **ID:** `Wave 60.3` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/463479)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits the Feb 2024 MO 463479 heuristics (Bradley's Monte Carlo, Das's inclusion–exclusion answer) and the Lean proof of the square limit exp(-2) (Left to Solve / open-math-agents, `proofs/mo-463479.lean`, merged 4 Dec 2026); retained scope is the uniform rectangular two-term asymptotic and the square -2/s^3 correction.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-60-3.md)

---

# The first correction for a random grid permutation with no preserved adjacency

Bill Bradley's [MathOverflow 463479](https://mathoverflow.net/q/463479) asks for the probability that a uniformly permuted rectangular grid preserves no positively directed edge of either coordinate type. The square leading limit $`e^{-2}`$ is prior, including a public Lean proof. The result here is the **uniform two-term rectangular asymptotic**, with a cancellation after normalizing by the exact expected number of preserved adjacencies.

Let $`N,M\ge 2`$, $`n=NM`$, $`u=1-1/M`$, $`v=1-1/N`$, and $`\mu=n(u^2+v^2)/(n-1)`$ be the exact mean. Then

```math
f(N,M)=e^{-\mu}\left(1+\frac{g(u)+g(v)}{n}+O(n^{-2})\right),
\qquad g(z)=(z-1)(2z-1)(z^2-z+1).
```

The implied constant is absolute and the estimate also allows one dimension fixed. In particular,

```math
f(s,s)=\exp\!\left(-2\frac{s-1}{s+1}\right)
\left(1-\frac{2}{s^3}+O(s^{-4})\right).
```

In the square case the first discrepancy from the exact-mean Poisson approximation is of order $`s^{-3}`$, not $`s^{-2}`$.

## Factorial-moment calculation

Call a source arc and a target arc of the same type a match atom. Each has probability $`1/(n)_2`$, where $`(n)_j=n(n-1)\cdots(n-j+1)`$. Put $`m_H=nu`$, $`m_V=nv`$, $`A=m_H^2+m_V^2`$, $`\lambda=A/n^2`$. Let $`D`$ count ordered pairs of atoms (repetition allowed) whose source arcs intersect or whose target arcs intersect. Let $`W`$ count ordered pairs of distinct compatible atoms whose source arcs intersect: compatibility means their union is the graph of a partial injection, so the target has exactly the same endpoint identifications. There are finitely many oriented wedge types.

If $`X`$ is the number of preserved arcs, for $`k\le L+1`$ with $`L=\lfloor 10\log n/\log\log n\rfloor`$ and sufficiently large $`n`$,

```math
\mathbb{E}\binom{X}{k} =
\frac{A^k-\binom{k}{2} D A^{k-2}}{k!(n)_{2k}}
+
\frac{\binom{k}{2} W A^{k-2}}{k!(n)_{2k-1}}
+O\!\left(\frac{C^k(k+1)^{16}}{k!n^2}\right). \qquad (1)
```

Terms with $`k<2`$ and a factor $`\binom{k}{2}`$ are interpreted as zero.

To prove (1), first count ordered sequences of $`k`$ atoms on disjoint source and target endpoints. Subtract the sum over bad pairs of slots, $`\binom{k}{2}D A^{k-2}`$. The error bound follows by the two-term union bound on the bad slot-pair events under independent uniform atom samples: a fixed atom overlaps in source or target with $`O(n)`$ atoms out of $`A=\Theta(n^2)`$; two distinct pairs of slots are bad with probability $`O(n^{-2})`$, also when they share one slot by conditioning on the middle atom. This gives $`O(k^4 A^k/n^2)`$ in the count. The next case has exactly one wedge component. Choose its two slots and compatible atoms, then fill the other slots independently, removing the $`O(k^2/n)`$ fraction with any collision (including with the fixed wedge). Since $`W=O(n^2)`$, this is again a second-order error after dividing by $`(n)_{2k-1}`$. For each compatible atom set prescribing $`j`$ points the joint probability is exactly $`1/(n)_j`$.

For completeness, histories with more/larger components have a summable second-order bound. A compatible set of $`k`$ atoms gives a graph with $`t`$ connected source components and $`j`$ vertices. Every component has at least two vertices. A single edge has two, a wedge has three, and every larger edge set has at least four, since the grid has no triangles. For a component with $`q\ge 2`$ edges and $`z`$ vertices, $`z-2\ge (q-1)/4`$: the wedge case is direct, and otherwise $`q\le 2z`$ and $`z-2\ge z/2`$. Thus in the remaining cases $`j-2t\ge\max(2,(k-t)/4)`$.

A connected component with $`q`$ edges admits a walk of length at most $`2q`$ visiting all chosen edges (double the edges and take an Euler walk), encoded by its source and target start vertices and an allowed step word. The target walk is determined by the source directions because the matching preserves coordinate type and sign, so there are at most $`n^2 C^q`$ encodings. For $`t`$ components, summing over ordered positive edge count compositions and dividing by $`t!`$ bounds the number by $`\binom{k-1}{t-1}(n^2)^t C^k/t!`$. This is an upper bound because each compatible set admits an encoding in every component order. Since $`(n)_j^{-1}\le 2n^{-j}`$ for $`j\le 2(L+1)`$, put $`h=k-t`$ and use $`\binom{k-1}{h}k!/(k-h)!\le k^{2h}`$. The contribution is at most $`2C^k/(k!n^2)`$ times $`\sum_h k^{2h}n^{-\max(0,h/4-2)}`$. For $`h\le 8`$ this is $`O((k+1)^{16})`$, and beyond $`8`$ it is a geometric tail with ratio at most $`k^2/n^{1/4}<1/2`$. This proves (1).

## Summation and evaluation

Expand $`1/(n)_{2k}=n^{-2k}(1+\binom{2k}{2}/n+O((k+1)^4/n^2))`$, and $`1/(n)_{2k-1}=n^{1-2k}(1+O(k^2/n))`$. The error bounds in (1) sum absolutely to $`O(n^{-2})`$, and Bonferroni brackets the probability of $`X=0`$ by consecutive truncations. The tails of the leading exponential series and the terms polynomial in $`k`$ times $`\lambda^{k-j}/k!`$ are $`o(n^{-2})`$ at this cutoff. Using $`\binom{2k}{2}=2k(k-1)+k`$ gives

```math
f=e^{-\lambda}\left[1+\frac{2\lambda^2-\lambda}{n}
-\frac{D}{2n^4}+\frac{W}{2n^3}+O(n^{-2})\right].
```

Replacing $`e^{-\lambda}`$ by $`e^{-\mu}`$ changes the bracket by $`+\lambda/n`$, since $`\mu=\lambda+\lambda/n+O(n^{-2})`$.

For the source grid let $`I_{ab}`$ count ordered intersecting arc pairs with types $`(a,b)`$, including the repeated-arc pair if the types agree. The numbers are

```math
I_{HH}=n(5u-2),\quad I_{VV}=n(5v-2),\quad
I_{HV}=I_{VH}=4nuv.
```

For $`HH`$ count each repeated arc and each of the two orderings of a horizontal two-step chain; for $`HV`$ count each perpendicular corner, four per cell-square. A source overlap alone yields $`B=\sum I_{ab}m_am_b`$ atom pairs; target overlap gives the same number. Subtracting both-overlap pairs gives $`D=2B-\sum I_{ab}^2`$, whose last term only affects second order.

A directed horizontal chain appears $`n(2u-1)`$ times, a vertical chain $`n(2v-1)`$ times, and each of four perpendicular types $`nuv`$ times. Each matched pair of wedges of identical type has a unique compatible vertex map. Thus $`W/2=n^2((2u-1)^2+(2v-1)^2+4u^2v^2)`$ (the order of the two atoms contributes the factor $`2`$). Substitution cancels all $`u^2v^2`$ terms. The remaining contributions equal $`g(u)+g(v)`$; direct expansion at $`z=1`$ gives $`g(1-1/s)=-1/s+O(s^{-2})`$. No independence assumption on adjacent events is made.

## Prior work and what is new (verification campaign, 2026-12)

The question is Bradley's [MathOverflow 463479](https://mathoverflow.net/q/463479) (4 Feb 2024), which asks to estimate $`f(N,M)`$ and shows Monte Carlo values of $`f(N,N)`$ near $`e^{-2}`$; Das's answer (6 Feb 2024) gives an inclusion–exclusion heuristic for the torus version. The square limit $`f(N,N)\to e^{-2}`$ has a Lean proof in the Left to Solve repository `lefttosolve2/open-math-agents` (`proofs/mo-463479.lean`, pull request 165934, merged 4 Dec 2026; statement `statements/mo-463479.lean`). The method here (Bonferroni truncation of factorial moments with a first-order overlap correction) is the classical one for successions and ménage-type problems. What this file adds: the uniform two-term asymptotic for all rectangular grids with the explicit correction $`(g(u)+g(v))/n`$ relative to the exact-mean Poisson term, and the square-case correction $`-2/s^3`$. No earlier source for these was found (negative search result; queries in the review report).

## Reproducibility

The proof uses no computation. `python3 checks/check_grid_counts.py` (needs sympy; about 4 s) recounts $`I_{ab}`$, $`D`$ and $`W`$ by brute force on the 2×2, 2×5, 3×4, 4×4 and 5×7 grids and compares them with the closed forms above, and checks symbolically that the first-order bracket equals $`g(u)+g(v)`$ (with $`D`$ replaced by $`2B`$, the difference being second order) and the square-case expansions. Expected last lines: `first-order coefficient equals g(u)+g(v)`, `square case 2g(1-1/s)/s^2 = 6/s**4 - 2/s**3 + O(...)`, `mu(s,s) = 2(s-1)/(s+1)`. Computation role: SANITY-ONLY.
