> **ID:** `Wave 1.5` · **Category:** Partial Theorem
> **Field:** Number theory and additive combinatorics · **Source Year:** 1978
> **Target / Source:** [Wilf’s original problem](https://doi.org/10.1080/00029890.1978.11994639)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/05-wilf-quarter-density-preliminary-proof.md`](supporting/05-wilf-quarter-density-preliminary-proof.md), [`supporting/05-wilf-quartic-independent-audit.md`](supporting/05-wilf-quartic-independent-audit.md), [`supporting/05-wilf-high-type-separation.md`](supporting/05-wilf-high-type-separation.md)
> **Scope & Prior-Work Credit:** Extends Moscariello–Sammartano (2014) and Chatterjee–Mandal–Mohan (2026, Thm 1.3: m ≳ ρ⁴/2 when m/gcd(m,a₂) ≥ ρ) by removing the arithmetic hypothesis, with the larger threshold m ≥ 12ρ⁴; the supporting quarter-density note extends Eliahou (2024 announcement, e ≥ m/4 when m | c) to all conductors for m ≥ 414; ρ ≤ 3 is Eliahou (2020). Svoray (arXiv:2612.15621) bounds all counterexamples by an absolute, astronomically large m, which does not cover the explicit range here.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-1-5.md)

---

# Arithmetic-free quartic threshold for Wilf (draft)

**Setup.** A numerical semigroup is a submonoid $`S\subseteq\mathbb N`$ with finite complement. Its multiplicity is $`m=\min(S\setminus\{0\})`$, its embedding dimension $`e`$ is the number of minimal generators, its conductor $`c`$ is the least integer with $`c+\mathbb N\subseteq S`$, and $`n=|S\cap[0,c)|`$. *Wilf's inequality* is $`e\,n\ge c`$ (Wilf, Amer. Math. Monthly 85 (1978) 562–565, asked whether it always holds; it is open in general).

**Theorem.** For a numerical semigroup of multiplicity m and embedding dimension e, put ρ=ceil(m/e). If ρ≥4 and m≥12ρ⁴, then Wilf's inequality holds. In particular Wilf holds for e≥C m^(3/4) for a sufficiently large absolute constant C (C=5/2 suffices: if ρ≥4 then m^(1/4)/C≥ρ−1≥3ρ/4, so 12ρ⁴≤12(4/3)⁴m/C⁴≤m). Cases ρ≤3, i.e. e≥m/3, follow from Eliahou ([Electron. J. Combin. 27(2) (2020) P2.15](https://doi.org/10.37236/9106), arXiv:1909.03699). This supersedes the growth-order statements of the other drafts in this folder, but not the better m≥414 constant in the quarter-density note.

**Scope and priority.** The quartic order matches, with a much larger numerical constant, the order in [Chatterjee–Mandal–Mohan](https://arxiv.org/html/2612.02495v1), whose corresponding theorem assumes the second generator has order ≥ρ modulo m. [Moscariello–Sammartano](https://arxiv.org/abs/1408.5331) assume all prime divisors of m are ≥ρ. The new claim here is an arithmetic-free theorem, not a better threshold in the already covered arithmetic case. Initial searches have not found a matching result. Further audit and priority search advised.

## Counting and incremental reserves

Use the ordered Apéry set 0=w₀<w₁<⋯<w_{m−1}=W, q=floor(W/m), and n=|S∩[0,c)|. A residue w contributes exactly floor((W−w)/m) to n, and c=W−m+1≤mq. Thus n≥ρq suffices. The first ρ residues contribute at least ρq−(ρ−1)−Φ, where Φ is the sum of the floor quotients of the first ρ−1 positive Apéry values.

Let H₀={0}; successively take b_i the least Apéry value outside H_{i−1} and H_i=H_{i−1}+⟨b_i mod m⟩; stop at j for which |H_j|≥ρ. Put h_i=|H_{i−1}|, f_i=floor(b_i/m), f₀=0 and Δ_i=f_i−f_{i−1}≥0. Notice h₁=1 and Δ₁=f₁≥1.

If h_i≤ρ−2, at least m/h_i−e composite Apéry elements have no expression with a positive H_{i−1}-summand: of the m−e composites, any having such a summand is not the least numerical Apéry element in its H_{i−1}-coset, so there are at most m−m/h_i of these. In any expression of the remaining composites both summands are outside H_{i−1}, so each has value at least b_i. Put Y_i=ρ−1+ceil(3ρ²/h_i). We have Y_i≤4ρ²/h_i, and

```math
m/h_i-e>m\frac{\rho-1-h_i}{h_i(\rho-1)}
\ge 12\frac{\rho^4}{h_i^2}\frac{\rho-2}{\rho-1}
>\binom{Y_i}{2}.
```

The weak inequality uses h_i(ρ−1−h_i)≥ρ−2; the last uses ρ≥4. If W<w_{Y_i}+b_i, each such composite is a sum of two elements among w₁,…,w_{Y_i−1}, allowing at most binom(Y_i,2) composites. This contradiction proves W≥w_{Y_i}+b_i. The indices are valid since the surplus is ≤m−e and binom(Y_i,2)≥Y_i.

Consequently any w_l with ρ≤l≤Y_i contributes at least f_i. We may spend Δ_i, rather than f_i, at each of these residues, for every eligible i simultaneously. Indeed, the sum of increments assigned at one l is at most the telescoping sum through the largest assigned i, and that f_i is a lower bound for the residue's count. The usable reserve therefore is at least

```math
\sum_{i:\,h_i\le\rho-2}(Y_i-\rho+1)\Delta_i
\ \ge\ \sum_{i:\,h_i\le\rho-2}(3\rho^2/h_i)\Delta_i .
```

## Radix reps when all pivots are eligible

The index d_i=[H_i:H_{i−1}] is the order of b_i in the quotient. Any residue of H_j has a unique mixed-radix representation $`\sum_i c_i b_i\pmod m`$, with 0≤c_i<d_i, obtained by taking coset representatives of each subgroup step. The nonnegative integer sum itself belongs to S and upper bounds the least Apéry value in that residue. Use ρ residues including zero, chosen from the cosets c_j=0,…,ceil(ρ/h_j)−1, which supplies at least ρ distinct choices. Use the original digit caps below j and the clipped radix d'_j=ceil(ρ/h_j) for the final digit. For each i, the sum of digit caps for positions i,…,j is at most the product of those radices minus one, by multiplying positive integers. A sharper bound keeps the final radix separate: the sum of caps is at most

```math
(h_j/h_i-1)+(\lceil\rho/h_j\rceil-1)\le (h_j-h_i)/h_i+\rho/h_j\le\rho/h_i,
```

since $`h_j-h_i+\rho h_i/h_j\le\rho`$.
If L_i is the total of all digits in positions at least i over the selected ρ representations, then L_i≤ρ²/h_i. For each representative $`\sum c_i b_i`$, its quotient is at most $`\sum c_i(f_i+1)`$. The first ρ−1 positive sorted Apéry quotients sum to no more than those of any selected ρ−1 nonzero residues, so

```math
\Phi+(\rho-1)
\le \sum_i L_i\Delta_i+L_1+(\rho-1).
```

Since h₁=1 and Δ₁≥1, the base overhead L₁+ρ−1 fits together with the i=1 term in the reserve 3ρ²Δ₁. The other increments are individually covered. Hence n≥ρq.

## The critical final pivot h_j=ρ−1

Write k=ρ−1≥3, b=b_j, a=b_{j−1}, f=floor(a/m). Since m/k−e>0, at least one Apéry composite needs both summands outside H_{j−1}; hence W≥2b and floor(b/m)≤floor(q/2). Within H_{j−1}, choose reps u_i of size ≤i a for i=0,…,k−1 by breadth-first search in the directed generator graph (if the set reached by a search layer stabilizes, it is invariant under every generator translation and is the whole subgroup). Then u_i and b+u_i represent 2k different residues. Their total contribution is at least

```math
2kq-k\lfloor q/2\rfloor-k(k-1)(f+1)-2k
\ge \tfrac32 kq-2k^2f .
```

If q≥4k²f/(k−2), this is at least (k+1)q, since (k−2)q/2≥2k²f. This settles the first subcase.

If q<4k²f/(k−2), choose all k radix reps of H_{j−1}, and one more rep b. The cumulative digit totals L_i for internal pivots i≤j−1 now satisfy L_i≤k²/h_i≤ρ²/h_i, by the same product-minus-one bound, applied to all radices up through j−1. Put D=2k²/(k−2), so floor(b/m)<Df. Hence

```math
\Phi+(\rho-1)
\le \sum_{i<j}(L_i+D)\Delta_i + L_1+(\rho-1)
```

because f=∑_{i<j}Δ_i. Each internal h_i<k is eligible, with h_i≤k/2. Hence (L_i+D)h_i≤k²+k³/(k−2)≤3ρ², for k≥3. At i=1 include the overhead L₁+ρ−1: the combined coefficient is at most 2k²+D+k≤3ρ², and Δ₁≥1. Apply the same incremental reserve bound to get n≥ρq. This completes the proof.

## Prior work and what is new

*Added by the verification campaign (2026-12).*

- Wilf's inequality is known for $`e\ge m/3`$ (Eliahou 2020, above; $`e\ge m/2`$ is Sammartano, arXiv:1111.1863), for $`c\le3m`$ (Eliahou, arXiv:1703.01761), for $`m\le18`$ (Bruns–García-Sánchez–O'Neill–Wilburne, arXiv:1903.04342) and for genus $`\le100`$ (Delgado–Eliahou–Fromentin, arXiv:2310.07742).
- For fixed $`\rho=\lceil m/e\rceil`$: Moscariello–Sammartano ([arXiv:1408.5331](https://arxiv.org/abs/1408.5331), Theorem 1 as restated in Chatterjee–Mandal–Mohan Thm 1.1) prove Wilf for $`m\ge A_{MS}(\rho)\sim\tfrac98\rho^4`$ when every prime divisor of $`m`$ is $`\ge\rho`$; Chatterjee–Mandal–Mohan ([arXiv:2612.02495](https://arxiv.org/abs/2612.02495), Theorem 1.3) prove it for $`m\ge\rho(\rho^2-1)(\rho^2-2)/(2(\rho-2))\sim\tfrac12\rho^4`$ under $`m/\gcd(m,a_2)\ge\rho`$, and their Theorem 1.4 is an arithmetic-free *criterion* $`f_1(y-\rho+1)\ge\Phi+\rho-1`$, $`m-e\ge\binom y2+1`$, which they say gives "a criterion rather than a threshold" without an arithmetic hypothesis. The proof above uses the same counting frame (first $`\rho`$ residues versus the reserve $`w_\rho,\dots,w_Y`$, and the pair-count lemma) and its new ingredient is the subgroup-chain bound on $`\Phi`$ with incremental reserves, which removes the arithmetic hypothesis.
- Svoray ([arXiv:2612.15621](https://arxiv.org/abs/2612.15621), Theorems A–B, December 2026) proves that every possible counterexample has $`m\le U_{R_*}`$, an explicit but astronomically large absolute bound, so Wilf holds for all larger $`m`$; this does not imply the theorem above for $`12\rho^4\le m\le U_{R_*}`$.
- Eliahou announced Wilf for $`e\ge m/4`$ under the extra hypothesis $`m\mid c`$ (IMNS 2024 abstract, *Some results on Wilf's conjecture*); the supporting quarter-density note proves $`e\ge m/4`$ for all conductors when $`m\ge414`$.
- **What is new here:** the first explicit polynomial threshold for Wilf in terms of $`\rho`$ alone ($`m\ge12\rho^4`$, $`\rho\ge4`$), with no arithmetic condition on $`m`$ or $`a_2`$, hence Wilf for $`e\ge\tfrac52m^{3/4}`$; and (supporting note) the quarter-density case $`e\ge m/4`$ for $`m\ge414`$ without $`m\mid c`$. No computation is used.
