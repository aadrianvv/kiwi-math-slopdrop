> **ID:** `Wave 1.5` · **Category:** Partial Theorem
> **Field:** Number theory and additive combinatorics · **Source Year:** 1978
> **Target / Source:** [Wilf’s original problem](https://doi.org/10.1080/00029890.1978.11994639)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/05-wilf-quarter-density-preliminary-proof.md`](supporting/05-wilf-quarter-density-preliminary-proof.md), [`supporting/05-wilf-quartic-independent-audit.md`](supporting/05-wilf-quartic-independent-audit.md), [`supporting/05-wilf-high-type-separation.md`](supporting/05-wilf-high-type-separation.md)
> **Scope & Prior-Work Credit:** Credits Moscariello–Sammartano (2014) and Eliahou (2024, e >= m/4 when m/c); retained scope is the explicit all-m effective condition without generator-order hypotheses and the nondivisible-c case.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Arithmetic-free quartic threshold for Wilf (draft)

**Theorem.** For a numerical semigroup of multiplicity m and embedding dimension e, put ρ=ceil(m/e). If ρ≥4 and m≥12ρ⁴, then Wilf's inequality holds. In particular Wilf holds for e≥C m^(3/4) for a sufficiently large absolute constant C. Cases ρ≤3 follow from Eliahou. This supersedes the growth-order statements of the other drafts in this folder, but not the better m≥414 constant in the quarter-density note.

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
