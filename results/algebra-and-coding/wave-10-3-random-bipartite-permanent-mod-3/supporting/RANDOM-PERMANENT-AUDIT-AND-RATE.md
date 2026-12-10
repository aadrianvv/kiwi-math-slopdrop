# Internal audit: iteration gives a power-saving error

> **Verification campaign (2026-12):** this file is a supplementary sketch, not part of the theorem in `PROOF.md` (which claims only the qualitative limit). The first-read referee checked the iteration below at sketch level (path-weight bound $`\mathbb E\,\eta^{X}=\beta^T`$ with $`X\sim\mathrm{Bin}(T,1-a)`$, accumulated error $`T\cdot O(n^{-\delta})`$, and the finish) and found no error, but the power-saving rate has not been written out in full and is **not** claimed by the entry. The HKS sentence in the last-but-one section is corrected below. See [`review/reports/wave-10-3.md`](../../../../review/reports/wave-10-3.md).

Follow-up to RANDOM-BIPARTITE-PERMANENT-MOD-3.md. The draft's collision approach gives a quantitative result: for fixed odd prime p and fixed allowed atom cap η<1, there is c=c(p,η)>0 such that total variation distance of the permanent from uniform is O_(p,η)(n^(−c)). This is internal proof work beyond the immutable delivered checkpoint.

## Where the error is uniform

Use the notation of (1). In the high-rank case η^s ≤ n^(log_p(η)/2); in the low-rank case missing frequent coordinates have fraction ≤ ceil(log² n)/sqrt(n). The loss replacing u_n^(−2) by 1 is at most O(log² n/sqrt(n)) uniformly; the Fourier loss O(log n · ρ^(ceil(log² n))) is smaller than every inverse polynomial. Thus in (1) and (2) we may replace o_n(1) by O_(p,η)(n^(−δ)) for some δ>0, uniformly also in k≥1 when n−k≥1. E.g. take δ=min(1/4,−log_p(η)/2). None of these bounds uses the degree of G except the availability of two outside indices for k≥1; the same coefficient functional gives the quadratic.

## Iterating the finite recurrence

Fix k≥1. Let β=a+(1−a)η<1. Set T=ceil(2 log n/(−log β)). During T applications we stay within n'≥n−T and k'≤k+T, hence in the valid range for n sufficiently large. Drop the factor (n'−1)/n' to bound by a, adding a/n' to the power-saving error. View one recurrence step as decrementing n' with probability a or incrementing k' with probability 1−a. After T steps the crude bound at the terminal state is η^(k+1+X)/(1−η), where X has binomial(T,1−a) law. Its expectation is η^(k+1)β^T/(1−η)=O(n^(−2)). The sum of recurrence errors is O(T(n−T)^(−δ)). Consequently γ_(n,k)=O(n^(−δ) log n) for fixed k and in particular k=1.

## Finish

For Q the product of the first n−2 rows, E D(Q)=O(n^(−δ) log n). Since D(Q)≥p^(−s) (also true when rank s=0), the event s<δ log_p n /2 has probability O(n^(−δ/2) log n). On its complement, the selected-coordinate entropy bound from the main draft shows that, conditionally, the event of fewer than c_1 s nonzero coordinates has probability O(exp(−c_2 s)), with c_1,c_2>0 depending only on p and η. Conditional Fourier then gives modulus at most ρ^(c_1 s) for each nontrivial character, except for those two exceptional events. Since s is logarithmically large off them, Fourier inversion proves some power-saving rate. This does not claim optimal exponents.

## Related-paper check

[Le Anh Vinh 2012](https://doi.org/10.1137/110835050) studies a different restricted-set regime, requiring interval size much larger than sqrt(p) log p for the equidistribution statement. This does not address {0,1} at fixed p=3. [Hunter–Kwan–Sauermann](https://arxiv.org/abs/2603.15856) use uniform whole-field entries in their Theorem 1.3, **but their Theorem 1.4 treats i.i.d. entries with an arbitrary non-constant law on F_p (p ≥ 3), including the Barbados 0/1 model, and gives every residue liminf/limsup within C/p³ of 1/p; it does not give the limit 1/p.** *(Correction, 2026-12 verification campaign: the earlier sentence here said they "likewise use uniform whole-field entries", which misdescribes Theorem 1.4.)* Keep [Sun et al.](https://arxiv.org/abs/2608.06391) as the most directly relevant collision argument; targeted initial searches have not established priority.

## 21:47 UTC primary-source follow-up

Ghasemi–Gross–Kopparty [ECCC TR25-206](https://eccc.weizmann.ac.il/report/2025/206/) explicitly take a matrix uniform over the entire finite field and conjecture zero-mass asymptotics for square matrices. Sun et al. [arXiv:2608.06391](https://arxiv.org/html/2608.06391v1) state the same whole-field input and prove an O(log n/n) bound uniform in odd prime powers. The Wave 10 draft instead treats independent atom-capped input over fixed odd prime fields. That covers the 2017 Bernoulli problem; it does not improve the prior uniform-model rate and does not claim uniformity across growing p. Searches on Thomassé's problem, Bernoulli/nonuniform finite-field permanent equidistribution, and this sequence of related papers located no prior answer to the same 0/1 input problem. This is a targeted negative search, not proof of priority.
