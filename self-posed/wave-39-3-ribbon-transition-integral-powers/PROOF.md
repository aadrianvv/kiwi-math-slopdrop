> **ID:** `Wave 39.3` · **Category:** Self-Posed Follow-Up
> **Field:** Algebra and coding · **Source Year:** —
> **Target / Source:** [Self-posed](https://theoremdb.org/statements/P11869/)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/ribbon_transition_powers.py`](checks/ribbon_transition_powers.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [Demoted before release: explicit corollary] McNinch (*Adjoint Jordan blocks*, arXiv:math/0207001, Prop. 16 / Thm. 17; previously cited as "2004") + Wilson (1990) + classical ribbon expansion anticipate the mechanism; the P11869 dimension and the rational Jordan form are in Blanco Gómez (Zenodo 23173123, Oct 2026). Retained only as an explicit closed-form corollary.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-39-3.md)

---

# Integral diagonal forms of powers of the ribbon transition minus identity

**Theorem.** Let C be the ribbon-to-homogeneous transition in degree n of the algebra of noncommutative symmetric functions, m=n−1, and 0≤d≤m. Let T=floor((m−d)/2), and interpret binomial coefficients with negative lower index as zero. The nonzero entries in an integer diagonal form for (C−I)^d are

```math
d! \binom{j+d}{d}, \qquad j=0,\ldots,T,
```

with respective multiplicities

```math
\begin{cases} 2\binom{m}{T-j}, & \text{if } m-d \text{ is odd},\\ \binom{m+1}{T-j}, & \text{if } m-d \text{ is even}. \end{cases}
```

Fill with zeros to dimension 2^m. For d>m the power is zero. This also specifies Smith invariants: for each prime independently, sort the prime-adic valuations of the nonzero entries, then align those sorted lists. In particular over characteristic zero the 1-eigenspace has dimension binomial(m,floor(m/2)), as asked in [P11869](https://theoremdb.org/statements/a-one-eigenspace-formula-for-the-ribbon-to-homogeneous-transition-matrix/). We treat that dimension alone as a classical-equivalent calculation, not a counted novel open solve. This entry is the integral all-powers refinement.

## Integral conjugacy

For a composition, index its cuts by a subset S of [m]. The standard ribbon expansion into the complete basis (see [Gelfand–Krob–Lascoux–Leclerc–Retakh–Thibon](https://arxiv.org/abs/hep-th/9407124)) sums over coarsenings, so its matrix entry is (−1)^(|S|−|V|) for V⊆S and zero otherwise. Complementation or transposition changes the choice of direction; diagonal signs remove the (−1) factors. These operations preserve the integer diagonal forms of all powers after subtracting the identity. We can therefore work with the Boolean zeta operator Z defined by Z(e_S)=Σ_{V⊇S}e_V.

Represent e_S by x_S in R=Z[x₁,…,x_m]/(x₁²,…,x_m²). Then Z is multiplication by Π_i(1+x_i). Let y_i=x_i Π_{j<i}(1+x_j). The substitution x_i↦y_i extends to an integer-algebra automorphism, since y_i²=0 and the equations can be inverted consecutively using (1+x_j)⁻¹=1−x_j. In particular its underlying map on the free abelian module is unimodular. The telescoping identity Σ_i y_i=Π_i(1+x_i)−1 gives an integral similarity between Z−I and multiplication by u=Σ_i x_i. This is stronger than rational conjugacy and does not divide by any factorial.

## Rank blocks and combined multiplicities

Since x_i²=0, multiplication by u^d sends a monomial of degree r to d! times the sum of its degree-r+d squarefree supersets. Different r use disjoint row and column blocks. The corresponding W_{r,r+d} is, up to transposition and complement, the inclusion matrix W_{t,t+d} where t=min(r,m−r−d)≤T.

Use [Wilson's integral diagonal-form theorem](https://doi.org/10.1016/S0195-6698(13)80046-7) for inclusion matrices: W_{t,t+d} is integrally equivalent to a rectangular diagonal matrix with binomial(t+d−i,d) repeated binomial(m,i)−binomial(m,i−1) times, for 0≤i≤t≤m−t−d. Thus in a block with index t the coefficient d! binomial(j+d,d) for j=t−i has multiplicity binomial(m,t−j)−binomial(m,t−j−1). As r ranges from 0 to m−d each t occurs twice, except the central t=T occurs once if m−d is even. Summing over t from j to T telescopes to the multiplicities in the theorem, using Pascal's rule in the even case. Smith invariant factors then follow either by coprime regrouping or by uniqueness of the p-primary cokernel factors.

For the requested dimension over characteristic zero one also does not need Wilson: on real rank r let U multiply by u and D=Uᵀ. The commutator DU−UD acts on level r by m−2r, by cancellation of moves on distinct coordinates. Therefore ||U f||²−||D f||²=(m−2r)||f||². The up-map is injective below the middle, and surjective on the upper side by complement and transposition. Summing adjacent-rank differences gives precisely the middle binomial coefficient as nullity. The integral result captures the prime-power behavior that this norm argument does not.

## Audit limits and replay

Boolean incidence diagonalization, tensor Jordan theory and the ribbon expansion are prior; the composition-specific integral similarity and combined all-powers formula are the claim being tested. Scoped searches for Boolean zeta minus identity, the ribbon transition, Smith invariants and exact source identifier found adjacent Boolean basis and incidence calculations, not a matching all-powers formula. We do not count the original characteristic-zero dimension as a novel result. The companion may also be independently well known; no priority certification is claimed.

The replay explicitly constructs the Boolean zeta difference and checks prime-power diagonal valuations against the formula. Its matrix entries use ordered nonempty partitions instead of the integral similarity, which makes the check independent of that part of the proof.

## Prior work and what is new (verification campaign)

- The question of P11869 is J. M. Campbell's conjecture recorded in OEIS [A001405](https://oeis.org/A001405) (comment of 30 March 2018). It is proved, together with the full rational Jordan form of $`C_n(R,H)`$ (blocks of size $`n-2k`$ with multiplicity $`\binom{n-1}{k}-\binom{n-1}{k-1}`$), in R. Blanco Gómez, Zenodo [10.5281/zenodo.23173123](https://doi.org/10.5281/zenodo.23173123) (record created 5 October 2026), by identifying $`C_n(R,H)`$ with a Kronecker power of a $`2\times2`$ unipotent matrix and using $`\mathfrak{sl}_2`$.
- The integral similarity of $`Z-I`$ with multiplication by $`u=\sum x_i`$ is the argument of G. McNinch, *Adjoint Jordan blocks*, [arXiv:math/0207001](https://arxiv.org/abs/math/0207001), Proposition 16 and Theorem 17 (for the multiplicative formal group law $`u+v+uv`$, iterated over the $`m`$ tensor factors); McNinch works over a field, but the substitution is triangular and unimodular, so it holds over $`\mathbb Z`$ verbatim.
- The diagonal forms of inclusion matrices are R. M. Wilson, *A diagonal form for the incidence matrices of t-subsets vs. k-subsets*, European J. Combin. 11 (1990) 609–615.
- **What this entry adds:** the explicit combined integral diagonal form (hence Smith invariants) of $`(C_n(R,H)-I)^d`$ for every $`d`$, a short consequence of the three ingredients above. No source stating it was found.

## Reproducibility (verification campaign)

`python3 checks/ribbon_transition_powers.py` (pure Python 3, about 0.3 s; expected output
`140 independent direct prime-power diagonal checks passed`) compares, for $`m\le6`$, all $`d`$ and
the moduli $`2,8,9,25,7`$, the $`p`$-adic diagonal valuations of the Boolean-zeta power
$`(Z-I)^d`$ (entries $`d!\,S(k,d)`$) with the formula. It works with $`Z`$, not with $`C_n(R,H)`$ itself,
and only sees valuations below the modulus. In review, the exact Smith invariants of
$`(C_n(R,H)-I)^d`$, built directly from the ribbon expansion over compositions, were computed for
$`m\le7`$ and all $`d`$ and agree with the formula. Role: SANITY-ONLY.
