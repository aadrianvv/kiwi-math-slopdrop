> **ID:** `Wave 4.7` · **Category:** Partial Theorem
> **Field:** Posets, set systems and topology · **Source Year:** 2020
> **Target / Source:** [Hopkins, 2020 preprint, Conj. 5](https://arxiv.org/abs/2006.01568)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_kreweras_small.py`](checks/check_kreweras_small.py), [`checks/check_v_height3_odd.py`](checks/check_v_height3_odd.py), [`checks/check_v_width3.cpp`](checks/check_v_width3.cpp)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/V-POSET-COPRIME-POSITIVITY.md`](supporting/V-POSET-COPRIME-POSITIVITY.md), [`supporting/V-POSET-ALL-ODD-ZEROS.md`](supporting/V-POSET-ALL-ODD-ZEROS.md), [`supporting/V-POSET-ODD-PACKETS.md`](supporting/V-POSET-ODD-PACKETS.md), [`supporting/V-POSET-ODD-EVALUATIONS.md`](supporting/V-POSET-ODD-EVALUATIONS.md), [`supporting/V-POSET-WIDTH-AND-HEIGHT-THREE.md`](supporting/V-POSET-WIDTH-AND-HEIGHT-THREE.md), [`supporting/V-POSET-FIXED-WIDTH-CERTIFICATE.md`](supporting/V-POSET-FIXED-WIDTH-CERTIFICATE.md)
> **Scope & Prior-Work Credit:** [Demoted before release: substantial overlap] Joha ([preprints.org, Sep 24, 2026](https://doi.org/10.20944/preprints202609.2170.v1)) already proved polynomiality, all even-order identities, odd-order families, and all V(4)/V(8) root identities. Strip those from novelty credit; retained only for residual positivity / odd-order notes.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-4-7.md)

---

# The V-poset product has nonnegative integer coefficients for all parameters

## Statement and scope

The rational product F(q) in [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568) belongs to N[q] for all positive integers n,m. This proves the full coefficient-positivity clause of the conjecture. It does not prove its remaining odd-order fixed-point identities. Joha's preprint states coefficient positivity for general V(n) separately and does not prove it. The criterion of §2 is known (see "Prior work and what is new"); the new ingredient is the interval inequality of §1.

We prove it as the Hilbert series of a weighted homogeneous complete intersection. The key input is a counting inequality for additive submonoids of the nonnegative integers. No finite-width assumption is used.

## 1. A weighted interval inequality for additive submonoids

Let G be an additive submonoid of the nonnegative integers with 1 not in G. Define E={i≥0: 2i∈G} and O={i≥0: 2i+1∈G}. Thus E is a submonoid, E+O⊆O, and O+O+1⊆E. Write X[I] for |X∩I|, with inclusive integer interval I.

**Claim.** For m≥n≥1,

```math
G[2m+2,2m+2n+1] + E[m+2,m+n+1]
\ \ge\ G[2,2n+1]+E[2,n+1].
```

For nonempty finite integer sets A,B we use |A+B|≥|A|+|B|−1. If both have at least two elements, equality forces them to be arithmetic progressions with the same step. For completeness, on the grid of pairs of indices in the sorted lists, every monotone path from the minimum pair to the maximum pair gives |A|+|B|−1 strictly increasing sums. Under equality, every such path gives the entire sumset. Compare paths differing only around one unit square: the different intermediate grid positions must have equal sums. It follows that all successive differences in both lists are the same.

Let Δ_G and Δ_E denote the differences between the shifted and unshifted counts for G and E, respectively.

**The first difference.** Put a=2m+1, b=2n+1, A=G∩[0,a], and B=G∩[0,b]. The unshifted count is |B|−1. The shifted count is |G∩[0,a+b]|−|A|−1_(a+b∈G), so the sumset inequality gives Δ_G≥−1. If at least one of a,b is missing from G, the sumset lies within [0,a+b−1] and counting in that interval gives Δ_G≥0 directly. If Δ_G=−1, then both endpoints are present, both sets have size at least two, and

```math
|G\cap[0,a+b]|=|A+B|=|A|+|B|-1.
```

Consequently G agrees with the multiples of a common step g throughout [0,a+b]. The step g is odd (a,b are odd multiples of it), and g≥3 because 1 is missing. In the corresponding range E agrees with multiples of g. Also m≡n≡(g−1)/2 mod g. Splitting each of the two E intervals of length n into full periods and the remaining (g−1)/2 residues, the remainder of [2,n+1] starts at 2 and misses zero, whereas that of [m+2,m+n+1] starts at (g+3)/2 and ends at g, hitting zero. Thus Δ_E=+1.

**The second difference.** If 1∈E, then E is all nonnegative integers and Δ_E=0. Otherwise apply the same reasoning to E with a'=m+1 and b'=n+1. The unshifted E count is |E∩[0,b']|−1 and the shifted count is |E∩[0,a'+b']|−|E∩[0,a']|−1_(a'+b'∈E). Hence Δ_E≥−1. In case Δ_E=−1, E agrees with multiples of some h≥2 throughout [0,m+n+2], and m≡n≡−1 mod h. We now show Δ_G≥1 in this case.

The even elements counted in Δ_G are E[m+1,m+n] minus E[1,n]. Their difference is exactly +1: in the remainders of length h−1, the initial interval misses residue 0, and the shifted interval includes residue 0 and omits h−1.

The odd elements contribute O[m+1,m+n] minus O[1,n]. If O[1,n]=0 there is nothing to show. Otherwise take any i∈O∩[1,n]. Since 2i+1∈E and 2i+1≤2n+1≤m+n+2, we have 2i+1≡0 mod h. Thus h is odd, at least 3, and every such i is congruent to r=(h−1)/2 mod h. Let i0 be the smallest such i. Since h∈E and E+O⊆O, all i0+th for t≥0 belong to O. The intervals [1,n] and [m+1,m+n] have the same number of occurrences of residue r, because each has length n≡−1 mod h and their omitted residues are 0 and h−1 respectively. Every occurrence in the shifted interval is above i0, as m≥n. So the odd contribution is nonnegative, giving Δ_G≥1.

If neither difference is negative the claim holds immediately; if one is −1 the other is ≥1. This proves the claim.

## 2. A sufficient condition for weighted regular sequences

This criterion is not new: it is one direction of Gatzweiler–Levicán-Santibáñez–Yoshida, [arXiv:2603.22226](https://arxiv.org/abs/2603.22226), Proposition 3.3 (the condition is stated in Pizzato–Sano–Tasin 2017, Proposition 3.1, after Iano-Fletcher 2000). The proof below is included for completeness.

Let w_1,...,w_N and d_1,...,d_N be positive integer weights and degrees. Suppose for every nonempty variable subset I, at least |I| of the degrees (counting multiplicity) lie in the additive monoid generated by the weights w_i with i∈I. Then there are weighted homogeneous forms f_1,...,f_N of those degrees in C[x_1,...,x_N] with no common zero except the origin.

Here is the incidence proof. Parameterize all ordered choices of these forms by an affine space A. For each nonempty I, take the coordinate torus T_I where exactly the coordinates in I are nonzero. Its dimension is |I|. At each point of T_I, the condition f_j(x)=0 is a nontrivial linear constraint on the coefficients of f_j exactly when some monomial of degree d_j uses only variables in I. This is equivalent to belonging to the monoid. Those constraints are independent across j. The incidence variety over T_I thus has dimension at most dim A. Its projection to A has image of dimension at most dim A−1, because every nonempty fiber contains the one-dimensional weighted-scaling orbit of any point it contains. The finite union of these image closures is proper. Choose the coefficient tuple outside it. Then the only common zero is the origin.

A polynomial ring is Cohen–Macaulay, so the resulting homogeneous system of parameters is a regular sequence. For example, localize at the homogeneous maximal ideal and use the Cohen–Macaulay system-of-parameters criterion; the regularity extends to the graded ring because any nonzero graded kernel survives localization there. The exact sequences for multiplication by the successive homogeneous nonzerodivisors give the Hilbert series of the quotient as

```math
\frac{\prod_{i=1}^{N}(1-q^{d_i})}{\prod_{i=1}^{N}(1-q^{w_i})}.
```

Every coefficient is a vector-space dimension and therefore a nonnegative integer.

## 3. Application

The denominator weights, retaining repetitions, are the multiset

```math
W_n=\{2,3,\dots,2n+1\}\,\uplus\,\{4,6,\dots,2n+2\}.
```

The numerator degrees are W_n+2m. The product F is symmetric in n,m, as seen by writing each product of consecutive factors as a ratio of q-factorials:

```math
F(q)=\frac{\left[{2(m+n+1)\atop 2n+1}\right]_q}{[2(m+n+1)]_q}
\cdot\frac{\left[{m+n+2\atop n+1}\right]_{q^2}}{[m+n+2]_{q^2}}.
```

We can therefore assume m≥n. For any nonempty subset of variables of weights W_n, let G be the monoid generated by its weights. Its generators are at least 2, so 1∉G. By the claim, at least as many degrees from W_n+2m are in G as weights from W_n are in G, with multiplicity. The latter count is at least the number of variables in the subset. Apply the weighted regular-sequence argument, proving general coefficient nonnegativity.

## Prior work and what is new

* **Source.** S. Hopkins, *Order polynomial product formulas and poset dynamics*, [arXiv:2006.01568](https://arxiv.org/abs/2006.01568), Conjecture 5.10 (Proc. Sympos. Pure Math. 110, AMS 2024). The conjecture has two clauses: f(q) ∈ N[q] for all n,m ≥ 1, and a cyclic sieving phenomenon for promotion on PP^m(V(n)). This entry proves the first clause only.
* **Polynomiality and roots of unity.** A. Joha, *Spin Invariants and Orthogonal Characters in Cyclic Sieving*, preprints.org, [doi:10.20944/preprints202609.2170.v1](https://doi.org/10.20944/preprints202609.2170.v1) (24 Sep 2026). Its abstract claims polynomiality, all even-order identities, several odd-order families and all root identities for V(4) and V(8). It states coefficient positivity for general V(n) separately and does not prove it.
* **The regular-sequence criterion (§2).** M. Gatzweiler, F. Levicán-Santibáñez, A. Yoshida, *Cyclotomic generating functions, empty weighted complete intersections and positivity*, [arXiv:2603.22226](https://arxiv.org/abs/2603.22226) (23 Mar 2026), Proposition 3.3. They prove that the subset condition of §2 is equivalent to the existence of a regular sequence of the given degrees, building on Iano-Fletcher (2000) and Pizzato–Sano–Tasin (Algebra Number Theory 11, 2017, Prop. 3.1). Billey–Swanson (Electron. J. Combin. 31, 2024) call the resulting CGFs the HSOP monoid. §2 is a self-contained proof of a known result.
* **A known special range.** The same paper's Theorem 3.9 gives the subset condition whenever the quotient is a polynomial and 2·b_N·⌊b_(N−1)/2⌋ − b_1 < a_1 (weights b and degrees a sorted increasingly). For F this reads 2(2n+2)n − 2 < 2m+2, that is m > 2n²+2n−2. Combined with polynomiality (Joha, or §2 itself) and the symmetry n↔m, positivity was therefore already a short consequence of earlier work when m > 2n²+2n−2 or n > 2m²+2m−2.
* **The rational q-Catalan factorization** in §3 is elementary. It gives positivity classically when both factors are coprime rational q-Catalan numbers (supporting/V-POSET-COPRIME-POSITIVITY.md).
* **What is new.** The interval inequality for submonoids (§1), and with it positivity for every n,m ≥ 1, including the infinite band n ≤ m ≤ 2n²+2n−2 not covered by Theorem 3.9. No earlier proof of the positivity clause was found on arXiv, MathOverflow, zbMATH or Zenodo.

## Reproducibility

The main theorem (§§1–3) is proved by hand; no computation is needed for it. The bundled checks concern supporting files: small promotion fixed-point counts, and the width-three certificate (n = 3, all m) of supporting/V-POSET-WIDTH-AND-HEIGHT-THREE.md. From this directory:

```
python3 checks/check_kreweras_small.py   # < 0.1 s
python3 checks/check_v_height3_odd.py    # < 1 s; imports check_kreweras_small, so do not use python3 -I
g++ -std=c++17 -O2 -o /tmp/vw3 checks/check_v_width3.cpp && /tmp/vw3   # about 13 s; "215040 mixed quotients checked for width three."
```

All three passed in the 2026-12 campaign. Independent sanity checks done in the review: F(q) ∈ N[q] for all 1 ≤ n,m ≤ 10, the subset condition of §2 for n ≤ 5 and m ≤ 12, and the §1 claim for 230 submonoids (at most four generators, each at most 13) with 1 ≤ n ≤ m ≤ 13.
