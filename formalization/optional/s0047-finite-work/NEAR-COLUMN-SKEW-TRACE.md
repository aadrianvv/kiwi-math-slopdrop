# A direct small-block proof for the finite near-column calculation

**Scope.** This is a reduced mathematical derivation and a reproducible exact-integer audit for the 897 near-column targets (depths 4,5,6; prescribed degrees 26 through 64). It also prices the two-column edge in degree 27. It is not a native Lean badge. Unlike the independent restriction-coefficient derivation in `NEAR-COLUMN-SIGNED-FORMULA.md`, the prices need **no** Littlewood–Richardson coefficients, small Kronecker or Adams pairings, or original degree-n character table. Even the signs of individual Frobenius–Schur indicators are unnecessary for strict positivity.

## 1. Restrict the true character by removing the small cycles first

Fix a prescribed source λ of size n. For a partition ν of m, start with λ and remove rim hooks of the parts of ν. Let A(β,ν) be the total signed number of outcomes ending in β of size n−m, with each strip of height h contributing (−1)^h. If u in S_{n−m} is arbitrary and v in S_m has cycle type ν **including all its ones**, Murnaghan–Nakayama gives the class-function identity

    χλ(u ⊔ v) = Σ_{β ⊢ n−m} A(β,ν) χβ(u).

Indeed order the full permutation's cycles with the cycles of v first. After exactly those strips have been removed, the remaining computation is the character of β on u. Inverses and ordering do not change these symmetric-group characters. In the native sources, `MurnaghanRows.mnRows_eq_spechtCharValue_of_parts` already accepts a cycle list in any order as long as its multiset is the correct one. In particular it need not start with the largest cycle of u.

Let B(m,η) be the induction of sign on S_{n−m} times χη on S_m. Its ordinary and twisted prices mean the inner products against χλ² and against v↦χλ(v²), respectively. The two physical signed multiplicities are half the sum and difference of the prices for the true target. Denote by Cν the size of the S_m class and ν² the type of the square in S_m. Average on u before summing over ν:
    
    Hν = Σβ A(β,ν) A(β′,ν),
    Qν = Σ_{β=β′} Iβ A(β,ν²),
    O(B) = (1/m!) Σν Cν χη(ν) Hν,
    T(B) = (1/m!) Σν Cν χη(ν) Qν.

Here β′ denotes transpose. The first formula is row orthogonality with sign twist χβ·sgn = χβ′. In the second, Iβ is the sign-twisted Frobenius–Schur indicator of χβ on S_{n−m}: it vanishes unless β=β′, and always has |Iβ|≤1. For the optional **exact** signed check Iβ=(−1)^((|β|−Durfee(β))/2) on these self-conjugates. The subscripts matter: ν² acts only on the small factor, while the other-factor sign is evaluated at u, not at u².

For a simple positive lower bound one need not even know the latter sign formula:

    |T(B)| ≤ floor((1/m!) Σν Cν |χη(ν)| Σ_{β=β′}|A(β,ν²)|).

The floor is allowed since T(B) is an integer (difference of symmetric and alternating multiplicities). Call this the direct cap. An even looser cap is (dim η) Σ_{β=β′} f^{λ/β}, where f^{λ/β} counts sequences of single-box removals from λ to β. Indeed |χη|≤dim η. For each fixed pattern of rim lengths, a removal sequence can be refined within each strip to a single-box path by choosing a deterministic corner-removal order; the shapes at the prescribed checkpoint sizes recover the strip sequence. This bounds |A(β,ν²)| by the number of such single-box paths independently of ν.

## 2. Unitriangular subtraction with sign-free error bounds

When n≥2m and κ⊢m, horizontal Pieri followed by transposition sends B(m,κ′) to the direct sum of the target (n−m,κ)′ and each lower-depth (n−|τ|,τ)′ satisfying κ_i≥τ_i≥κ_{i+1}, once each. Thus subtract the previously computed lower-depth ordinary prices from O(B), and do the same for exact T if desired. To bound the new |T| without using exact signs, **add** the lower-depth absolute envelopes to the current B envelope, without any cancellation. All 897 targets remain strictly positive even under this deliberately coarse recursion and the loose dimension-times-path cap: the minimal ordinary-minus-cap at depths 4,5,6 is respectively **166, 375, 1000**. Certified facts in the repo about block pairing and indicator vanishing can be reused; what is not yet a native closure here is the small-block assembly, reduction of the transfer to finitely many computed shapes, and its kernel arithmetic.

## 3. The actual degree-27 two-column edge only uses two blocks

The source is (8,6,4,3,2,2,1,1); target (14,13)′=(2¹³,1). With κ=(m) the triangular identity telescopes: the target character is precisely B(13,sign)−B(12,sign). Thus the only small groups required are S₁₂ and S₁₃.

| m | ordinary B | twisted B | direct unsigned cap on B |
|---|-----------:|----------:|-------------------------:|
| 12 | 313527 | −139 | 1495 |
| 13 | 358892 | −94 | 2450 |

So O=45365, T=45; **3945** bounds |T| even if all the indicator signs are forgotten and no cancellation between these two blocks is used. Both actual multiplicities are positive; their exact values 22705, 22660 independently match the full S₂₇ computation. The much looser dimension/path cap is *not* enough in this particular degree-27 application; we use the displayed direct caps.

## Replay

From the repository root, put `D=formalization/optional/s0047-finite-work` and run:

    python3 "$D/near-column-skew-trace.py" formalization /tmp/near-column-skew-trace.json --compare

The default path uses only partitions, beta-number strip removal, small symmetric-group class sizes and integer arithmetic. `--compare` additionally checks the full signed answers against the separate LR plus unitriangular implementation at depths 4–6. Independently, `near-column-tableau-types.py formalization OUT.json --compare` verifies every skew restriction coefficient used in that other implementation by counting actual lattice words in their Young diagram cells. Across the 39 prescribed sources this amounts to 52,136 skew-shape instances with just 256 distinct local comparison signatures (120 distinct multiplicity vectors).
