# Selective slack: a general supercell criterion and fifteen groups

> **Verification campaign (2026-12):** VERIFIED (as part of the three-dimensional count chain, group P1b) — [report](../../review/reports/p1b.md)

This refinement of [prime supercells](U4-prime-supercells.md) settles fifteen groups of any common size k≥4 in R³ and covers the nonsaturated profiles at three times any prime.

## Raise only one threshold

Keep the notation n=pq, with prime p, unique heavy A, three minority populations c_i<n, their sum S≥2n, T=S/p, and H=T−q. The Euler proof applies with different thresholds h_i≥H: use marker max(0, mass_i−max(q,m−q,h_i)) for minority i and total minority mass m in a cell. In every cell at most one marker can be positive. The resulting caps are a_i'=ceil(c_i/h_i)−1. If they sum to at most 2p−2, the same topological argument gives fractional cells with A balanced and each minority i at most h_i.

In a limiting fractional cell, the witness shortfall is exactly the positive excess over H of its unique offending minority, if any. This means each i can account for a shortfall in at most a_i=ceil(c_i/H)−1 cells. Hence the total shortfall is no more than

```math
\sum_i a_i(h_i-H).
```

If this is strictly less than 1, the witness/filler maxflow from the previous proof supplies a full integer assignment, with p feasible q-group supercells.

At baseline all a_i<p since c_i<pq and H≥q; their sum is less than S/H≤2p. Thus there is at most one extra unit of cap to remove. If the sum is 2p−1 define the positive remainders rho_i=c_i−a_i H. Then

```math
\sum_i \rho_i = S-(2p-1)H = q - \frac{(p-1)(S-2pq)}{p}.
```

If one rho_i<1, then a_i>0 because c_i is a positive integer. Set h_i=c_i/a_i for that color only. Its cap drops by one and the bound on total shortfall is now rho_i<1. In particular this repair always works whenever the displayed sum is <3.

This yields all twice-prime counts (q=2, all profiles, q-group base via merging), and all nonsaturated counts at three times a prime (q=3, S>2pq, q-group base from signed three-supercell proof). More generally if the q-group case is known, it handles all profiles at pq for which the displayed sum is <3, and some profiles outside it.

## Saturated profiles and the fifteen-group theorem

When S=2pq, write c_i=q f_i+r_i, 0≤r_i<q. Baseline cap sum is

```math
2p-\frac{\sum_i r_i}{q}-\#\{i:r_i=0\}.
```

It exceeds 2p−2 exactly when every r_i is positive and the sum of remainders is q. For q=3 this requires r_i=1 for all i.

For fifteen groups, first use p=5, q=3. The known three-group result handles the resulting subgroups; the only outstanding profiles are saturated and c_i≡1 mod 3 for all three minorities. For them try p=3, q=5 instead. The five-group theorem is the prime case of the previous proof. A baseline failure would require all three residues modulo 5 to be positive and sum to 5. The three quotients floor(c_i/5) must then sum to 5, each at most 2 because c_i<15. In particular two quotients are 2. Each of those counts is 10+r_i and congruent to 1 modulo 3, forcing two positive residues r_i to be multiples of 3. Their sum alone is at least 6, a contradiction. Thus one of the two splittings always works. This proves fifteen groups for every common group size k≥4, without enumeration of point configurations or a fixed size.

## Where the strict inequality stops

For a saturated profile and a cap-excess color with residue 1, the selective repair loses at most exactly 1 unit, not strictly less. Equality requires the entire color mass to be concentrated in its a_i overloaded cells, every one attaining h_i=c_i/a_i. In particular no positive mass of that color can be assigned to any other cell. This is a more specific obstruction than a bare failure of the cap bound. At eight groups it reduces to a whole five-point minority color assigned to just one half. It does not by itself give a full flow or prove eight groups.

## Prior work and what is new

The tools are those of [U4](U4-prime-supercells.md) (and through it KHA §2, BLZ Theorem 6.1, BRSZ). New here: color-dependent thresholds with total loss bounded by the sum of a_i(h_i−H), the one-color repair when some remainder is below one, and the resulting theorem for fifteen groups of every size k≥4 (single-heavy profiles; profiles with two heavy colors are BRSZ Theorem 4). The register uses only the count fifteen from this note; the remark on nonsaturated profiles at 3p is not registered.
