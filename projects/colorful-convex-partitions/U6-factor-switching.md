# More 3D counts by switching the first prime factor

> **Verification campaign (2026-12):** VERIFIED (as part of the three-dimensional count chain, group P1b) — [report](../../review/reports/p1b.md)

The finite certificate covers color stocks, not samples of spatial point configurations. The main observation is palette reduction at rainbow group size, allowing different prime first splits for different terminal palettes.

## All twice-prime counts, now including rainbow group size

For 3D group size three, merge any pair of color classes whose combined population does not exceed n. After merging, there are at most five classes, because otherwise three disjoint pairs would sum to more than the total 3n. If there are at most four, the [hamburger theorem](https://arxiv.org/abs/1503.06856) applies directly. If there are five at n=2p with p prime, treat each point as mass 1/2 and seek p supercells of two groups each. At threshold one the sum of column caps is 3p−5+o/2, where o is the number of odd populations. Since o is even and at most four, the sum is at most 3(p−1). The prime cloning/ray argument then gives supercells with zero shortage. Round and use the fully solved two-group case in each. Combining with the earlier twice-prime theorem for group sizes at least four proves every twice-prime count in R³, all feasible palettes and sizes.

## Factor-switch certificates

The general rainbow check for n=pq scales by 1/q. At threshold one the cap sum is 3p−sum_i r_i/q, where r_i=1+((c_i−1) mod q) is the positive remainder, i.e. q when q divides c_i. If sum_i r_i≥3q and q groups are solved, the p-supercell reduction works. Only the terminal five-color palettes need checking. For 9, 12, 15, and 30 groups the replay covers respectively 2, 3, 9, and 80 such palettes using first primes 3; 3; 3; and 3 or 5. All resulting subcounts are already solved for rainbow groups.

For k≥4, HKV Lemma 8 reduces to at most four colors. There must be a heavy color since 4(n−1)< nk. If at least two colors are heavy, merge others to a third and apply the existing three-color theorem. Otherwise let the three light sizes be c_i and their sum S≥2n. In a p-supercell test with q=n/p, put H=S/p−q and b_i=ceil(c_i/H)−1. If sum_i b_i≤2p−2 the test is exact. Otherwise the excess is one, and lowering a single cap as in the selective slack proof works when some positive-cap remainder c_i−b_i H is strictly below one. This scope depends only on the light sizes, not on the total heavy population or k.

The replay finds a working factor for every triple at n=12 (first p=3 or 2) and n=30 (first p=2, 3, or 5). The resulting counts q are, respectively, 4 and 6; and 15, 10, and 6. These have already been proved for all k: four by the earlier proof, six and ten by the twice-prime result, and fifteen by the earlier selective-slack theorem for k≥4 plus the rainbow check above. Thus the new certificates prove **all k at n=12 and n=30** in R³.

Combining prime, twice-prime, four-group, factor-switch, and graph-braid cap arguments covers every rainbow group count from 1 through 15 in R³. This is coverage for group size three only; in particular eight and nine groups have still-open cases at larger group sizes in this draft series.

## Prior work and what is new

- **Not new.** Rainbow palettes that merge to at most four classes: [Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856) (for exactly three classes of size n, Akiyama–Alon, HKV Theorem 5); merging rules: [HKV, §2 and Lemma 8](https://arxiv.org/abs/1602.02264); palettes with two heavy colors at k≥4: BRSZ Theorem 4.
- **New here.** The five-class terminal rainbow palettes at n=2p (p≥5) and at 9, 12, 15, 30 — open cases of the Kano–Suzuki conjecture (d=3, five colors) that are not reducible to Kano–Kynčl — and the single-heavy palettes at n=12 and n=30 for every k≥4. The rainbow supercell step is the r=d=3 case (no heavy color) of the marker argument of [02](02-prime-groups.md) with every threshold equal to q points instead of the greedy thresholds: a positive shortage would need every light mass at most q in a cell of 3q points, so zero markers force zero shortage; the caps are below p and sum to at most 3(p−1), as that argument needs.

## Reproducibility

The finite part of the proof is `checks/colorful-factor-switch-3d-counts-2026-12-05.py` (THEOREM-CRITICAL for the rainbow counts 9, 12, 15, 30 and the all-size counts 12, 30). It enumerates every five-class terminal rainbow palette (entries at most n, total 3n, the two smallest summing to more than n) and every triple of light sizes below n with sum at least 2n, with exact integer/rational arithmetic, and asserts that some listed first prime satisfies the stated test. Run `python3 checks/colorful-factor-switch-3d-counts-2026-12-05.py` from the project folder (standard library, under 0.1 s); expected output:

```
rainbow 9 {3: 2}
rainbow 12 {3: 3}
rainbow 15 {3: 9}
rainbow 30 {3: 76, 5: 4}
ordinary 12 {3: 51, 2: 2}
ordinary 30 {2: 616, 3: 164, 5: 5}
```
