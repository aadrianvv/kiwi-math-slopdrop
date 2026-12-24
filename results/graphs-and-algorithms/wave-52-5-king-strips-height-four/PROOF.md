> **ID:** `Wave 52.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Allikvere (2026), strong product king strips P_4 ⊠ P_n (arXiv:2607.28813)](https://arxiv.org/abs/2607.28813)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check_king_fold.py`](checks/check_king_fold.py), [`checks/verify_finite_clumsy_l.py`](checks/verify_finite_clumsy_l.py), [`checks/verify_king4_exact.cpp`](checks/verify_king4_exact.cpp), [`checks/verify_king4_upper.py`](checks/verify_king4_upper.py), [`checks/verify_king_no_three.py`](checks/verify_king_no_three.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/KING-STRIP-FINITE-STATE.md`](supporting/KING-STRIP-FINITE-STATE.md)
> **Scope & Prior-Work Credit:** Corrected scope: strong product (king strip) P_4 ⊠ P_n, NOT Cartesian P_4 x P_n. Allikvere (2026) covers height 3 and finite height-4 data; retained scope is the all-width-4 formula.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-52-5.md)

---

# The exact multiset dimension of height-four king strips

> **Editorial precision note (2026-12-09 review):** Height-four king strips are the **strong product** $`P_4 \boxtimes P_n`$ (not the Cartesian product $`P_4 \times P_n`$).

## Theorem

The explicit question at the end of §19 of [Allikvere, *The Multiset Dimension of Graphs: Extremal Values and King Grids* (2026)](https://arxiv.org/abs/2607.28813) is answered as follows. Put f(n)=dim_m(P_4 ⊠ P_n). Then f(4)=6, f(5)=f(6)=f(7)=f(8)=5, and for **every n≥9**

```math
f(n) = \lfloor n/3\rfloor + 2 + [n \equiv 1 \pmod 3].
```

Thus the nonmonotone steps at widths 10, 13, 16, … continue indefinitely, although the limiting ratio is exactly 1/3. The previously reported finite cases in the source are credited. By symmetry the height-three theorem there gives f(3)=5. For completeness, f(1)=1 since the graph is a path, and f(2)=infinity: each two-vertex column along the longer axis is a true twin pair, so exactly one landmark is necessary in each; marked vertices in reflected columns then have identical profiles. The general rectangular value question remains open. See KING-STRIP-FINITE-STATE.md for the arbitrary fixed-height companion.

## Same-column necessary condition

Encode column x by a four-bit landmark mask B_x, using zeros outside the board. Distances of vertices (x,y) to landmarks at horizontal distance at least three are independent of y. More precisely, for distances d≥4 the histogram is independent of y; the multiplicity at distance three is fixed by the total number of landmarks and the bins 0,1,2. Thus two vertices of the same column have identical full profiles iff their three-bin profiles for distances 0,1,2 agree.

For each x this condition can be evaluated from the five masks B_(x−2),…,B_(x+2). Denote a window good if the four three-bin profiles for its center column are distinct. Copies of this finite predicate give 65,536 transfer states consisting of the last four four-bit masks. The legal arc appends a fifth mask exactly if the resulting window is good; its cost is the population count of the new mask. There are 844,416 arcs. Start with two exterior zeros and any two board masks, pay for the two board masks, and after the board masks require the two successive legal zero-padding arcs. Then the accepted sequences are exactly the sets satisfying all same-column tests, including the end columns.

## Lower bound: exclude symmetric cheap patterns

Track an additional two-bit flag telling whether the prefix still matches the corresponding prefixes of either of the two six-periodic sequences

```math
(1,0,0,8,0,0)^\infty,\qquad (8,0,0,1,0,0)^\infty.
```

Update the flags when each new actual board mask is appended, using the current position mod 6; exterior padding does not change the flags. A sequence with neither flag is called deviant. If n≡1 (mod 3), a nondeviant mask sequence cannot resolve the grid. For n≡1 (mod 6) it is preserved by reflection of the columns, and for n≡4 (mod 6) by simultaneous reflection of both axes. Both automorphisms move some vertices, preserving the landmark set as a set, which forces equal distance multisets for a moved pair.

The exact finite transfer in `checks/verify_king4_exact.cpp` uses integer minimum costs at all 4×65,536 labeled states. It verifies:
- At 24 and 30 actual masks the complete cost vector repeats with an additive cost 2 on every finite entry and the same infinite entries.
- For each width 9 through 29, the minimum over the accepted states is floor(n/3)+2 when n≠1 (mod 3). If n≡1 (mod 3), the minimum restricted to the deviant accepted states is floor(n/3)+3.

The flag phase, transition rule and acceptance predicates repeat after six masks. Since the transfer is min-plus, adding 2 to every finite entry commutes with the transfer. Hence the vector equality at 24 and 30 implies it at every subsequent pair t,t+6; in particular this is a finite certificate for a lower bound at *all* widths n≥9, not extrapolation from the first 30 widths. Every actual resolving set is accepted and in the exceptional residue must be deviant, by the above symmetry argument.

## Upper bound: repeatable witnesses and far echoes

For widths 15–20 use the masks below; `checks/verify_king4_upper.py` reproduces them, checks exact distances, and records the stated cut and continuation.

| n | Masks (0 empty, 1 row 0, 8 row 3, 2 row 1) | Cut after this many masks | Insertable six masks |
|---:|---|---:|---|
| 15 | 1 0 0 8 8 0 0 1 0 0 8 0 0 1 1 | 8 | 0 0 8 0 0 1 |
| 16 | 1 1 1 0 0 8 0 0 1 0 0 8 0 0 1 1 | 6 | 0 0 1 0 0 8 |
| 17 | 8 0 0 1 0 0 8 0 0 1 0 0 8 0 0 1 1 | 5 | 0 8 0 0 1 0 |
| 18 | 8 0 0 1 1 0 0 8 0 0 1 0 0 8 0 0 1 1 | 8 | 0 0 1 0 0 8 |
| 19 | 1 2 8 0 0 1 0 0 8 0 0 1 0 0 8 0 0 1 1 | 6 | 0 0 8 0 0 1 |
| 20 | 1 0 0 8 0 0 1 0 0 8 0 0 1 0 0 8 0 0 1 1 | 5 | 0 1 0 0 8 0 |

Each insertion is a legal length-six cycle at precisely the four-mask state encountered at the cut, costing 2. Thus it preserves all same-column tests and realizes the required costs for each residue, even after arbitrarily many repetitions.

For cross-column tests, the first and last masks stay nonempty, and hence the maximum distance of a vertex in column x is max(x,n−1−x) for these widths. A cross-column collision must be between x and z=n−1−x. Write s_x for column population counts, and take t to be the *earliest* mirror mismatch s_t≠s_(n−1−t); here t is 1 or 2 in every listed base and is unchanged by the inserted masks. Set q=n−1−t. For x<z, the shell of distance d=q−x is at least 4 (this also holds after any length-six insertions). Its distance counts differ at x and z: the contribution of the mismatch A_q=s_q−s_(n−1−q) is accompanied only by A_(2x−q)=0, since 2x−q<t and t was first. At d≥4 each histogram bin is exactly the sum of population counts of the two columns at horizontal distance d, without same-column or vertical corrections. Therefore the mirror pair cannot collide. This proves these constructions resolve for every n≥15. The verifier includes explicit witnesses at n=9,…,14 and independently enumerates every smaller landmark set for widths 4–8, reproducing the remaining exact values.

## Reproduction and status

Compile `checks/verify_king4_exact.cpp` with C++17 and assertions enabled; the min-plus replay is exact integer arithmetic. Run `checks/verify_king4_upper.py` for direct small-case and splice verification. The nearby known height-three result uses a different local transfer: here the floor slope is 1/3, and it is global reflection symmetry of the two cheapest periodic candidates that enforces the increased exceptional residue cost. No assertion relies on enumerating larger and larger boards to guess optimality.

Initial source-ID, height-four exact phrase, proof repository (public formalization and preprint searches), and internal archive comparison found the explicit open target and finite data in Allikvere, but no matching all-width classification. We do not claim independent external checking or absolute priority.

## Prior work and what is new (verification campaign)

The question is the one left open at the end of §19 of Allikvere, arXiv:2607.28813 (v1, 30 July 2026): "Determining $`\dim_m(P_4 \boxtimes P_n)`$ exactly appears to require new ideas and is left open." That paper gives the values for $`4\le n\le 18`$ capped at 6 (row: 6, 5, 5, 5, 5, 5, 6, 5, 6, >6, 6, >6, >6, >6, >6), the bounds $`\lceil n/5\rceil \le \dim_m(P_4\boxtimes P_n) \le n`$ (Theorem 1.4), and the height-three value used for f(3). O. Zelenskiy, I. Kovalska, V. Darmosiuk and Y. Smorzhevsky, *On the multiset dimension of rectangular king grids* (Zenodo record 23509363, created 20 October 2026), prove $`\dim_m(P_h\boxtimes P_n)\ge\lceil n/(h-1)\rceil`$ (their Theorem 1.1), which for h = 4 is already the lower bound $`\lceil n/3\rceil`$ with the correct slope 1/3, and that three landmarks never suffice (their Theorem 1.2); they do not determine the height-four row. Reducing a fixed-height strip to a finite min-plus transfer over column masks is the method Allikvere uses for height three. What this writeup adds: the exact value $`\lfloor n/3\rfloor+2+[n\equiv1 \pmod 3]`$ for every n ≥ 9, i.e. the exact additive constant and the permanent residue-1 excess, by a finite certificate (same-column automaton with periodicity at 24 and 30 masks, plus the reflection argument excluding the two periodic cheap words) and explicit spliceable constructions. A search in December 2026 (arXiv, Zenodo, web) found no earlier exact formula for this row.

## Reproducibility (verification campaign)

The lower bound for n ≥ 9 rests on `checks/verify_king4_exact.cpp` (THEOREM-CRITICAL): the local-minimum and deviant-minimum values for 9 ≤ n ≤ 30 and the +2 repetition of the full cost vector between 24 and 30 masks. The upper bound rests on the explicit witnesses and splices in `checks/verify_king4_upper.py` together with the cross-column argument above (the script checks bases and up to five splices directly; the argument covers all further splices); the values f(4), …, f(8) rest on the exhaustive enumeration in the same script. `checks/check_king_fold.py` and `checks/verify_king_no_three.py` concern the supporting file only; `checks/verify_finite_clumsy_l.py` is only used as a library (its `solver` function) by `verify_king_no_three.py`, and its own command-line modes (`upper`, `1`, `2`, `3`) are not used by this entry or its supporting file.

```
g++ -std=c++17 -O2 -o verify_king4_exact checks/verify_king4_exact.cpp && ./verify_king4_exact   # ~0.4 s; prints n=9..30 lines and the repetition line
python3 checks/verify_king4_upper.py                                                            # ~0.2 s; ends "short witness 14 6"
python3 checks/check_king_fold.py                                                               # ~20 s; supporting file
python3 checks/verify_king_no_three.py '(> M N)'                                                # ~90 s; prints (-1, '') = UNSAT; needs the Z3 shared library under the name libz3.so.4 on the loader path
```

Do not compile with `-DNDEBUG`: the checks are `assert` statements.
