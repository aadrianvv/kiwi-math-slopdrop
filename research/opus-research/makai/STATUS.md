# Makai–Martini antipodal simplex conjecture — STATUS

AI-generated research draft, not peer reviewed.

**Verdict: SOLVED (disproved).** Seventeen pairwise antipodal triangles in R^6 (conjectured maximum 2^{6−2} = 16); hence the conjecture fails for
every k ≥ 2 and d ≥ k+4. Full proof and certificate: PROOF.md. Exact check: `python3 verify.py` (last line starts with `OK: 17 triangles in R^6`).

**Still open (not claimed):** segments, k = 1, d ≥ 4 (bound 2^{d−1}); codimension three, d = k+3, k ≥ 1 (bound 8).
The cases k = 0, k = d−1, and (k,d) = (1,3) are in the literature; k = d−2 is in the repository's earlier unrefereed notes and is not used in PROOF.md.

## Reformulation behind the search
Choose x_i in A_i. The family is a tensor M[i,j,l] = f_ij(x_l) in [0,1] with M[i,j,i] = 0, M[i,j,j] = 1, M[j,i,l] = 1 − M[i,j,l]. If all other
entries lie strictly between 0 and 1, the codimension of A_i can be taken to be the rank of the slice M[i,·,·]. So one searches for such tensors with
slice ranks t_i and Σ 2^{−t_i} > 1; a violation gives, by products with cubes, a violation of the conjecture.
`explore_ranks.cpp` does this in floating point (exploration only; not part of the proof). The pattern (2,2,3,3,3,3,4) worked and was then
rounded to the integer table of PROOF.md.

## Numerical evidence on the open cases (floating point, proves nothing)
* All t_i ≤ 3: strict families reach Σ = 1 (eight sets of codimension 3; also 2,2,3,3,3,3). For 3^9, 2,2,3^5 and 2,2,2,3,3,3 no solution was found; the best
  residual scales like the square of the imposed margin. This tests strict families only, not weak ones.
* Segments and points in R^4: strict families of eight segments exist (score 2·segments + points = 16), and no family with score 17
  was found (about 45 minutes of growing search, plus some 15000 attempts to add a point to eight segments). In R^5 the search only reached 26 of 32, so
  it says nothing there. A score above 2^n in R^n would refute the case k = 1 in R^{n+1}.

## Dead ends for a proof of the bound
* Packing by the regions {f_ij < 1/2 for all j} with uniform measure on ∩{0 ≤ f_ij ≤ 1}: the needed estimate "each region has share ≥ 2^{−t}" failed
  in sampling (shares down to about 0.4·2^{−t} for a ten-member family with t = 4, d = 10). For t ≥ 4 no such estimate can hold in general, by the counterexample.
* For the open cases, a proof has to use k = 1 or t = 3 essentially.
