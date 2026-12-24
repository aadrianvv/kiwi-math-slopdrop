# Exact dense nonaffine triangle-free binary rank-seven slice

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2l.md). Generation, deduplication and all 196 coefficient checks were replayed; see [REPLAY.md](REPLAY.md).

5 December 2026. Finite computer-assisted result. Every coefficient is strictly positive for every simple rank-seven nonaffine triangle-free binary matroid on 35–40 elements. There are no larger nonaffine matroids in this class, by Geelen's Theorem 1.4. This says nothing by itself about the affine class at those sizes.

## Exhaustiveness

[Geelen, Theorem 1.1 at k=7](https://www.math.uwaterloo.ca/~jfgeelen/Publications/aes.pdf) implies the existence of a five-circuit: absent a triangle and a five-circuit, a simple rank-seven binary matroid on more than 14 points is affine. Choose this five-circuit as F={1,2,4,8,15} in its four-dimensional span U. The other ten nonzero points of U are precisely the pairwise sums from F, so none of them is present.

In each nonzero coset of U, identify its point coordinates with a subset S of the 16 points of U by a linear section of the quotient. Triangle-freeness inside a coset requires that distinct elements of S never differ by a member of F. Exhausting the five- and six-subsets of the 16 points verifies that the largest such sets have size five and that the 16 maximum sets are exactly the translates of F. Among three distinct quotient cosets whose directions sum to zero, triangle-freeness is exactly the additional condition that the subset of one is disjoint from the pairwise sumset of the other two. These cases exhaust all possible triangles.

At 35 or more points at least two of the seven nonzero quotient slices have size five, since 5+5+6*4=34. Name those directions 1 and 2. At least one direction outside their span has a slice with at least four points: otherwise the total is at most 5+3*5+4*3=32. Name that direction 4. A linear shear from the quotient to U gives independent translations on these three basis directions. Thus the first two slices may be taken to be F itself and the third to be F or a canonical translate of a four-subset. The other four slices, at 3, 5, 6, 7, are generated in that order; at each step impose exactly the quotient-line conditions completed by the new slice. This lists a representative of every isomorphism class. Each listed set contains the pentagon and is therefore nonaffine.

## Exact checks

The generating script is [`nonaffine/enumerate_speyer_dense_pentagon_cosets.py`](nonaffine/enumerate_speyer_dense_pentagon_cosets.py) (run it as `python3 enumerate_speyer_dense_pentagon_cosets.py 35 OUTDIR`; the deduplicator is [`nonaffine/dedup_speyer_binary_hyperplane_incidence.cpp`](nonaffine/dedup_speyer_binary_hyperplane_incidence.cpp)). Exact colored point-hyperplane incidence canonicalization gives counts 13, 8, 3, 2, 1, 1 at sizes 35 through 40. The rank-seven integer cyclic-flat scorer [`nonaffine/score_speyer_dense_binary_quintic.cpp`](nonaffine/score_speyer_dense_binary_quintic.cpp) was run in each of the seven degrees on each representative. Total: 196 exact checks, with no negative or zero coefficient. At 40 points the coefficient vector is

```math
(32024,\, 482808,\, 2229376,\, 4564312,\, 4604965,\, 2219700,\, 400456)
```

The representative files (`canonical-35.txt` to `canonical-40.txt`) and score logs are in [`nonaffine/`](nonaffine/). The normalized representatives before deduplication number 39,899; 10,555; 2,090; 290; 25; and 1, respectively. No published classification or count of caps is assumed. The independent largest-slice-first variant in [`nonaffine/enumerate_speyer_dense_pentagon_cosets_greedy.py`](nonaffine/enumerate_speyer_dense_pentagon_cosets_greedy.py) is intended to lower the cutoff.
