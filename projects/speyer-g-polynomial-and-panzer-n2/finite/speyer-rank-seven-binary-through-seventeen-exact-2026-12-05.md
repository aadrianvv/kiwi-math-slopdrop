# Exact binary rank-seven coefficient check through seventeen points

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2l.md). Every catalogue through 16 points and the 17-point rank-five and rank-six slices were regenerated and rescored in review. The 17-point rank-seven slice was replayed only on one generation shard in 256; see [REPLAY.md](REPLAY.md).

5 December 2026. Finite, computer-assisted proof, with no triangle restriction. Every coefficient is nonnegative for every binary matroid of rank or corank **seven** on at most 17 elements. The new rank-seven, 17-element slice includes **3,622,591** three-connected isomorphism classes. This does not imply full rank-seven positivity at arbitrary size, or the same bound for nonbinary matroids.

## Exact covering list

The construction continues the 16-point catalogue. By Tutte's wheels theorem a 3-connected nonwheel at rank seven on 17 points has a 3-connected deletion of rank seven or a 3-connected contraction of rank six. A wheel has an even number of points, so there is no wheel exception here. Thus taking every simple binary extension from both parent types (dualizing the contraction parent before extension and dualizing back), then exact canonicalizing and deduplicating, covers all cases. Parent data through 15 points independently match the published [Chun–Mayhew–Oxley table](https://arxiv.org/abs/1501.00327). Parent rank-seven at 16 has 568,593 classes; parent rank-six at 16 has 27,135.

The 16 generation shards canonicalize colored circuit-incidence graphs with exact [nauty](https://pallini.di.uniroma1.it/) and then normalize the resulting ordered representations on their greedy bases. Exact sorting and deduplication produces the 3,622,591 lines. The attestation includes the SHA-256 of the completed sorted file, the per-shard output counts, and the complete coefficient logs. The 171 MB full list is reproducible with the supplied source and parent files; it is not embedded in this compact replay bundle.

All eight score shards evaluated all coefficients by integer cyclic-flat chain sums and Ferroni words. The coordinatewise minima in degrees one to seven on the new 3-connected slice are

```math
(24,112,218,218,119,32,0).
```

No coefficient was negative. Exact 1-sum, 2-sum, duality and series/parallel identities extend this to matroids with lower connectivity; a proper 2-sum at rank seven has smaller factors of rank at most seven, so uses only the verified smaller-size boundary. This result is independent of the recent conditional rank-seven proof drafts.

Sorted catalogue file digest:

172cc8319451a6035081209c3c7a8d151c54aa98011a4fd5337dbd65524b5761  speyer-binary-catalogue-17-7.txt

## Completion of the lower-rank slices

The separate 17-point 3-connected rank-five and rank-six slices have 128 and 68,454 representatives respectively, all checked exactly without negatives. Lower rank cannot be simple on 17 points over $`\mathbf F_2`$. Thus the finite result covers **rank or corank at most seven through 17 elements**. The rank-five minima are $`(36,190,343,254,66)`$ and rank-six minima are $`(36,180,363,320,130,20)`$. Rank-eight/corank-nine at 17 is not implied by this run.
