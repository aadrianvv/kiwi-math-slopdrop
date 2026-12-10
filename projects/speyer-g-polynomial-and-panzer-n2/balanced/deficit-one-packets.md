# Deficit-one balanced terminal packets are always nonnegative

Fix two complementary greedy bases as in the [deficit-two packet lemma](deficit-two-packets.md). For every terminal H of deficit one with nonzero terminal top product, there is exactly one positive-excess component B (excess one); group by it, with full base R=E−B. All additional components are balanced of positive top and hence strict and of top one.

The deficit-one full-loss cut for fixed B on R has the same removable-chunk structure as the deficit-two case. The chunks are pairwise disjoint and every subset can be removed, with nonempty remainder (R has odd size). For overlapping distinct chunks, the union of their complementary flats would have deficit at least two by strictness of the partial quotient, so submodularity gives intersection deficit at most zero. Global nonnegative deficit and the even parity when the intersection has deficit zero force modular equality, contradicting minimum deficit one in the full-loss cut. For disjoint chunks intersect the complementary flats; since the remainder has odd size, it has deficit at least one, so equality and modularity follow. This gives the Boolean group and its signs.

Write H0 for the base when all chunks are omitted, and H_U for the base after subsets U of chunks are added. Then for the combined unsigned terminal weight,

```math
W(H_U) = c_0 + \sum_{j\in U} c_j,\qquad c_j \ge 0.
```

Consequently the signed group is the positive exterior top coefficient times c0 if no chunk, c1 if one chunk, and zero otherwise.

## Why the weights are affine even when H has saturated subsets

All contributing first flats F are strict of deficit one. Their deficient basis is unique; for a deficit-one terminal its geometric weight is one precisely when it shares the terminal's deficient basis and its sole F-sweep loser lies inside H. This terminal colour is unchanged by appending balanced components. Its weight is otherwise zero. The first ordinary factor is one; the second is (A((M|H)/F)) with balanced argument.

In a balanced matroid with no negative deficit, the minimal nonempty deficit-zero sets are the disjoint circuits of its diagonal Dilworth truncation. By the [balanced-interval word count](AUDIT.md#a-two-disjoint-bases), the ordinary factor is zero unless there is just one such circuit, in which case it is that circuit’s matroid rank.

Call a chunk C attached to F if (r(F+C)=r(F)+r_{M/H_0}(C)); then C is a direct summand in (M/F). We classify the first-flat terms in any H_U:

1. **F meets but does not contain H0.** Its intersection F0 with H0 is strict of deficit one. All its exterior pieces must be whole selected chunks, attached to F0, since the rank lower bound from contraction by H0 has to be sharp. It must include *every* selected chunk attached to F0 to be eligible. Otherwise a left-over attached chunk is a separate balanced circuit, in addition to the nonempty balanced interval H0/F0 with its own deficit-zero subset (or a worse crowded subset). After attaching all such chunks, the remaining appended chunks create no new minimal deficit-zero set in the second interval: a mixed deficit-zero set already contains an old deficit-zero part, and an exterior-only deficit-zero union would be an attached chunk. If the old second interval had a negative deficit or multiple circuits it still has them after append. Therefore the eligible old terms lift uniquely, with their ordinary factors unchanged. Their colour and unique F-loser are preserved because the attached chunks are balanced direct summands; the loser is absent from every omitted balanced component, so their geometry is unchanged.
2. **F contains H0.** This is possible only if H0 is strict, and the first flat consists of H0 plus some selected chunks. The remaining second interval is a direct sum of the other selected balanced chunks, with A positive only if exactly one remains. But then the sole F-loser cannot be in that remaining balanced component, so the geometry is zero.
3. **F is disjoint from H0.** It lies entirely in one selected chunk, properly. Rank lower bounds force this because a whole chunk has strict ambient rank lift, and two proper nonempty pieces have total quotient deficit at least two. Such an F cannot attach to any other chunk: contraction by H0 retains its own rank, but a whole different chunk has positive rank loss upon contracting H0, and rank loss increases with inclusion. Thus the second interval's ordinary factor is independent of every other optional chunk by the preceding minimal-deficit-zero-set argument. The geometry is also independent of them: the F-loser cannot be in an absent balanced component and the terminal colour stays fixed. These terms account precisely for the nonnegative additions c_j.

The old term sum is c0. This proves affinity and balanced-component cancellation in deficit one even when the first contraction disconnects..
