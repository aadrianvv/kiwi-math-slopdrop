# Odd-order fixed points: vanishing and an exact compression theorem

Partial result toward [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568). Let d>1 be odd with d dividing n+2, write n+2=kd, and let T_d(k,m) count fixed points of the (2k)th promotion power at height m.

1. If d does not divide 3m then T_d(k,m)=0. This proves the predicted vanishing when d does not divide 3m. In particular it proves the entire vanishing regime d not dividing m for all odd d coprime to 3. If 3 divides d and d divides 3m but not m, the extra predicted vanishing for d≥9 is not covered.
2. There are nonnegative integers H_d(j,m), independent of k, such that
   T_d(k,m) = sum over 0≤j≤floor(3m/d) of binom(k,j) H_d(j,m).
   For j≥1 the coefficient counts fixed words on dj blocks under power 2j with *no empty blocks*. For m>0 put H_d(0,m)=0. In particular, for any fixed d,m the original infinite-in-width counting problem reduces to a finite set of widths bounded by 3m.
3. At heights m=1 and 2, the odd-order fixed-point identities are all proved. At order 3 their counts are respectively 2k and 2k². The other odd orders at these heights vanish.

## Double-arc decomposition and residual content

Use [Adenbaum](https://arxiv.org/abs/2308.08757), Proposition 7 and Definition 14, to encode bounded V(n)-partitions by partial multi-Kreweras words on s=n+2 blocks with m of each letter A,B,C. Ordinary promotion of the standardized words below is denoted P. Multi-word promotion is denoted Pro.

Adenbaum's Lemmas 18 and 20 say that the multiset of double arcs (coincident A–B and A–C arcs) rotates by one block, viewed as unordered pairs on a circle. Proposition 21 says deleting a double arc commutes with promotion, with the arc deleted at its rotated position after promotion. Deleting all double arcs therefore gives a double-free residual word u advancing under promotion; each deletion removes one of each letter. The decomposition is injective: the residual word and the multiset of double arcs reconstruct the original, by putting an A at the earlier endpoint of each pair and both B and C at the later endpoint.

By Lemma 22 (and its proof of the content rotation), for the residual word the block-size list rotates by one and the standardized ordinary word advances by P raised to the old first block size. The standardized word and the residual block sizes determine u. A block in the original word is empty exactly if both its residual block size and its double-arc endpoint incidence are zero. Hence the empty-block indicator rotates as well.

## Vanishing

In a Pro^(2k)-fixed word, the multiset of double arcs is invariant under rotation by 2k, of order d. Every orbit of an unordered pair of distinct endpoints under this rotation has size d: a stabilizer can only act trivially or interchange the two endpoints, and an odd-order rotation has no nontrivial interchanges and fixes no individual block. Thus the number of double arcs is divisible by d. The residual block sizes are constant on the same d-element rotation orbits, so the residual length, three times the number of remaining A's, is divisible by d. Adding back the deleted letters gives d dividing 3m.

## Compression

The rotation by 2k on dk blocks has orbits exactly the k residue classes modulo k, since d is odd. The nonempty block positions of a fixed word are consequently determined by j selected residues modulo k. Delete the empty blocks and number the remaining ones in order; one obtains a valid word on dj blocks, all nonempty. To see the fixed condition is preserved, compare the two reconstruction data above:

* The cyclic order of endpoints is unchanged. On the surviving blocks, rotating by 2k corresponds to rotating by 2j in the compressed circle, since the selected positions repeat every k blocks.
* Standardization of the double-free residual retains just the same blocks in the same relative order; empty blocks have no letters and do not affect the nested order within any block. Its ordinary promotion exponent for 2k steps is the sum of residual sizes in the first 2k original blocks, because residual sizes rotate. This is the sum in the first 2j compressed blocks. The rotated residual size vectors agree on surviving blocks.

These same facts work in reverse. For each chosen j-element residue set, inflate the compressed word by inserting empty blocks in the prescribed places in each of d periods. The bump matchings do not change under increasing relabeling of the occupied blocks. After 2k promotions the empty places return to their old locations, and both reconstruction data agree with their originals by the 2j-fixed condition. Thus compression and inflation are inverse at each chosen residue set. Finally dj≤3m because each occupied block has at least one letter. This proves the binomial-basis formula.

## Heights one and two

The only possible odd order is d=3 by the vanishing result. There are no double arcs because their number is a multiple of 3 and at most m.

* For m=1, j=1 and the compressed three blocks are singletons. The standardized words ABC and ACB are both fixed by ordinary promotion squared, so H_3(1,1)=2.
* For m=2, j=1 or 2. At j=2 the compressed six blocks are all singletons. The four length-six Kreweras words fixed by ordinary promotion to the fourth power are AABBCC, AACCBB, ABACCB and ACABBC. The list is checked directly by the ordinary promotion rule (a short exact replay follows in check_kreweras_small.py). Thus H_3(2,2)=4.
* At j=1 there are three blocks each of size two. There are exactly the same four candidates for their standardizations, by Lemma 22 and there being four letters in the first two blocks. Only the first two begin with AA, as required in the first block. Both give valid words AA|BB|CC and AA|CC|BB, without double arcs, so H_3(1,2)=2.

Hence the counts are 2k and 2k+4 binom(k,2)=2k², matching the corresponding evaluations in V-POSET-ODD-EVALUATIONS.md.

## What remains

For odd d≥5, positive predicted counts with d dividing m and the extra predicted zeros with d dividing 3m but not m are not counted by this argument. Nor is order 3 at m≥3. The compression theorem isolates the packet-counting problem in the fully occupied quotient. It does not assert a proof of the original conjecture.
