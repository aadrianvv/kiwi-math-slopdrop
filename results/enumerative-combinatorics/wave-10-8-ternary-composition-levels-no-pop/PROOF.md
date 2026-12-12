> **ID:** `Wave 10.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2021
> **Target / Source:** [Yap–Wehlau–Zaguia, Electron. J. Combin. 28(3), P3.18, §8](https://arxiv.org/abs/2101.12061)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-10-8.md)

---

# No single partially ordered pattern counts marked ternary compositions

Draft answer to [Yap–Wehlau–Zaguia (2021), §8, question 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i3p18/pdf/#page=40): is there a POP whose avoidance set is in bijection with the levels in compositions with parts 1,2,3? Use the size convention of their binary theorem: permutations on [n] correspond to compositions of n+1 with a distinguished occurrence of two consecutive equal parts. In fact no fixed additive shift of n works. An entirely ungraded bijection of countably infinite sets would not be a counting question; a family of several POPs is also not asserted here.

**Theorem.** There do not exist a single finite partially ordered pattern P and an integer shift c such that its n-avoider count equals the number of marked levels in ternary compositions of n+c for all n≥1.

Let L_m count these marked levels at weight m, counting negative weights and weight zero as zero. Then L_1=0,L_2=1,L_3=2, and L_m is strictly increasing for m≥2: prepend one part of size one, preserving the distinguished pair, and note the all-ones composition with its *first* pair marked has no preimage. Any size of POP at least two has exactly one permutation avoiding it at n=1, so a shift c must give L_(1+c)=1, hence c=1. A one-element POP has no avoiders at any positive length and cannot match the eventually positive ternary counts.

Here L_2,L_3,L_4,L_5 are respectively 1,2,6,14. To see the count at 5 in particular, a marked pair of ones uses weight 2, and the compositions on either side contribute total weight 3, in 12 ways (the ternary composition counts at weights 0,1,2,3 are 1,1,2,4, so 4+2+2+4=12). A marked pair of twos contributes 2 more ways, and a marked pair of threes is impossible. The other three coefficients follow in the same way, equivalently from

```math
\sum_m L_m x^m=\frac{x^2+x^4+x^6}{(1-x-x^2-x^3)^2},
```

using the unique left and right compositions adjoining the marked pair.

The first three counts are 1!,2!,3!, and the fourth is below 4!, so the hypothesized POP must have exactly four positions. At that size its containments are precisely its linear extensions and therefore it would have exactly 24−14=10 linear extensions. A four-element poset with no comparable pair has 24; one comparison has 12. A poset with at least two distinct comparisons has at most eight extensions: if the two comparisons are disjoint, exactly a quarter of all permutations obey both (six); if they involve three elements, the required constraints form a chain (four) or a two-edge fork (eight). Additional comparisons only reduce the count. Ten is impossible, proving the theorem.

## Prior work and what is new

The question is item 2 of §8 of Yap–Wehlau–Zaguia, *Permutations avoiding certain partially-ordered patterns*, Electron. J. Combin. 28(3) (2021), P3.18 ([arXiv:2101.12061](https://arxiv.org/abs/2101.12061)). Their §4 gives a bijection between the avoiders of a four-element POP and marked levels in compositions of n+1 into ones and twos (OEIS [A045925](https://oeis.org/A045925), observed by Gao and Kitaev, [arXiv:1903.08946](https://arxiv.org/abs/1903.08946)); that two-part bijection is a baseline, not a result of this draft. The facts used here (avoiders of a k-element POP at length k are the permutations that are not linear extensions; the possible linear-extension counts of a four-element poset are 1, 2, 3, 4, 5, 6, 8, 12, 24) are elementary. New here: the negative answer for a single POP under any additive size shift, from the value 14 at weight five. The ternary sequence 0, 0, 1, 2, 6, 14, 32, 70, 149, … is not in the OEIS (checked December 2026), and no earlier treatment of the three-part question was found; this is a negative search result, not a priority certificate. The answer is specific to one POP and an additive shift; families of POPs and other size conventions are not covered.
