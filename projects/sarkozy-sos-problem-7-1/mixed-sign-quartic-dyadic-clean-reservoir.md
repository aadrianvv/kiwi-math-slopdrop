# A dyadic reservoir with uniformly bounded clean bands

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

This replaces the consecutive tags in the [universal clean lift](mixed-sign-quartic-universal-clean-lift.md). In the isolated two-role model, the finite clean horizon can grow arbitrarily with a uniform count bound. The obstruction that remains is embedding the growing reservoir in the positive integers while retaining the old witnesses, and controlling crossings between different packets.

Let $`a,b>1`$ be coprime with $`a<b`$, and use two copies of each sign. For a finite base set $`E`$, take

```math
P_m=\{2^i-1:0\le i\le m\},\qquad Q_m=\{0\}\cup\{2^i:0\le i\le m\},\qquad m\ge1.
```

Use the actual labels

```math
X_{e,p}=bW+e+2bLp,\qquad
Y_{e,q}=aW+e+aL(1-2q)\qquad(e\in E,\ p\in P_m,\ q\in Q_m).
```

Choose $`L`$ much larger than the base constants and $`W`$ much larger than $`2^m L`$. All labels are positive and distinct. In an intended binary pair the fine coefficient in units of $`abL`$ is $`2j-1`$, where $`j=p+q`$.

## Exact parity and counts

Let $`F_m(j)=\#\{(p,q)\in P_m\times Q_m:p+q=j\}`$ and $`D_m=2^{m+1}-1`$. This function is zero off its support, is one at $`0,D_m`$, and is two at every other supported position. Indeed, two distinct powers give the two swapped witnesses at $`2^i+2^k-1`$. Two equal powers instead give $`2^{i+1}-1`$, matched by $`(2^{i+1}-1,0)`$, except at the upper boundary. The source at 0 is the unique bottom witness.

A full output with correct roles at band $`h`$ has value $`2(h-1)abL+n`$, where $`n`$ is the corresponding base output. Its fresh ordered count is

```math
(F_m*F_m)(h)\,R_E(n).
```

All represented positive targets at bands $`1\le h<D_m`$ are clean on these fresh contributions: positive binary indices satisfy $`1\le j\le h<D_m`$, where $`F_m(j)`$ is even. The central multiplier at $`h=1`$ is always four. For the isolated packet, every wrong-role full tuple has strictly negative coarse slope because $`a<b`$. As in the previous lift, if older labels lie at the constant scale, mixed tuples miss the displayed bands: any mixed coarse cancellation contains just one fresh matched pair and hence has odd fine coefficient, not the even coefficient of a band. None of these claims assert parity of off-band mixed outputs.

Going from $`m`$ to $`m+1`$ first adds a binary witness at $`j=D_m`$, from the new top $`P`$-tag with $`q=0`$. The new band first seen is therefore $`h=D_m`$. The old odd boundary is repaired, and all lower bands remain unchanged. The clean horizon has $`2^{m+1}-2`$ indexed bands (some empty), with $`2m+3`$ tags per base element in total.

## Uniform bound of 48

Write $`F_\infty=\lim_m F_m`$. Its support consists of indices $`j\ge0`$ such that $`j+1`$ has binary weight one or two, and every coefficient is at most two. To bound $`(F_\infty*F_\infty)(h)`$, count ordered decompositions of $`H=h+2`$ into two positive integers each having at most two distinct binary powers. The combined four-or-fewer powers can be obtained from the binary expansion of $`H`$ by reversing carries, splitting a power into two equal halves.

- Binary weight four: no splits are possible, and there are six ordered two-plus-two partitions.
- Weight three: six ordered one-plus-two partitions with no split; a single split has three possible origins and at most two partitions at each, because the two duplicates must be separated. Total at most twelve.
- Weight two: two partitions without splits; at most four after one split; at most five after two splits. For the last case, splitting both original bits gives one partition, and splitting either original bit twice gives at most two partitions per original bit.
- Weight one: splitting once gives one partition, twice at most two, and thrice at most two. For three splits, splitting both halves produces four equal bits, which cannot be partitioned; otherwise the two remaining equal bits must be separated.

Higher weight has no representation. Thus the product of the two weights $`F_\infty(j)F_\infty(h-j)\le4`$ gives the bound 48 for every band, every truncation. Equality holds at $`h=40`$ for $`m\ge5`$: $`H=42=32+8+2`$ attains all twelve partitions in the weight-three case, and none uses a summand 1. This is a uniform bound on the positive all-fresh counts, multiplied by $`\max R_E`$, even beyond the clean horizon.

## Why this is not yet an infinite construction

For fixed $`W,L`$, the new $`Y`$-tags move downwards, eventually producing nonpositive labels. For each desired horizon one can take a larger $`W`$, but this moves the earlier witnesses and does not give a single positive set in the limit. Simply assigning independent translations at each power cannot preserve the mechanism: if both witnesses $`(X_i,Y_k)`$ and $`(X_k,Y_i)`$ are to give the same binary value for every $`i\ne k`$, then $`aX_i+bY_i=aX_k+bY_k`$. A constant weighted sum allows only finitely many distinct positive pairs. An infinite construction would need a different matching of the witnesses, or a mechanism to hand off the boundary between packets without losing the uniform bound.
