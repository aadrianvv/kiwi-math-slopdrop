# Paying the marked quintic's affine cube losses

4 December 2026. Working proof in binary rank seven, with no ground-size cutoff. This removes one of the two loss types in the marked reduction when a consistent order of the cube shores is available.

Let $`P`$ be 3-connected of rank seven, binary, with unique triangle $`T`$, and let $`p\in T`$. Let $`A\oplus B`$ range over all its spanning restrictions with $`p\in A=\mathrm{AG}(3,2)`$ and $`B`$ a 4-circuit. Suppose the elements other than $`p`$ can be totally ordered so that every element of $`A-p`$ is above every element of $`B`$ in each such restriction. This holds, for example, if there is only one possible cube shore containing $`p`$, or each possible 4-circuit shore avoids the union of the cube shores. Then every affine-cube loss at $`p`$ in the marked $`g_5`$ flag expansion can be paid by distinct positive flag occurrences. If the second loss type, the parallel hub, is absent, it follows that $`\Delta_5(P,p)\ge0`$, and hence $`g_5(P)\ge0`$ using the existing quintic drafts for $`P-p`$ and $`P/p`$.

## The deletion geometry

Orient the marked expansion on $`M=P^*`$, with $`N=M-p`$ and $`Q=N^*=P/p`$. In $`Q`$, the two shores of an affine-cube debt are $`C=A-p`$, a Fano plane, and $`B`$, a rank-additive 4-circuit. With $`F=E(N)-(C+B)`$, the terminal $`F`$ is independent and $`N/F`$ has exactly two connected components. The score for $`p`$ in $`M`$ is lower than every old score, while the scores on $`N`$ have the stipulated total order. All comparisons can be made generic.

The unique triangle condition implies that $`Q`$ has only one parallel pair, $`T-p`$, and this pair is disjoint from $`C`$. Indeed the nonzero noncube vectors in its four-dimensional span are the seven differences of pairs of cube vertices. Each is a difference of four pairs, and its presence in $`P`$ would give more than one triangle. Thus no other point of $`Q`$ can lie in the rank-three span of $`C`$, since $`C`$ is the full nonzero set there.

Consequently every $`b\in F`$ attaches to the $`B`$-shore in $`N`$: using primal ranks,

```math
r_N(F+B)-r_N((F-b)+B)=1+r_Q(C)-r_Q(C+b)=0.
```

At least one $`b\in F`$ also attaches to $`C`$. Otherwise all points of $`F`$ are in the span of $`B`$ in $`Q`$, and $`Q`$ is the direct sum of $`C`$ and the restriction to $`F+B`$, contradicting connectedness of $`P/p`$.

## All these debts can use the $`B`$-side receiver

Use the [independent-terminal geometry](speyer-independent-terminal-aggregate-receiver-geometry-2026-12-04.md), with common score boost $`t`$ on $`C`$ and zero boost on $`B`$. For each $`b\in F`$, the transverse curve away from finitely many score collisions is the graph

```math
x_b(t)=\max\{\alpha_b+t,\beta_b\}.
```

The two maxima come from the fundamental-circuit exchanges of that element with the corresponding shore. The $`B`$-support just proved means every $`\beta_b`$ is finite. At least one $`\alpha_b`$ is finite, and every finite one strictly exceeds the corresponding $`\beta_b`$ because all scores in $`C`$ exceed all scores in $`B`$. Thus at least one bend occurs at a strictly negative $`t`$. If a sender is live at $`t=0`$ and the graph leaves the cone before a negative bend, it exits via the $`B`$-side. Otherwise the balancing argument of the geometry lemma at a negative bend produces a boundary exit in that same fiber. Since $`t<0`$, any such exit is via the $`B`$-side. This uses the lemma's actual balancing proof, rather than a comparison for a fixed order of the singleton prefixes.

The receiving flat is $`R=F+B`$, preceded by singleton prefixes with final flat $`L=F-b`$ for some $`b`$. Its final ordinary factor is one: the local interval has binary rank two, its contraction by $`b`$ is parallel rank one, and $`b`$ is not a coloop by the $`B`$-attachment. The other points use both non-$`b`$ binary directions, so the simplification is a triangle and its free extension has top one. In $`M`$ the point $`p`$ is not spanned by $`R`$, because $`p`$ is not a coloop of the primal cube $`A`$. Thus it is inserted in the upper terminal, not in this ordinary interval. The old upper terminal is dual Fano of rank four on seven points, with rank-top zero; the new upper terminal is the affine cube of rank four on eight points, with top one. The receiver therefore contributes a positive unit in the marked difference.

## No double use of a unit

Fix a receiver $`R`$, its singleton-prefix flag ending at $`L`$, and an actual geometric occurrence. Any source has $`F=L+b`$; the nonpromoted shore $`C=E(N)-R`$ is fixed. Write $`W=R-L`$ for the five points comprising $`b`$ and its four-point shore.

If one potential source $`b`$ also attaches to $`C`$, it cannot share the receiver with any other source $`b'`$. In $`N/L`$, that $`b`$ lies in the span of $`C`$; in $`N/(L+b')`$, it is a nonloop in the distinct rank-additive component $`W-b'`$, which is impossible. Otherwise all competing $`b`$'s lie in the span in $`Q`$ of their $`W-b`$. Each $`W-b`$ is a 4-circuit in $`Q`$, so the binary sum of the five represented columns of $`W`$ is the column of any candidate $`b`$. Thus distinct competing $`b`$'s are parallel in $`Q`$, and the only possible competing pair is $`T-p`$.

Of these two parallel points never both send. To see this, the basis $`F\cup J`$ in the geometry lemma is dual to the minimum-score basis $`I=(C+B)-J`$ of $`Q|(C+B)`$. At a sender the boost needed at $`b`$ is the maximum score of the points of $`I`$ that occur in the binary expression for $`b`$, minus the score of $`b`$. This is the dual fundamental circuit exchange condition. If the competing mate $`b'\in B`$ is parallel to $`b`$, the greedy minimum basis expresses $`b`$ using only points whose scores are at most the score of $`b'`$: the greedy basis prefix at that score already spans $`b'`$. For the boost to be strictly positive, the score of $`b`$ must therefore be lower than that of $`b'`$. The opposite source has the reverse condition and cannot also be live. Hence every paid sender gets a distinct positive occurrence, as claimed.

The parallel-hub loss is not addressed here. Also, the shore-order hypothesis is not proved for every $`P`$. Either issue can be tested independently of this no-double-use calculation.
