# Completion: a uniform restriction on the short-circuit union

> **Verification campaign (2026-12):** VERIFIED, prior-work credit added (group P2f) — [report](../../../review/reports/p2f.md)

**Theorem.** Let $`U`$ be the union of the circuits of a matroid $`M`$ whose sizes are less than $`r(M)`$. If the restriction $`M|U`$ is uniform, then every coefficient of $`g_M`$ is nonnegative. There is **no bound on the nullity of $`U`$** or on the number, overlaps, or lengths of its short circuits. This is different from, and complementary to, the earlier theorem for a short-circuit union of nullity at most two.

## 1. Induction and the mark

Induct on the number of elements. Loops and coloops give zero. Each component's own short-circuit union is a subset of $`U`$, so its restriction is uniform; use induction and multiplication if $`M`$ disconnects. Parallel deletion preserves rank and $`g_M`$, and the new union is a subset of $`U`$. A series contraction preserves $`g_M`$, and every new short circuit lifts to an old short circuit. When contracting a series element $`a\in U`$, all new short circuits thus lie in the uniform restriction $`(M|U)/a`$. When $`a`$ lies outside $`U`$, so does its series partner (a circuit cannot meet a cocircuit in one point), and the complementary hyperplane shows that $`a`$ is not in the span of $`U`$; its contraction leaves the restriction on $`U`$ unchanged. These preserve the induction hypothesis.

We can assume $`M`$ simple, cosimple and connected, with $`U\ne\varnothing`$ (otherwise paving). Write $`M|U=U_{s,u}`$. Since there is a short circuit, $`u>s`$, and its size is $`s+1<r`$. In fact every $`(s+1)`$-subset of $`U`$ is short and these are all short circuits of $`M`$. Choose any $`e\in U`$, set $`N=M\setminus e,\ K=M/e`$, and put $`U_0=U-e`$. The restrictions $`N|U_0`$ and $`K|U_0`$ are uniform of ranks $`s`$ and $`s-1`$, respectively. Every short circuit in either minor stays within $`U_0`$ (for contraction, lift to an old short circuit). Thus induction applies to both. If either minor disconnects, use the standard marked decomposition giving $`g_M`$ equal to the other minor. Assume both connected and apply the [signed mixed terminal identity](mixed-terminals.md). The rank statements also show that $`U_0`$ spans $`e`$ in $`M`$.

## 2. Defect-zero negative terminals are impossible

For a proper $`K`$-flat $`F`$, put $`q=r(N/F)`$ and $`\delta=r_N(F)-r_K(F)`$. A negative terminal requires $`N/F`$ disconnected, with $`q\ge2`$; at rank two defect zero has favorable sign. Suppose $`q\ge3`$ and $`\delta=0`$. There is at least one component $`A`$ of rank at most $`q-2`$, since a disconnected rank-$`q`$ matroid cannot have two components each of rank at least $`q-1`$.

Any circuit of $`A`$, joined to a basis of $`F`$, lifts to a circuit of $`N`$ of size at most $`r-1`$, with exact outside projection the given circuit. The lifted circuit is therefore short, lies in $`U_0`$, and **spans $`U_0`$** by uniformity of rank $`s`$ (all such circuits have size $`s+1`$). Each outside point of $`A`$ belongs to such a quotient circuit by coloop-freeness, so $`A\subseteq U_0`$, and $`F+A`$ spans all of $`U_0`$. No other component can have rank at most $`q-2`$: its points would also lie in $`U_0`$, hence in the closure of $`A`$ after contracting $`F`$, contrary to the component decomposition. Thus $`A`$ is the only small component, the remaining component has rank $`q-1`$, and $`A`$ has rank one.

But $`F+A`$ now spans $`e`$ as it spans $`U_0`$. Given defect zero, the mark is a nonloop after contracting $`F`$, and being spanned by the rank-one component $`A`$ makes it parallel to its elements. Contracting it creates loops in $`K/F`$, contradicting that $`F`$ is a $`K`$-flat. Therefore no such disconnected defect-zero terminal exists. All possible negative terminals, in every degree, have defect one.

## 3. One common support removes the defect-one negatives in every degree

At any defect-one terminal with $`q\ge2`$, a basis of $`F`$ together with $`e`$ contains a circuit through $`e`$ of size at most $`r-1`$, hence one of the uniform-core short circuits $`C\subseteq U`$. Its complement of the mark $`C-e`$ is an $`s`$-point basis of $`N|U_0`$. As $`F`$ is an old flat containing $`C-e`$, it contains **all of $`U_0`$**. In particular $`F+e`$ contains $`U`$ and has rank at most $`r-2`$; all circuits in it are short, hence live in $`U`$. Thus $`F-U_0`$ is a free factor in both $`N|F`$ and $`K|F`$.

Take the fixed cut $`S=U_0`$. The [aligned-interval lemma and banded displacement](aligned-intervals.md) exclude all negative cones simultaneously. The outer Chern cycle is effective on the braid fan, so every remaining transverse term is nonnegative. Degree one is beta deletion–contraction, and induction gives the theorem.

In fact the proof supplies all-degree marked deletion–contraction for every mark in $`U`$ under the stated connected-minor hypotheses, after ordinary simplifications.

## Prior work and what is new (verification campaign, 2026-12)

The **positivity** conclusion of this theorem already follows from known results, by the deduction recorded in the [register](README.md#prior-work-and-what-is-new-verification-campaign-2026-12): after simplification either $`s=1`$ (then $`U`$ is a parallel class and the simplification is paving, covered by [Wang, arXiv:2609.30597](https://arxiv.org/abs/2609.30597)) or $`s\ge2`$, and then no two disjoint cyclic sets with additive rank can both contain a short circuit, since two disjoint short circuits lie in the connected uniform restriction $`M|U`$. Hence every nonempty cyclic restriction of $`M`$ is connected, $`M^*`$ satisfies the hypothesis of [Fink–Shaw–Speyer v2, Theorem 1.5](https://arxiv.org/abs/2411.19521v2) ($`M^*/F`$ connected for every proper flat $`F`$), and nonnegativity of $`\omega`$ for every matroid ([Berget–Fink, arXiv:2412.11759, Theorem E](https://arxiv.org/abs/2412.11759)) gives $`g_{M^*}=g_M\ge0`$. What this note adds is the stronger **marked** statement of its last paragraph: the coefficientwise inequality $`g_M\ge g_{M\setminus e}+g_{M/e}`$ for every mark $`e\in U`$ with both minors connected.
