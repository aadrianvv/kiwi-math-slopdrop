# Antepenultimate nonnegativity in balanced matroids with connected tight-prefix contractions

**Theorem.** Let (M) be connected of rank (r\ge3) on (2r) elements, admitting two disjoint bases. Write (d(X)=2r_M(X)-|X|). Assume (M/F) is connected for every proper flat (F) with (d(F)=1) whose restriction is uncrowded (every nonempty subset of (F) has strictly positive deficit). Then (g_{r-2}(M)\ge0). It is enough to require the connectedness for first flats with nonzero contributions in the two-basis computation. The proof uses the previously established deficit-two packet identity and turns the deficit-one packet sum into a positive reserve *after* balanced-component cancellations, not before.

## 1. Set-up and the deficit-two debts

Use the disjoint bases (I_1,I_2) as initial greedy bases of superincreasing displacements, and add their FSS flag sums. These bases cover (E), so (d(X)\ge0). A nonzero contributing first flat must have (d(F)=1): (A(M|F)=\omega((M|F)^+)>0) gives (d(F)le1); if (d(F)=0), both first shifts are saturated and their two-ray weights vanish. In the deficit-one case (M|F) is uncrowded and (A(M|F)=1). There is exactly one basis deficient at (F), denoted (I=I_F); the other gives zero, and its sole loser under boosting (F) is denoted (e_F). The terminal deficit is at most two and may be zero only with both geometric weights zero.

Use the [deficit-two packet identity](deficit-two-packets.md) for all (d(H)=2) terms. Each packet has full base (L) and a fixed partition of exterior positive-excess components. If their number is one the packet is nonnegative. If it is two, they have excess one each; write them (B,C) as needed. At least two removable balanced chunks make the packet vanish. Only the following debts remain:

- **No removable chunk.** At (L) the debt weights are the genuine two-ray weights (m(F,L)) over the maximal tight blocks (Fsubset L), with the common factor (\omega(B)\omega(C)). Each (X=(M|L)/F) is strictly uncrowded of deficit one and has (A(X)=1).
- **One removable chunk (D).** Let (L_0=L-D). Canonical old tight blocks are preserved with their deficiency color and their loser (e_F), and (e_F) cannot be in (D), by the packet lemma. New tight blocks are contained in (D). For each basis, the total subtraction for the first entrant in its H-sweep is (\binom{d_H^I}{2}), the same at (L_0) and (L), because the tight blocks partition the swept set. Hence the net debt (W(L)-W(L_0)) is a sum over just the new blocks (F\subseteq D) of

```math
d_L^{I_F}-\mathbf1[e_F\notin L].
```

  These numbers are nonnegative, and these first flats again satisfy the strict deficit-one lower-interval conclusions at (L).

For either kind, the candidate receivers are (R_1=L+B) and (R_2=L+C), of deficit one with connected remaining exterior. For the deficient basis at (F), their geometric weights sum to

```math
m(F,R_1)+m(F,R_2)=d_L^I-\mathbf1[e_F\notin L].
```

Indeed each deficit-one receiver's weight is (d_{R_j}^I-\mathbf1[e_F\notin R_j]), by the two-sweep formula at first deficit one; if (d_{R_j}^I=0) its unique F-loser cannot be outside the receiver (it would also be a receiver drop). The two receiver rank deficits sum to (d_L^I), and the outside indicators sum to the indicator of being outside (L). This provides geometry for each debt unit, with at most one unit to each receiver for the given pair ((L,F)).

## 2. Positive reserves for the deficit-one terminals after cancellation

Fix a first flat (F) and an excess-one terminal component (B). Work throughout in (M/F), connected by hypothesis, with receiver ground (Q=E-(Fcup B)), so in original labels (R=E-B). Consider the [full-loss Higgs cut](../inputs/ray-and-full-loss-cut.md#2-the-full-loss-cut) against (B) on (Q); its marked extension specializes (Q^+). The deficit-one terms with this first flat and this positive component have exterior (B) plus some strictly balanced components. Sum their ordinary factors (A((M|H)/F)) by the top cells of their own induced specialization, then lift them to (Q^+) by appending the balanced components unchanged. The [universal top-cell lifting](../inputs/receiver-lifting.md) applies in the connected ambient matroid (M/F).

At a fixed receiving top cell, the possible appendable balanced subsets of its exterior components are a full Boolean family. This is precisely the active-cut-lattice argument of the [Boolean-cell lemma](../inputs/boolean-lifted-cells.md); its proof of downward/union closure uses rank and modularity, not whether the selected components have positive or zero excess. The geometric weight is constant on that Boolean family: the deficit of (H) in each original basis is unchanged by appending a balanced component (both original bases meet it in its exact contracted rank); and (e_F) is never in any balanced removable component, because the two disjoint bases of (M/F) omit just (e_F) and must each span such a component after contracting (H-F). Thus the signed sum on the Boolean family is zero if there is any appendable balanced component, and (m(F,R)) times the lifted cell weight otherwise. The factor (\omega(B)) is common. This proves positivity for these deficit-one groups and identifies the actual uncanceled cell reserve.

## 3. The lifted debt cells survive the deficit-one cancellation

Take a charged unit at ((F,L)) and a designated receiver (R=L+C), with (B) the other exterior component. In the ambient matroid (M/F), source (X=L-F) is in the receiving full-loss cut against (B), is strictly uncrowded of deficit one, and has (A(X)=1). As before, specialize (X^+) in the induced cut and lift each of its nonzero interior top cells to (Q^+) by appending (C). All original local components are balanced, and (C) is the sole component of positive excess in the lifted cell. This uniquely recognizes (L) and the original local cell, so different sources for the same receiver and first flat do not collide. The lifted cell weight totals (\omega(C)), the portion of the debt left after multiplying by the fixed receiver (\omega(B)).

Suppose such a lifted cell had an appendable balanced component (D'). It is disjoint from (C) and avoids the marked component, so (D'\subseteq X). The flat (S=Q-D') and the original (X) are both active cut labels on the cell. Their intersection (Y=X-D') is then active in the cut and they are rank-modular. From (r(X)+r(S)=r(Q)+r(Y)) we get that contracting (Y) gives on (D') the same total rank as contracting (S), and on (C) the same total rank as contracting (X). The strong quotients therefore preserve the indicated matroids, and the two pieces separate by rank additivity. Full loss against (B) at (Y) shows that in (M/(F+Y)) the two positive components (B,C) are unchanged and balanced (D') splits off. Thus (L-D') is a terminal of the original deficit-two packet with the same positive partition, and (D') is one of its removable chunks. This is impossible in a packet with no such chunk. When there is one chunk (D), the charged first flat (F) lies inside (D), whereas (D') is disjoint from (F), also impossible.

So every lifted debt cell is one of the uncanceled positive cells of §2. Distinct unit slots are independent copies of that reserve. Paying the deficit-two debts leaves a nonnegative remainder, proving the theorem.
