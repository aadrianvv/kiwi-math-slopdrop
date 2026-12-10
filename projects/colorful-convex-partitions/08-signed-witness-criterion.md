# Signed witness balancing without a prime-power restriction

For two remaining witness colors per cell, the signed-ray method only equalizes one real continuous functional. The recent fair-partitions theorem allows that functional together with d−1 additive measures for **any group count**, removing the prime-power restriction for the two-witness ray-packing class.

Fix n groups in dimension d. Keep exactly d−2 original heavy colors, each of size at least n, and let all remaining colors (light) have c_i<n and combined S≥2n. Set H=S/n−1≥1. Suppose thresholds h_i≥H satisfy two conditions:
- the adjusted whole-color caps ceil(c_i/h_i)−1 can be divided into two packets, each of summed cap at most n−1;
- the aggregate possible rounding loss sum_i (ceil(c_i/H)−1)(h_i−H) is strictly less than one.

Then the conjecture holds for this profile, with arbitrary group size.

## Proof

Smooth all point masses on a compact convex support. Apply the [Akopyan–Avvakumov–Karasev fair-partitions theorem, Theorem 7.1](https://arxiv.org/abs/1804.03057) with the d−1 measures given by total mass and each heavy color, and with one real continuous functional F. The theorem supplies n convex pieces equalizing all measures and F, with no restriction on n.

To define F, for each light color in a cell multiply its positive mass excess above h_i by the positive deficit below two of the cell's summed light masses capped at one. Use the resulting number with a positive sign for colors of packet one, negative for colors of packet two, and add. This is continuous on convex bodies along the equal-positive-total domain, and it can be defined by the same formula everywhere. At most one color contributes nontrivially in a cell: a deficient cell cannot have two colors each above one.

If all equal F values were positive, every cell would have a positive mark from packet one, violating its cap sum n−1, since a color can mark strictly over h_i at most ceil(c_i/h_i)−1 times. If all values were negative the other packet gives the same contradiction. Thus the common value is zero and every mark vanishes. The total and heavy balances give the light mass S/n in each cell. A deficient cell then has a unique overflowing light color, above H, and its shortfall is that color's mass minus H. In every deficient cell, zero marks bound that mass by h_i. The second hypothesis makes the aggregate shortfall strictly less than one, so [integer witness flow](README.md#two-common-elementary-steps) rounds exactly after taking limits. For each pair of convex regions use separating hyperplanes, pass to limits, then apply general position to obtain strict hull disjointness. A power diagram is not needed for this pairwise limiting argument.

## Examples and scope

With exactly three light classes of sizes B,x,y<n, total 2n+j, put B in one packet. If B=n−1, the other pair's caps either fit directly or exceed the budget by one with two positive remainders summing to one. Raise one threshold to drop one cap at cost less than one. This works for **arbitrary n and j≥0**.

If B=n−2 and j>0 is coprime to n, the same calculation from [prime-power ray packing](U8-prime-power-ray-packing.md) works for **arbitrary n**. If the pair exceeds the budget by two, raise both thresholds at total cost 2−H<1. If it exceeds the budget by one, the positive remainders sum to two and cannot both equal one by coprimality; use the cheaper threshold. These prove general families in every dimension with d−2 heavy colors.

At n=8 in the unresolved tight stock (6,5,5), j=0 and the necessary single cap reduction in this sign packing costs exactly one. The strict relaxation hypothesis does not include that stock.
