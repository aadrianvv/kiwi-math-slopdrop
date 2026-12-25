# R007: removing compact endpoint errors without a union over cuts

This note is about the numerator, **not** an assertion that the ranked sharp equivalents have been fully formalized. Fix a Durfee side and temperature M. The two independent wings have geometric inventories X_i,Y_i with continuation exp(−i/M), and the signed raw cut is H_k = sum_i min(k,i)(Y_i−X_i).

## One omitted packet, all cuts

A packet [L,L+n) with n≤L contributes exactly k times sum_i(Y_i−X_i) at every k≤L, and exactly sum_i i(Y_i−X_i) at every k≥L+n. The two scalar second moments in the ordinary product law are at most 6M²/L and 6M²n, respectively. These are native theorems `left_exact`, `right_exact`, and `outer_packet_energy` in [ExactEndpointPacket.lean](KiwiLean/R007/ExactEndpointPacket.lean).

To condition, use the *local* marginal Q of the raw packet and its auxiliary sampler and its ordinary marginal P. Under the established packet L² domination, ∫F dQ ≤ K (∫F² dP)^1/2 for all nonnegative measurable F. For unnormalized wall selection K contains the wall probability, not its inverse. [ExactEndpointChargeBill.lean](KiwiLean/R007/ExactEndpointChargeBill.lean) applies this to the actual geometrical count and area. There is NO assumption that different omitted packets become independent after acceptance.

Consequently, by the triangle inequality, a union of dyadic packets starting at N contributes O(M/√N) in conditional first moment to the common omitted slope at every early k≤N. The geometric series is over 2^(-j/2). Similarly all packets up to εM give O(M√(εM)) to the common omitted numerator area at every k≥εM. These are simultaneous costs, not single-cut estimates multiplied by the number of cut tests.

## No possible atom at the minimum of the macroscopic cut process

Keep a compact segment of ranks (b,b+2N+w], choose 2N of order M with b+2N below every tested k, and expose every variable **except** the positive wing on the first 2N kept ranks. For any family of macro cuts or exterior deterministic wall corrections, the exposed deficit at cut k is some integer g_k depending on the remaining variables. Each true threshold becomes g_k+Z, with the *same* Z=sum_{i=b+1}^{b+2N} iY_i. In particular their minimum is min_k g_k + Z, irrespective of how many k are tested.

The lattice local upper bound for this consecutive independent geometric packet gives sup_z P(Z=z) ≤ C_b N^(-3/2), uniformly when (b+2N)/M stays bounded. Thus under the unconditioned law
```
P(u ≤ min_k H_k ≤ u+s) ≤ C_b (s+1) N^(-3/2)
```
for every integer u,s (s≥0). [ExactMacroMinPrice.lean](KiwiLean/R007/ExactMacroMinPrice.lean) proves the random-outside-threshold assertion. [ExactMacroPhysicalPrice.lean](KiwiLean/R007/ExactMacroPhysicalPrice.lean) pulls it back to the ORIGINAL unsplit retained Boltzmann wing and ordinary product of all outside data. Both law and cap weight are exact, not supplied as assumptions. The d-dimensional family of tested cuts has no place in the bound (except for the requirement that the block lie below them).

For compact right-end tests, the actual Gaussian wall law on the whole raw retained cap (including independent external seeds) costs at most a constant times the square root of that ordinary probability. Hence, after dividing the cuts by M^(3/2), the mass within δ of zero is O_a(√δ) plus a vanishing lattice term. This is applied to the cap event as a whole; the reserved packet is **not** assumed independent after wall acceptance. In particular this removes the need to assert absolute continuity conditional on every other coordinate after selection.

**Limitations.** The constants for cap domination depend on the retained logarithmic width. First hold the physical lower endpoint r>0 fixed when taking M→∞. Do NOT infer the same bound uniformly as r↓0 merely from that statement. For the limiting full macroscopic test one can instead fix a positive physical interval inside (0,a). A positive Gaussian direction in that fixed interval shifts every k≥aM by the same scalar. To pass to a conditional limit with the whole remaining right endpoint, one needs either the endpoint Markov/Gibbs conditional absolute-continuity property with respect to that interval given its neighbors, or an approximation with quantitatively uniform cap constants. Finite truncation identifies every compact test but by itself does not prove that the *untruncated* limiting minimum has no atom. Likewise the above does not price two simultaneous exact sizes in two-partition dominance. The one-partition temperatures approach to exact size is recorded separately in [R007-ONE-PARTITION-POOLED-DECONDITIONING.md](R007-ONE-PARTITION-POOLED-DECONDITIONING.md).
