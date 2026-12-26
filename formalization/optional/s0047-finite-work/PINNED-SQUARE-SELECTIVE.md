# A two-stage selective check for both Kronecker-square signs

This is an exact-integer reproducibility package, not a Lean theorem for degree 37 or 39. In the two pre-existing numerical residual supersets the first rule settles 3,972 of 4,283 targets in degree 37 and 8,307 of 8,749 in degree 39. The rule here settles the disjoint 311 and 442 exceptions respectively. A per-target certificate gives a sufficient inequality, not the exact multiplicity.

## Bound

Let N=n!, index the conjugacy classes by i, let Cᵢ be their sizes and zᵢ their centralizers, σ(i) the cycle type of a square, xᵢ the character of the prescribed (self-conjugate) source, and yᵢ that of the target. For every class q put α_q=Σ_{σ(i)=q} Cᵢ and ρ_q=α_q/C_q, the number of roots of each element in that class. Let H be a prefix of classes sorted by ρ, and J a prefix of the even classes sorted by floor(√zᵢ). With empty maxima interpreted as zero, define

    U₀ = Σ_{q∈H} α_q x_q² + (max_{q∉H} ρ_q)(N−Σ_{q∈H} C_q x_q²),
    L  = Σ_{i∈J} Cᵢ xᵢ² yᵢ − (max_{i∉J, even} floor(√zᵢ))(N−Σ_{i∈J} Cᵢ xᵢ²).

Then U₀ bounds the full twisted-source squared norm Σ Cᵢ x_{σ(i)}² by row orthogonality. L is a lower bound for the ordinary sum Σ Cᵢ xᵢ² yᵢ: x vanishes on odd classes, and column orthogonality gives |yᵢ|≤floor(√zᵢ).

Select any subset P of preimages of H, recording their values instead of paying a global absolute-value bound. Put t=Σ_{P} Cᵢ x_{σ(i)} yᵢ, u=U₀−Σ_{P} Cᵢ x_{σ(i)}² and v=N−Σ_{P} Cᵢ yᵢ². The full twisted sum T satisfies |T−t|²≤uv by Cauchy–Schwarz on the *omitted* classes. Therefore L>|t| and (L−|t|)²>uv imply positivity of both symmetric and alternating multiplicities (ordinary sum ± T)/(2N). Signed t is preserved in each record. The selected subsets P here are highest Cᵢ x_{σ(i)}² in H with nonzero x_{σ(i)}. Number of actual input values is the union, not the sum, of the prefix and selected read sets.

## Replay from the repository root

Set `D=formalization/optional/s0047-finite-work`. For degree 37 run:

    python "$D/sparse-source-envelope.py" 37 formalization /tmp/first37.json 1000
    gzip -dc "$D/pinned-square-bills37.json.gz" > /tmp/bills37.json
    python "$D/pinned-square-certificate.py" formalization /tmp/first37.json /tmp/checked37.json --replay /tmp/bills37.json

For degree 39 substitute 39 and use the original first-pass cap of 500 instead of 1000. The optional search mode (omit `--replay`) chooses a winning bill; verifying an existing bill evaluates only the selected source and target characters for that bill. Both modes enumerate partition cycle types for class sizes and square fibres, but neither stores a full original character table. Irreducible characters are computed by beta-number rim-hook removal. The summary records the digest of each *uncompressed* exact bill set and counts for the independently re-evaluated selected bills. These calculations are distinct from the original full-character comparison used in the near-column check.
