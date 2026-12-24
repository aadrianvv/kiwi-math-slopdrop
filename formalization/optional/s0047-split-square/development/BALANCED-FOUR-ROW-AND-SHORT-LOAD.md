## Actual balanced short arm, unbounded size

`Shape.ArmPacket.balanced_short_support` states that for any shape of degree `r` with at most four rows, if `r` is odd or each row length is even, it occurs in the actual square of the balanced two-row Specht module at that degree. The conclusion supplies a genuine flip sign, not necessarily both. The thirteen finite inputs (nine parity masks and four even corrections) are genuine character scalar products. The semigroup proof works at every degree.

`ShortTail.dense_target_with_specht_of` and `low_target_with_specht_of` consume exactly those finite truths and retain the actual target given by the packing, not a separately chosen label. The source `BalancedArmCertifiedSeeds` discharges `ShortArmSeeds` unconditionally. These are construction inputs to S0047, not a full ranked verification.

Strict Lean 4.35 closure: 389/389 exact source-and-import-bound artifacts. SHA-256 `481533682e47973ef5087b13dba905cea7d711ef11560cf7e2a79fa5a22d8354`; see `balanced-four-row-actual-and-short-load-exact.tsv`. Standard foundational axioms only.
