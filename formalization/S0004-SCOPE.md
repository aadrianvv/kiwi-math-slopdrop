# S0004: Ellipse maximizes planar convex-position probability

**Full manuscript scope verified in Lean 4.35.0, with only `propext`, `Classical.choice`, and `Quot.sound`.**

For every integer n≥4 and every compact convex planar body of positive area, the probability that n genuine independent normalized Lebesgue samples are all vertices of their convex hull is at most that of the Euclidean unit disk. Equality holds if and only if the body is an invertible affine image of the disk. In every direction the actual Steiner symmetral cannot decrease the probability; equality holds precisely when the chord centers lie on one line over the full projection, with strict gain for a non-affine midpoint profile.

The [literal Cartesian theorem](optional/s0004-ellipse-bridge/S0004ProbPlanarStatement.lean), [all-directions equality theorem](optional/s0004-ellipse-bridge/S0004ProbDirectional.lean), [genuine IID weak comparison](optional/s0004-ellipse-iid/SteinerIID.lean), and [strict comparison](optional/s0004-ellipse-iid/StrictTransfer.lean) close the ranked result. The independently formalized Alexandrov–Fenchel input is credited to Julius Chandler (XTT) and included under its [Apache license and pinned source notes](vendor/xtt-alexandrov-fenchel/SOURCE.md); the unchanged Ho Prékopa–Leindler input retains its [notices](KiwiLean/ThirdParty/HoBrunnMinkowski/NOTICE). No external theorem is admitted by an axiom or `sorry`.

The result establishes the upper comparison for all n≥4, including n=4 and n=5 which are credited prior results in the manuscript. It does not assert anything about the triangle minimum.

The 105-module closure was strictly checked and the [combined endpoint audit](replays/s0004-endpoint-audit.log) confirms the standard three axioms. Replay with [check-s0004.sh](replays/check-s0004.sh), using the pinned Mathlib cache; [exact source hashes](replays/s0004-source.sha256), [ordered modules](replays/s0004-modules.tsv), and the [source/object receipt manifest](optional/s0004-ellipse-bridge/S0004-FULL-CLOSURE.json) identify the checked code.
