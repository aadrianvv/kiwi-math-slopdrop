# Wave 5.6: unconditional pole locations for consecutive-pattern avoidance

Replay: `bash formalization/replays/check-wave5-6-full-poles.sh`.
Entry: [`KiwiLean.Wave5_6Continuation.FullPole`](KiwiLean/Wave5_6Continuation/FullPole.lean).

Lean proves the meromorphic continuation of the actual pure avoidance EGF
for every pattern of length at least two. For 254163, its reciprocal has a
negative-axis pole at its Taylor radius, at most eight. Every even length
from six admits a pattern with a negative-axis pole; the checked family
outside the two exceptional sequences has poles on the corresponding
rotated rays. The original question is about entireness, not a classification
of all patterns or all poles.

The continuation uses the transfer-operator method of
[Ehrenborg (2014), Theorem 1.1](https://www.ms.uky.edu/~jrge/papers/Ehrenborg_On_the_generating_function_for_consecutively_weighted_permutations.pdf).
Lean checks the uniform-cube moments against the permutation counts,
approximates a power of the transfer operator by finite-rank operators,
and obtains the resolvent continuation with finite-matrix adjugates and
the meromorphic identity theorem. The already checked cluster and
Pringsheim arguments now apply without a continuation premise. No external
certificate is used. The separate inflation construction is not needed for
the ranked result.
