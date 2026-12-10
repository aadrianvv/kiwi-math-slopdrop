# Wave 36.4: first point of a uniform permutation's longest increasing subsequence

This is a **partial Lean formalization**, with no badge promotion. The target is
the packet's joint convergence and expectation, not ordinary LIS length.

Replay with `bash formalization/replays/check-wave36-4.sh` using the pinned
toolchain and mathlib revision. The entry point is `KiwiLean.Wave36_4`.
The proof modules do not use `sorry`, custom axioms, or external computation.

## Checked

- For actual finite permutations, the rightmost eligible first position gives
  the least eligible first value. The inversion symmetry and exact insertion
  identity are verified on the uniform permutation sample space.
- Antitone increments and the classical mean-length asymptotic imply the
  normalized rightmost mean tends to one. The two-axis coordinate-to-rank
  argument proves almost-sure convergence under the supplied pathwise data,
  including eventual stabilization at a single mark.
- Right jumps on the finite trace give the exact equivalence between the
  stationary final tag and the initial first particle staying with no mark
  in the left strip. An independent-clock model yields the exact joint
  survival integral. The proof includes the marginal survival formula,
  almost-sure finiteness of the extended-real jump time, and the change of
  variables for the reversed boundary intensity and for the Euler–Gompertz
  integral.
- `first_point_limit_from_poisson_interface` transfers weak convergence to
  the actual uniform permutation laws, computes the joint and marginal
  survivals, and proves convergence of the normalized least first-value mean.
  The proof of means derives domination in law from permutation inversion.

## Not checked

- Constructing the common planar Poisson space and the actual stopped-sample,
  uniform-rank coupling, including the Poisson rank-count strong laws.
- Instantiating and verifying the Busemann threshold data from the published
  geodesic stabilization theorem and constructing the stationary graphical
  dynamics. See [Cator–Pimentel](https://arxiv.org/abs/0901.2450) and
  [Seppäläinen](https://arxiv.org/abs/math/9909011).
- Constructing the finite local trace from the infinite process, and proving
  the independent-clock representation for the **actual** trace. The
  change of variables establishing the reverse birth intensity is checked;
  the Markov reversal and Poisson boundary-output implication remain outside
  Lean. The abstract limit theorem accepts this trace-to-clock equality as
  a hypothesis, not as an axiom or a proved fact about the planar process.
- The known mean-LIS leading asymptotic and the use of range-LIS Monge
  concavity for its expected-length increments are explicit external inputs.

This does not certify the full theorem in Lean. In particular the soundness
of the abstract limit implication does not prove that the planar stochastic
model satisfies its hypotheses.
