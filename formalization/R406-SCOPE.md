# R406 · Three rays for the zeros and one-points of an entire function

[The ranked theorem](../results/analysis-probability-and-optimization/r406-eremenko-three-rays/PROOF.md)
is formalized in [ThreeRayTheorem.lean](KiwiLean/R406/ThreeRayTheorem.lean).

For $0<a<\pi$, [ThreeRays](KiwiLean/R406/ThreeRays.lean) asks for an
entire function $g$ with infinitely many zeros and infinitely many
one-points. Each zero lies on $[0,\infty)$ and each one-point belongs to
$e^{ia}[0,\infty)\cup e^{-ia}[0,\infty)$. Both conditions permit the
origin. Transcendence follows from infinitude of the zero set and the
existence of a one-point.

The namespace `KiwiLean.R406.ThreeRays` contains four public statements.

* `attainable` gives the equivalence between existence and
  $a\le\pi/3$ or $a=2\pi/5$.
* `transcendental` excludes every complex polynomial.
* `unique` proves that at $2\pi/5$ any two such functions differ by
  a positive dilation of the variable.
* `origin` proves $g(0)=-(1+\sqrt5)/2$, excludes both $0$ and $1$
  as values there, and gives $g(\omega z)g(\omega^{-1}z)=1-g(z)$
  for $\omega=e^{2\pi i/5}$.

The [separate sector criterion](../results/analysis-probability-and-optimization/r406-eremenko-three-rays/SECTOR.md)
and the additional counting refinement are outside this Lean scope.
The uniqueness theorem assumes the stated ray conditions.

## Proof outline

[Necessity](KiwiLean/R406/Necessity.lean) combines the open-angle
classification with the exclusion of right and obtuse angles.
[Uniqueness](KiwiLean/R406/PentagonUnique.lean) uses the zeros of the
canonical product and their phase equations.

For existence, [VorosSolve](KiwiLean/R406/VorosSolve.lean) constructs
an infinite solution to the quantization equations using finite
subsolutions and a limit. The resulting product gives
[the full interval of examples](KiwiLean/R406/VorosExamples.lean).
At $2\pi/5$, the [boundary estimates](KiwiLean/R406/VorosEdge.lean)
control the logarithms even above a zero. The
[strip estimate](KiwiLean/R406/VorosReflect.lean) then yields the
product bound used in [the exceptional example](KiwiLean/R406/VorosExceptional.lean).

## Replay

From the repository root, run `bash formalization/replays/check-r406.sh`.
The [manifest](replays/r406-modules.txt) lists all 239 project modules in
dependency order. The [audit](audits/R406-FINAL-CONE.json) records the
strict rebuild and fresh kernel replay. The four public statements depend
only on `propext`, `Classical.choice` and `Quot.sound`.
