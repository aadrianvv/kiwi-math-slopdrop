import KiwiLean.Wave2_5Local

namespace KiwiLean.Wave2_5Local

open SimpleGraph
open KiwiLean.Wave2_5CubeGraph KiwiLean.Wave2_5Gamma

theorem wave2_5_ranked_closure {k m : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) :
    let d := (k+1)*m-1
    (graph k m).Connected ∧ (graph k m).IsRegularOfDegree d ∧ (graph k m).diam=k ∧
      1/(d:ℝ) + 1/((graph k m).diam:ℝ) < ⨅ p : Vertex k m, curvature d p :=
  conjecture_1_9_counterexample_family hk hm

#print axioms wave2_5_ranked_closure

end KiwiLean.Wave2_5Local
