import KiwiLean.R412.ClockWeights
import KiwiLean.R412.JointGrid

/-!
# R412: the simultaneous weighted grid estimate after clock rounding

The weights are now the genuine observed size-band weights. Their
individual and local bounds are consequences of the clock procedure,
including its earlier adaptive tests. The remaining geometric inputs
are the chart comparisons and coherent label lifts, diameter bound,
and the placement/separator certificate for each possible assignment.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Charts
open Perturbation Tuples PrivateGrid

variable {X E I G A : Type*} [Fintype X] [Nonempty X]
  [Fintype E] [Fintype G] [Nonempty G] [Fintype A]
  {M N m : ℕ} {W : History X M} {C : Clock X I M N m}
  {Q : Charts X E} {D : PseudoMetricSpace X} {z : I → X}

theorem Coherent.clock_grid (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hp : C.Passing W) (hv : C.Volume z)
    (b : ℕ) (hb : 1 ≤ b) (P : Series D (levels (Fintype.card X))
      (partitionCount b (Fintype.card X))) (aux : Finset X) {T₀ : ℝ} (hT : 0 ≤ T₀)
    (R : A → Grid X G b → X → X → Prop) (r : A → ℝ)
    (hr : ∀ i, 1 ≤ r i)
    (hrel : ∀ i, Clustered (R i)) (ht : ∀ i, ChartTest P aux b T₀ (r i) (R i))
    (hd : ∀ x y, pdist D x y ≤ Fintype.card X) :
    let w := fun i => observed C.labels z D (r i)
    let B := Q.densityCost C * C.K
    let K := (partitionCount b (Fintype.card X):ℝ)*separationFactor b T₀
    let T := 4 * budget K B (levels (Fintype.card X)) (Fintype.card A) (Fintype.card X) aux.card
    2 * mass (overload w R T) ≤ Fintype.card (Grid X G b) ∧
    ∃ t : ℝ, HasSum (rejectPrefix (overload w R T)) t ∧ t ≤ 2 := by
  intro w B K T
  have he (i : A) := L.ball_bound V H HW h0 hp hv (hr i)
  refine joint_grid (G := G) (D := D) (B := B) b hb P aux hT w R r ?_ hr ?_ ?_ hrel ht he hd
  · exact mul_pos (Q.density_pos H) H.hk
  · exact fun _ => observed_nn _ _ _ _
  · exact fun i => observed_le (hr i) (he i)

end KiwiLean.R412.Bump.Charts
