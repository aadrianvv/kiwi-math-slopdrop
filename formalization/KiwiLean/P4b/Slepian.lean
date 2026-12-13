import KiwiLean.P4b.GaussianSign
import KiwiLean.P4b.GateLimit

/-! Slepian comparison for arbitrary finite, possibly singular, centered laws. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

theorem slepian (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j) :
    Orthant id μ 0 ≤ Orthant id ν 0 := by
  let := h.law.isProbabilityMeasure
  let := k.law.isProbabilityMeasure
  exact le_of_tendsto_of_tendsto (entire_limit μ) (entire_limit ν)
    (Eventually.of_forall (angle_ordered h k hd hcomp))

#print axioms slepian
end KiwiLean.P4b.Gauss
