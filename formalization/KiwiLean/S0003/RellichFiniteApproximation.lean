import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded

namespace KiwiLean.S0003
open Set Metric
noncomputable section

/-- Uniform approximation by totally bounded sets implies total boundedness.
The approximation sets may change with the accuracy. -/
theorem totallyBounded_of_uniform_approximation {H : Type*} [PseudoMetricSpace H]
    {S : Set H}
    (h : ∀ ε > (0:ℝ), ∃ T : Set H, TotallyBounded T ∧
      ∀ u ∈ S, ∃ v ∈ T, dist u v < ε) : TotallyBounded S := by
  refine Metric.totallyBounded_iff.2 fun ε he => ?_
  obtain ⟨T,hT,happrox⟩ := h (ε/2) (by linarith)
  obtain ⟨A,hA,hcover⟩ := Metric.totallyBounded_iff.1 hT (ε/2) (by linarith)
  refine ⟨A,hA,fun u hu => ?_⟩
  obtain ⟨v,hv,huv⟩ := happrox u hu
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcover hv)
  obtain ⟨ha',hva⟩ := Set.mem_iUnion.mp ha
  have H := dist_triangle u v a
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha',by
    simp only [Metric.mem_ball] at hva ⊢
    linarith⟩⟩

/-- Rellich's metric step: a bounded family in a complete real normed space
with arbitrarily accurate finite-dimensional approximations is precompact.
There is no assumed projection norm or even linear choice of approximant. -/
theorem compact_of_finite_dimensional_approximation
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : Bornology.IsBounded S)
    (h : ∀ ε > (0:ℝ), ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      ∀ u ∈ S, ∃ v : V, ‖u-(v:H)‖ < ε) :
    IsCompact (closure S) := by
  have tb : TotallyBounded S := by
    apply totallyBounded_of_uniform_approximation
    intro ε he
    obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.1 hS
    obtain ⟨V,hV,happrox⟩ := h ε he
    let _ : FiniteDimensional ℝ V := hV
    let T : Set H := Subtype.val '' closedBall (0:V) (R+ε)
    have hT : IsCompact T := (isCompact_closedBall (0:V) (R+ε)).image continuous_subtype_val
    refine ⟨T,hT.totallyBounded,fun u hu => ?_⟩
    obtain ⟨v,hv⟩ := happrox u hu
    have hvR : ‖(v:H)‖ ≤ ‖u‖ + ‖u-(v:H)‖ := by
      calc
        ‖(v:H)‖ = ‖u+((v:H)-u)‖ := by congr 1; abel
        _ ≤ ‖u‖+‖(v:H)-u‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    refine ⟨(v:H),⟨v,?_,rfl⟩,by simpa [dist_eq_norm] using hv⟩
    change dist v 0 ≤ R+ε
    rw [dist_zero_right]
    change ‖(v:H)‖ ≤ R+ε
    linarith [hR u hu]
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨tb.closure,isClosed_closure.isComplete⟩

#print axioms totallyBounded_of_uniform_approximation
#print axioms compact_of_finite_dimensional_approximation
end
end KiwiLean.S0003
