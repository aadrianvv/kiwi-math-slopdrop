import KiwiLean.P4b.GaussianSign
import KiwiLean.P4b.GateLimit

/-! Slepian comparison for arbitrary, coordinate-dependent barriers. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

theorem Smooth.translated {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {C : ℝ}
    (h : Smooth f g C) (b : ι → ℝ) :
    Smooth (fun x ↦ f (x-b)) (fun i x ↦ g i (x-b)) C := by
  refine ⟨h.cont.comp (continuous_id.sub continuous_const),
    fun i ↦ (h.cont' i).comp (continuous_id.sub continuous_const),
    fun _ ↦ h.bdd _,fun _ _ ↦ h.bdd' _ _,?_⟩
  intro u v t hu
  exact h.diff (fun s ↦ u s-b) v t (fun i ↦ (hu i).sub_const (b i))

theorem barrier_limit (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] (b : ι → ℝ) :
    Tendsto (fun n ↦ ∫ x, entire n (x-b) ∂μ) atTop (𝓝 (Orthant id μ b)) := by
  change Tendsto _ _ (𝓝 (μ.real (Set.Iic b)))
  rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ ((entire_cont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · exact fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (entire_pos n _)]
      exact entire_le n _
  exact Eventually.of_forall fun x ↦ by
    simpa only [Set.indicator,Set.mem_Iic,sub_nonpos,Pi.one_apply] using entire_tendsto (x-b)

theorem slepian_barrier (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j)
    (b : ι → ℝ) : Orthant id μ b ≤ Orthant id ν b := by
  classical
  let := h.law.isProbabilityMeasure
  let := k.law.isProbabilityMeasure
  refine le_of_tendsto_of_tendsto (barrier_limit μ b) (barrier_limit ν b)
    (Eventually.of_forall fun n ↦ ?_)
  exact compare_smooth h k hd hcomp ((entire_smooth n).translated b)
    (fun i ↦ (first_smooth n i).translated b) (fun hij _ ↦ second_nonneg n hij _)

#print axioms slepian_barrier
end KiwiLean.P4b.Gauss
