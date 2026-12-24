import KiwiLean.P4a.FBMBarrierLaw
import KiwiLean.P4a.WindowGrid

/-! All negative log-times and the moving positive window can be tested
on countable grids. Continuity is used only for the original fBM and
also recovers time zero without an auxiliary path normalization. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal
noncomputable section

def pastGrid (i : ℚ) : ℝ := min 0 (i:ℝ)

theorem pastGrid_le (i : ℚ) : pastGrid i ≤ 0 := min_le_left _ _
theorem pastGrid_zero : pastGrid 0 = 0 := by simp [pastGrid]

theorem pastGrid_dense : Iic (0 : ℝ) ⊆ closure (range pastGrid) := by
  intro x hx
  let f (z : ℝ) := min 0 z
  have he : f x = x := min_eq_right hx
  rw [← he]
  exact Rat.denseRange_cast.induction_on (p := fun z : ℝ ↦ f z ∈ closure (range pastGrid)) x
    (isClosed_closure.preimage (show Continuous f by unfold f; fun_prop))
    (fun i ↦ subset_closure (show pastGrid i ∈ range pastGrid from ⟨i,rfl⟩))

theorem log_barrier_test {t : ℝ} (ht : 0 ≤ t) {X : ℝ → ℝ} (hc : Continuous X) :
    (∀ s ∈ Icc 0 (exp t), X s ≤ 1) ↔
      ∀ i, X (exp (Sum.elim pastGrid (grid t) i)) ≤ 1 := by
  constructor
  · intro h i
    refine h _ ⟨(exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
    cases i with
    | inl i => exact (pastGrid_le i).trans ht
    | inr i => exact (grid_mem ht i).2
  intro h
  have ha : IsClosed {u | X (exp u) ≤ 1} :=
    isClosed_le (hc.comp continuous_exp) continuous_const
  have ha₀ : range pastGrid ⊆ {u | X (exp u) ≤ 1} := by
    rintro _ ⟨i,rfl⟩
    exact h (.inl i)
  have ha₁ : range (grid t) ⊆ {u | X (exp u) ≤ 1} := by
    rintro _ ⟨i,rfl⟩
    exact h (.inr i)
  have hb : Ioc 0 (exp t) ⊆ {s | X s ≤ 1} := by
    intro s hs
    have hu : log s ≤ t := (Real.log_le_iff_le_exp hs.1).mpr hs.2
    have hv : X (exp (log s)) ≤ 1 := by
      rcases le_total (log s) 0 with hl|hl
      · exact closure_minimal ha₀ ha (pastGrid_dense hl)
      · exact closure_minimal ha₁ ha (grid_dense ht ⟨hl,hu⟩)
    rwa [Real.exp_log hs.1] at hv
  intro s hs
  rw [← closure_Ioc (exp_pos t).ne] at hs
  exact closure_minimal hb (isClosed_le hc continuous_const) hs

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem survival_grids (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) {t : ℝ} (ht : 0 ≤ t) :
    survivalProb F (exp t) = P.real {ω |
      (∀ i, J (lampertiLoad h₀ h₁ (pastGrid i)) ω ≤ exp (-(H * pastGrid i))) ∧
      (∀ i, J (lampertiLoad h₀ h₁ (grid t i)) ω ≤ exp (-(H * grid t i)))} := by
  unfold survivalProb levelOne Measure.real
  apply congrArg ENNReal.toReal
  let u := Sum.elim pastGrid (grid t)
  refine Eq.trans ?_ ((fbm_barrier_law F hJ h₀ h₁ u).trans ?_)
  · apply congrArg F.μ
    exact Set.ext fun ω ↦ log_barrier_test ht (F.paths ω)
  · apply congrArg P
    ext ω
    exact ⟨fun h ↦ ⟨fun i ↦ h (.inl i),fun i ↦ h (.inr i)⟩,
      fun h i ↦ by cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i⟩

#print axioms log_barrier_test
#print axioms survival_grids
end
end KiwiLean.P4a
