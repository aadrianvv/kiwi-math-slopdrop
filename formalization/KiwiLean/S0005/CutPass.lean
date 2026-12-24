import KiwiLean.S0005.CutTube

/-! S0005. The half-plane estimate holds with independent control of
the transverse coordinate. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def along (a : ℝ) : Set Curve :=
  {p | (p 1).re ∈ target ∧ ∀ t ∈ times, -a ≤ (p t).re}

def across : Set Curve := {p | ∀ n : ℕ, |(p (grid n)).im| ≤ 1}

def pass (a : ℝ) := along a ∩ across

theorem along_meas (a : ℝ) : MeasurableSet (along a) := by
  apply ((Complex.continuous_re.measurable.comp
    (measurable_pi_apply (X:=fun _ : ℝ => ℂ) 1)) measurableSet_Icc).inter
  change MeasurableSet {p : Curve | ∀ t ∈ times, -a ≤ (p t).re}
  simp only [ofPred_forall]
  exact MeasurableSet.biInter times_countable (fun t _ => measurableSet_le
    measurable_const (Complex.continuous_re.measurable.comp (measurable_pi_apply t)))

theorem across_meas : MeasurableSet across := by
  simp only [across,ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  apply measurableSet_le <;> fun_prop

theorem pass_meas (a : ℝ) : MeasurableSet (pass a) := (along_meas a).inter across_meas

theorem pass_eval {p : ℝ → ℂ} (hp : Continuous p) {a : ℝ} (h : p ∈ pass a)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : -a ≤ (p t).re ∧ |(p t).im| ≤ 1 := by
  let S := {z : ℝ | -a ≤ (p z).re ∧ |(p z).im| ≤ 1}
  have c : IsClosed S := by
    simp only [S,ofPred_and]
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have f : Ico (0:ℝ) 1 ⊆ S := by
    intro z hz
    exact grid_dense.induction_on (p:=fun u => (u:ℝ) ∈ S) ⟨z,hz⟩
      (c.preimage continuous_subtype_val)
      (fun i => ⟨h.1.2 _ (mem_range_self i),h.2 i⟩)
  have g := closure_minimal f c
  rw [closure_Ico zero_lt_one.ne] at g
  exact g ht

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def passRate (μ : Measure Ω) (W : ℝ → Ω → ℂ) := coeff * mass μ W across

theorem passRate_pos (h : Brownian μ W) : 0 < passRate μ W := by
  refine mul_pos coeff_pos (lt_of_lt_of_le (tube_pos h 0 0 zero_lt_one) (measureReal_mono ?_))
  intro ω hω n
  simpa only [zero_mul,sub_zero] using (hω n).2

theorem pass_mass (h : Brownian μ W) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    passRate μ W * a ≤ mass μ W (pass a) := by
  have e : history W 1 ⁻¹' along a = survival W a := by
    ext ω
    have H (t : ℝ) (ht : t ∈ times) : history W 1 ω t = W t ω := by
      obtain ⟨i,rfl⟩ := ht
      exact history_eval (Ico_subset_Icc_self (grid i).2) ω
    simp +contextual [along,survival,bad,terminal,H,history_eval (s:=1) ⟨zero_le_one,le_rfl⟩]
  have F : history (mixed W) 1 ⁻¹' pass a =
      (history W 1 ⁻¹' along a) ×ˢ (history W 1 ⁻¹' across) := by
    ext p
    simp [pass,along,across,history,mixed]
  rw [mass_unique h (mixed_brownian h) (pass_meas a),mass,F,measureReal_prod_prod,e,
    passRate,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (survival_mass h ha ha') measureReal_nonneg

#print axioms pass_mass
end KiwiLean.S0005.Cut
