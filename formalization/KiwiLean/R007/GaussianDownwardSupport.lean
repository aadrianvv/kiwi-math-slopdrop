import KiwiLean.P4a.IsonormalShift
/-! A uniformly positive Cameron–Martin direction forces genuine support below every fixed level for a countable almost surely bounded Gaussian family. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem gaussian_downward_support {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (u : ι → E) (b : E)
    {k : ℝ} (hk : 0<k) (column : ∀ i, k ≤ ⟪u i,b⟫)
    (bounded : ∀ᵐ w ∂P, ∃ z : ℝ, ∀ i, J (u i) w ≤ z) (a : ℝ) :
    0 < P.real {w | ∀ q : ι, J (u q) w ≤ a} := by
  let A : Set (ι → ℝ) := {y | ∀ q, y q ≤ a}
  let Y := fun w q => J (u q) w
  let S := fun (n : ℕ) (w : Ω) (q : ι) => J (u q) w - (n:ℝ)*⟪u q,b⟫
  have ma : MeasurableSet A := by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le (measurable_pi_apply q) measurable_const
  have mY : Measurable Y := Measurable.of_eval fun _ => eval_meas J _
  have mS (n : ℕ) : Measurable (S n) := Measurable.of_eval fun _ => (eval_meas J _).sub_const _
  apply ENNReal.toReal_pos _ (measure_ne_top P _)
  change P (Y ⁻¹' A) ≠ 0
  intro zero
  have zeroY : P.map Y A = 0 := (Measure.map_apply mY ma).trans zero
  have zeroS (n : ℕ) : P ((S n) ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (mS n) ma]
    have ac := shift_ac law u b (-(n:ℝ))
    simpa only [S,sub_eq_add_neg,neg_mul] using ac zeroY
  have wu : P Set.univ = 0 := by
    apply measure_mono_null_ae _ (measure_iUnion_null zeroS)
    filter_upwards [bounded] with w hw
    intro _
    obtain ⟨z,hz⟩ := hw
    obtain ⟨n,hn⟩ := exists_nat_ge ((z-a)/k)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    intro q
    change J (u q) w - (n:ℝ)*⟪u q,b⟫ ≤ a
    have h2 := (div_le_iff₀ hk).mp hn
    have h3 := mul_le_mul_of_nonneg_left (column q) (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hz q,h2,h3]
  exact one_ne_zero (show (1:ℝ≥0∞)=0 by simpa only [measure_univ] using wu)
#print axioms gaussian_downward_support
end KiwiLean.R007.Gaussian
