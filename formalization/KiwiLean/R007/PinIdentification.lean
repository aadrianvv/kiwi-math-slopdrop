import KiwiLean.R007.PinGram
import KiwiLean.R007.PinSandwich
import KiwiLean.P4a.CountableBarrier
/-! Identical joint laws of the state-pinned causal process and the
exterior-noise-pinned two-sided process, for all countable monitoring tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def whiteFamily (T : ℝ) : ℚ ⊕ Bool → Gaussian.Driving :=
  Sum.elim (fun i => load (grid T i)) (exterior T)
def causalFamily (T : ℝ) : ℚ ⊕ Bool → KiwiLean.P4a.Driving :=
  Sum.elim (fun i => (hidden 0).load (grid T i)) (fun e => if e then rightPin T else leftPin 0)

theorem white_causal_gram {T : ℝ} (hT : 0 ≤ T) (i j : ℚ ⊕ Bool) :
    ⟪whiteFamily T i,whiteFamily T j⟫ = ⟪causalFamily T i,causalFamily T j⟫ := by
  have K (s : ℝ) (hs : s ∈ Icc 0 T) (e : Bool) :
      ⟪load s,exterior T e⟫ = ⟪(hidden 0).load s, if e then rightPin T else leftPin 0⟫ := by
    cases e
    · change ⟪load s,beginNoise⟫ = ⟪(hidden 0).load s,leftPin 0⟫
      rw [load_begin hs]
      simpa only [zero_add,ite_true] using (kernel_left_pin 0 hs.1 0).symm
    · simp only [exterior,ite_true]
      rw [load_end hs]
      simpa only [show s + (T-s) = T by ring,ite_true] using
        (kernel_right_pin s (sub_nonneg.mpr hs.2) 0).symm
  rcases i with i|i <;> rcases j with j|j
  · exact (load_inner _ _).trans (hidden_position _ _).symm
  · exact K _ (grid_mem hT i) j
  · rw [real_inner_comm (whiteFamily _ _) _,real_inner_comm (causalFamily _ _) _]
    exact K _ (grid_mem hT j) i
  · cases i <;> cases j
    · exact begin_energy.trans (left_pin_norm_sq 0).symm
    · simpa only [whiteFamily,causalFamily,Sum.elim_inr,exterior,Bool.false_eq_true,ite_false,ite_true,
        zero_add] using (exteriors_orthogonal hT).trans (pins_orthogonal 0 hT).symm
    · rw [real_inner_comm (whiteFamily _ _) _,real_inner_comm (causalFamily _ _) _]
      simpa only [whiteFamily,causalFamily,Sum.elim_inr,exterior,Bool.false_eq_true,ite_false,ite_true,
        zero_add] using (exteriors_orthogonal hT).trans (pins_orthogonal 0 hT).symm
    · exact (end_energy T).trans (right_pin_norm_sq T).symm

theorem signed_grid_tests {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {ι : Type} [Countable ι] {T : ℝ} (hT : 0 ≤ T) (q : ι → ℚ ⊕ Bool) (a b : ι → ℝ) :
    P {w | ∀ i, J (a i • whiteFamily T (q i)) w ≤ b i} =
    P' {w | ∀ i, J' (a i • causalFamily T (q i)) w ≤ b i} := by
  let v := fun i => a i • whiteFamily T (q i)
  let v' := fun i => a i • causalFamily T (q i)
  apply countable_barrier_eq (eval_process law v) (eval_process law' v')
    (fun _ => eval_meas J _) (fun _ => eval_meas J' _)
    (fun _ => eval_mean law _) (fun _ => eval_mean law' _)
  intro x y
  rw [eval_cov law,eval_cov law']
  simp [v,v',real_inner_smul_left,real_inner_smul_right,white_causal_gram hT]
#print axioms white_causal_gram
#print axioms signed_grid_tests
end KiwiLean.R007.Gaussian
