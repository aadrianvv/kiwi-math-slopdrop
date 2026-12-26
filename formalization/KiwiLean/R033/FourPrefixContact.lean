import KiwiLean.R033.TerminalPrefixSquares
import KiwiLean.R033.ReflectedContact

/-! The two negative-sign tests on an annulus are separated from zero
with high probability after conditioning, in either ordering. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_prefix_contact (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    (J : Set ℝ) (jc : IsCompact J) {a r s : ℝ} (ap : 0 < a) (ar : a ≤ r) (r1 : r < 1)
    (rad : ∀ x ∈ J, a ≤ |x| ∧ |x| ≤ r) (sp : 0 ≤ s) (s1 : s < 1)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let Z := fun z : Fin 3 → DyadicWorld F => if rev then z 1 else z 0
      let g := fun (y : DyadicWorld F) (j : Fin m) => -ordinaryPhysicalStream F y j.val
      V.real (Z ⁻¹' (g ⁻¹' kacNear m J (s^m))) < ε := by
  obtain ⟨k,price⟩ := terminal_prefix_squares F W ind noise big lp η
  have decay := reflected_contact_ordinary W ν (ordinaryPhysicalStream F) raw m0 m2 J jc
    ap ar r1 rad sp s1 k
  have van := decay.const_mul ((3:ℝ)^k)
  rw [mul_zero] at van
  filter_upwards [van.eventually_lt_const (sq_pos_of_pos ep),eventually_gt_atTop 0] with m small mp
  let T := fun (x : Fin m → ℝ) (i : Fin m) => -x i
  have mt : Measurable T := by unfold T; fun_prop
  filter_upwards [price m mp _ (mt (kacNear_closed m J jc (s^m)).measurableSet)] with n bound
  intro rev V Z g
  have b : (V.real (Z ⁻¹' (g ⁻¹' kacNear m J (s^m))))^2 ≤
      3^k * (m:ℝ)^k * W.real (g ⁻¹' kacNear m J (s^m)) := bound rev
  rw [mul_assoc] at b
  exact lt_of_pow_lt_pow_left₀ 2 ep.le (b.trans_lt small)

#print axioms four_prefix_contact
end KiwiLean.R033
