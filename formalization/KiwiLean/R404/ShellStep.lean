import KiwiLean.R404.RimFanLoss

/-! A scale contraction for the mixed four-arm price. The only source
input is the sharp critical single-site four-arm law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Switch

theorem shell_step {d : ℝ} (dp : 0 < d)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      phaseCost critical 2 0 s T ≤ C*((s:ℝ)/T)^(5/4:ℝ)
        + ε*phaseCost critical 2 0 (64*s) (T/8) := by
  obtain ⟨A,ap,first⟩ := switch_price (ε:=ε/2) (by positivity)
  obtain ⟨B,bp,second⟩ := fan_bound dp sharp (ε:=ε/(4*A)) (by positivity)
  refine ⟨A*B,mul_pos ap bp,?_⟩
  filter_upwards [first,second,eventually_ge_atTop 1] with s switch fan sp T big
  apply (switch T (by omega)).trans
  have short : phaseCost critical 2 0 (8*s) T ≤ phaseCost critical 2 0 (64*s) (T/8) :=
    measureReal_mono (short_shell sp big)
  apply (add_le_add (mul_le_mul_of_nonneg_left (fan T big) ap.le)
    (mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ ε/2))).trans_eq
  field_simp
  ring

#print axioms shell_step
end KiwiLean.R404.Triangular.Shore
