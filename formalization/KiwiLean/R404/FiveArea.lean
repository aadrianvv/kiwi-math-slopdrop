import KiwiLean.R404.FiveLoss
import KiwiLean.R404.SixPower

/-! Absorb the exceptional cuts to recover the full area exponent.
The spare arm and the absolute one-arm envelope then give the
six-arm exponent used by the near-critical argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger Switch

variable {d : ℝ} (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
include dp sharp

theorem five_price :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 3 z s t ≤ K*((s:ℝ)/t)^2 := by
  let M := (1024:ℝ)^2
  let ε := 1/(2*M)
  have mp : 0 < M := by unfold M; positivity
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨C,cp,law⟩ := shell_step dp sharp pos
  obtain ⟨S,fromS⟩ := eventually_atTop.mp (law.and (eventually_ge_atTop 1))
  have sp := (fromS S le_rfl).2
  let K := max M (2*C)
  have K1 : 1 ≤ K := (show 1 ≤ M by norm_num [M]).trans (le_max_left ..)
  have kp := zero_le_one.trans K1
  have late (m s t : ℕ) (ss : S ≤ s) (st : s ≤ t) (fit : t-s ≤ m) :
      phaseCost critical 3 0 s t ≤ K*((s:ℝ)/t)^2 := by
    induction m using Nat.strong_induction_on generalizing s t with
    | h m ih =>
      have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases small : t ≤ 1024*s
      · apply (show phaseCost critical 3 0 s t ≤ 1 from measureReal_le_one).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        unfold M
        rw [←mul_pow,←mul_div_assoc]
        exact one_le_pow₀ ((one_le_div tp).mpr (by exact_mod_cast small))
      have h := ih (t/8-64*s) (by omega) (64*s) (t/8) (by omega) (by omega) le_rfl
      have wide : 64*s*t ≤ 1024*s*(t/8) := by
        rw [mul_comm 64 s,mul_comm 1024 s,mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left s (by omega)
      have sc : (((64*s:ℕ):ℝ)/(↑(t/8:ℕ)))^2 ≤ M*((s:ℝ)/t)^2 := by
        unfold M
        rw [←mul_pow,←mul_div_assoc]
        apply pow_le_pow_left₀ (by positivity)
        exact (div_le_div_iff₀ (Nat.cast_pos.mpr (by omega) : 0 < (↑(t/8:ℕ):ℝ)) tp).mpr
          (by exact_mod_cast wide)
      have error : ε * phaseCost critical 3 0 (64*s) (t/8) ≤ K/2*((s:ℝ)/t)^2 := by
        apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left sc kp)) pos.le).trans_eq
        unfold ε
        field_simp
      apply ((fromS s ss).1 t (by omega)).trans
      apply (add_le_add le_rfl error).trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [show 2*C ≤ K from le_max_right ..])
        (by positivity)
  have sp' : 1 ≤ (S:ℝ) := by exact_mod_cast sp
  refine ⟨K*(S:ℝ)^2,one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ sp'),?_⟩
  intro z s t hp st
  apply (shift_price 3 z s t).trans
  rw [mul_assoc, ← mul_pow,← mul_div_assoc,← Nat.cast_mul]
  by_cases small : t ≤ S*s
  · apply (show phaseCost critical 3 0 s t ≤ 1 from measureReal_le_one).trans
    exact one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀
      ((one_le_div (show 0 < (t:ℝ) by exact_mod_cast (show 0<t by omega))).mpr
        (by exact_mod_cast small)))
  apply le_trans _ (late t (S*s) t (Nat.le_mul_of_pos_right _ hp) (by omega) (Nat.sub_le ..))
  rcases (Nat.le_mul_of_pos_left s sp).eq_or_lt with eq|lt
  · exact le_of_eq (congrArg (fun r => phaseCost critical 3 0 r t) eq)
  exact measureReal_mono (shrink_inner lt (by omega))

theorem five_area : Shore.FiveArea := by
  obtain ⟨K,kp,law⟩ := five_price dp sharp
  refine ⟨K,zero_lt_one.trans_le kp,fun N => ⟨N+1,by omega,?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with s sp
  apply (law 0 s _ sp (Nat.le_mul_of_pos_left s (by omega))).trans_eq
  have pos : 0 < (s:ℝ) := Nat.cast_pos.mpr sp
  rw [Nat.cast_mul]
  field_simp

theorem tests_of_sharp {M D : ℝ} (env : CriticalEnvelope M D) : AnnularTests :=
  Shore.tests_of_six dp sharp (Shore.six_power_test env (five_area dp sharp))

#print axioms five_price
#print axioms tests_of_sharp
end KiwiLean.R404.Triangular.Five
