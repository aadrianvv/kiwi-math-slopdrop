import KiwiLean.R404.FirstRimPrice
import KiwiLean.R404.SwitchPrices

/-! Absorb bad inner and outer cuts simultaneously. Iteration on the
difference of radii retains the full exponent 5/4, also for integer
radii where the second cut involves division with rounding. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger Switch

def ShellStep : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
    phaseCost critical 2 0 s T ≤ C*((s:ℝ)/T)^(5/4:ℝ) +
      ε*phaseCost critical 2 0 (64*s) (T/8)

private theorem shrink_cost {s t u v : ℕ} (pt : 1 ≤ t) (vt : 1 ≤ v)
    (wide : u*t ≤ 1024*s*v) :
    ((u:ℝ)/v)^(5/4:ℝ) ≤ (1024:ℝ)^(5/4:ℝ)*((s:ℝ)/t)^(5/4:ℝ) := by
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr pt
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1024) (by positivity),← mul_div_assoc]
  exact Real.rpow_le_rpow (by positivity)
      ((div_le_div_iff₀ (Nat.cast_pos.mpr vt : 0 < (v:ℝ)) tp).mpr (by exact_mod_cast wide))
      (by norm_num)


theorem shell_power (step : ShellStep) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 2 z s t ≤ K*((s:ℝ)/t)^(5/4:ℝ) := by
  let e : ℝ := 5/4
  let M := (1024:ℝ)^e
  let ε := 1/(2*M)
  have ep : 0 ≤ e := by norm_num [e]
  have mp : 0 < M := by unfold M; positivity
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨C,cp,law⟩ := step ε pos
  obtain ⟨S,fromS⟩ := eventually_atTop.mp (law.and (eventually_ge_atTop 1))
  have sp := (fromS S le_rfl).2
  let K := max ((1024:ℝ)^e) (2*C)
  have K1 : 1 ≤ K := (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 1024) ep).trans (le_max_left ..)
  have kp := zero_le_one.trans K1
  have late (m s t : ℕ) (ss : S ≤ s) (st : s ≤ t) (fit : t-s ≤ m) :
      phaseCost critical 2 0 s t ≤ K*((s:ℝ)/t)^e := by
    induction m using Nat.strong_induction_on generalizing s t with
    | h m ih =>
      have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases small : t ≤ 1024*s
      · apply (show phaseCost critical 2 0 s t ≤ 1 from measureReal_le_one).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1024) (by positivity),← mul_div_assoc]
        exact Real.one_le_rpow ((one_le_div tp).mpr (by exact_mod_cast small)) ep
      have bound {u v : ℕ} (su : s ≤ u) (uv : u ≤ v) (short : v-u < m)
          (wide : u*t ≤ 1024*s*v) :
          ε * phaseCost critical 2 0 u v ≤ (K/2) * ((s:ℝ)/t)^e := by
        have h := ih _ short u v (ss.trans su) uv le_rfl
        have sc := shrink_cost (s:=s) (t:=t) (u:=u) (v:=v) (by omega) (by omega) wide
        apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left sc kp)) pos.le).trans_eq
        change ε * (K * (M * _)) = _
        unfold ε
        field_simp
        rfl
      have error := bound (u:=64*s) (v:=t/8) (by omega) (by omega) (by omega) (by
        rw [mul_comm 64 s,mul_comm 1024 s,mul_assoc,mul_assoc]
        exact Nat.mul_le_mul_left s (by omega))
      apply ((fromS s ss).1 t (by omega)).trans
      apply (add_le_add le_rfl error).trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [show 2*C ≤ K from le_max_right ..])
        (by positivity)
  have sp' : 1 ≤ (S:ℝ) := by exact_mod_cast sp
  refine ⟨K*(S:ℝ)^e,one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow sp' ep),?_⟩
  intro z s t hp st
  apply (shift_price 2 z s t).trans
  change _ ≤ K*(S:ℝ)^e*((s:ℝ)/t)^e
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg S) (by positivity),← mul_div_assoc,
    ← Nat.cast_mul]
  by_cases small : t ≤ S*s
  · apply (show phaseCost critical 2 0 s t ≤ 1 from measureReal_le_one).trans
    exact one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow
      ((one_le_div (show 0 < (t:ℝ) by exact_mod_cast (show 0<t by omega))).mpr
        (by exact_mod_cast small)) ep)
  apply le_trans _ (late t (S*s) t (Nat.le_mul_of_pos_right _ hp) (by omega) (Nat.sub_le ..))
  rcases (Nat.le_mul_of_pos_left s sp).eq_or_lt with eq|lt
  · exact le_of_eq (congrArg (fun r => phaseCost critical 2 0 r t) eq)
  exact measureReal_mono (shrink_inner lt (by omega))

theorem four_test (step : ShellStep) : AnnularTest 2 (9/8) := by
  obtain ⟨_,_,power⟩ := shell_power step
  exact annular_of_gap (by norm_num : (9:ℝ)/8 < 5/4) (power 0)

#print axioms shell_power
#print axioms four_test
end KiwiLean.R404.Triangular.Shore
