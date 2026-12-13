module
public import KiwiLean.P16a.GlobalSubcriticalLift

/-! Quantile, dense and transition bounds on their overlapping ranges. -/

@[expose] public section
namespace KiwiLean.P16a.Subcritical
open Filter Real Asymptotics Topology
open scoped Nat.Prime

theorem quantile_end {D : ℝ} (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 → U n t ≤ D*J n →
      (f (π n+t) n:ℝ) ≤ (20*(D+1)+1)*globalScale n t := by
  filter_upwards [quantile hd (by norm_num : (0:ℝ) < 1/2),quantile_bound (C := D),
    hL.eventually_gt_atTop 0,hJ.eventually_ge_atTop 1] with n hq hb hl hj t ht ht' hu
  have htn : t ≤ n := Nat.cast_le.mp (ht'.trans (half_le_self (by positivity)))
  have ht₀ : 0 < (t:ℝ) := by positivity
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht.trans htn)
  have hmin : (n:ℝ)/(log n)^D ≤ t := by
    rw [div_le_iff₀ (rpow_pos_of_pos hl _),mul_comm,← div_le_iff₀ ht₀]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow hl]
    exact hu
  have hr : (omegaQuantile n t:ℝ) ≤ 4*(D+1)*J n := hb t ht htn hmin
  have hf := (hq t hmin (by linarith only [ht'])).2
  have ha := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 4*omegaQuantile n t)).le
  have h : f (π n+t) n ≤ 5*omegaQuantile n t+1 := by omega
  have hh : (f (π n+t) n:ℝ) ≤ 5*omegaQuantile n t+1 := by exact_mod_cast h
  have hJ' : J n ≤ globalScale n t := (le_max_left _ _).trans (le_max_left _ _)
  exact (by linarith only [hr,hh,hj] : (f (π n+t) n:ℝ) ≤ (20*(D+1)+1)*J n).trans
    (mul_le_mul_of_nonneg_left hJ' (by positivity))

private theorem scale_compare {n t : ℕ} (hj : 0 < J n) (hu : 0 ≤ U n t)
    {x : ℝ} (hx : 2 ≤ x) (hux : U n t/J n ≤ x) :
    U n t/log x ≤ 2*globalScale n t := by
  have hx' : 0 < log x := log_pos (by linarith)
  have hy : 1 < 2+U n t/J n := by linarith [div_nonneg hu hj.le]
  have hlog := log_le_log (zero_lt_one.trans hy)
    (show 2+U n t/J n ≤ x^2 by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at hlog
  have hQ : U n t/log (2+U n t/J n) ≤ globalScale n t :=
    (le_max_right _ _).trans (le_max_left _ _)
  rw [div_le_iff₀ hx',mul_assoc]
  have hpos : 0 ≤ globalScale n t := hj.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  exact ((div_le_iff₀ (log_pos hy)).mp hQ).trans
    ((mul_le_mul_of_nonneg_left hlog hpos).trans_eq (by ring))

theorem dense_middle :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ t, Fit D n t →
      (f (π n+t) n:ℝ) ≤ 16*globalScale n t := by
  apply lift_dense
  intro t ht hj hu
  have hh := (dense_equivalent ht hj hu).isLittleO.bound zero_lt_one
  have hx := (DenseTail.scales ht hj).2
  filter_upwards [hh,hx.eventually_ge_atTop 2,hJ.eventually_ge_atTop 1,ht] with n hf h₁ h₂ h₃
  let u := U n (t n)
  let x := u/J n
  let M := max (u/log x) (4*u/log u)
  change 2 ≤ x at h₁
  have hu₀ : 0 ≤ u := log_nonneg ((one_le_div (Nat.cast_pos.mpr h₃.1 : 0 < (t n:ℝ))).mpr
    (Nat.cast_le.mpr h₃.2))
  have hm : 0 ≤ M := le_trans (div_nonneg hu₀ (log_nonneg (by linarith : 1 ≤ x))) (le_max_left _ _)
  change ‖(f (π n+t n) n:ℝ) - M‖ ≤ 1*‖M‖ at hf
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm,one_mul] at hf
  have hju := zero_lt_one.trans_le h₂
  have hx' : x ≤ u := div_le_self hu₀ h₂
  have hQ : 0 ≤ globalScale n (t n) := hju.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM : M ≤ 8*globalScale n (t n) := by
    refine max_le ?_ ?_
    · have h : u/log x ≤ 2*globalScale n (t n) := scale_compare hju hu₀ h₁ le_rfl
      linarith only [h,hQ]
    · have h : u/log u ≤ 2*globalScale n (t n) := scale_compare hju hu₀ (h₁.trans hx') hx'
      rw [mul_div_assoc]
      linarith only [h]
  linarith only [hM,(abs_le.mp hf).2]

theorem transition_end {D : ℝ} (hd : 0 < D) :
    ∀ᶠ n in atTop, ∀ t : ℕ, 1 ≤ t → U n t ≤ W n → W n ≤ D*U n t →
      (f (π n+t) n:ℝ) ≤ 8*transitionConstant 1*D*globalScale n t := by
  let s (n : ℕ) := rounded n (W n)
  have ht : ∀ᶠ n in atTop, 1 ≤ s n ∧ s n ≤ n :=
    transition_input.1.mono fun _ h => ⟨h.1,h.2.1⟩
  have hc : (1:ℝ) < √2 := by simpa using sqrt_lt_sqrt zero_le_one (by norm_num : (1:ℝ) < 2)
  have hh := (transition_equivalent zero_lt_one hc ht transition_input.2).isLittleO.bound zero_lt_one
  have hC : 0 < transitionConstant 1 := lt_of_lt_of_le (by norm_num)
    (transitionConstant_ge_four zero_lt_one hc)
  filter_upwards [hh,transition_input.1,hJ.eventually_ge_atTop 1,hW.eventually_ge_atTop 2]
    with n hf hs hj hw t ht hu hdu
  let x := U n (s n)
  have hx : 2 ≤ x := hw.trans hs.2.2.1
  have hx' : 0 < log x := log_pos (by linarith)
  have hu' : 0 ≤ U n t := nonneg_of_mul_nonneg_right (by linarith only [hw,hdu] : 0 ≤ D*U n t) hd
  have hxt : U n t ≤ x := hu.trans hs.2.2.1
  have htn : s n ≤ t := by
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hs.1.trans hs.2.1)
    have hsp : 0 < (s n:ℝ) := Nat.cast_pos.mpr hs.1
    have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
    have hv := (log_le_log_iff (div_pos hnp htp) (div_pos hnp hsp)).mp hxt
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_left hnp htp hsp).mp hv)
  have hcomp := scale_compare (zero_lt_one.trans_le hj) hu' hx ((div_le_self hu' hj).trans hxt)
  have hbound : x/log x ≤ 4*D*globalScale n t := by
    have h₁ : x ≤ W n + 1 := hs.2.2.2
    have h₂ : x/log x ≤ 2*D*(U n t/log x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [h₁,hdu,hw]) hx'.le
    linarith only [h₂,mul_le_mul_of_nonneg_left hcomp hd.le]
  have hmono : (f (π n+t) n:ℝ) ≤ f (π n+s n) n := Nat.cast_le.mpr
    (f_antitone (Nat.lt_add_of_pos_right hs.1) (Nat.add_le_add_left htn _))
  change ‖(f (π n+s n) n:ℝ) - transitionConstant 1*(x/log x)‖ ≤
    1*‖transitionConstant 1*(x/log x)‖ at hf
  have hxp : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ transitionConstant 1*(x/log x)),one_mul] at hf
  linarith only [hmono,(abs_le.mp hf).2,mul_le_mul_of_nonneg_left hbound hC.le]

end KiwiLean.P16a.Subcritical
