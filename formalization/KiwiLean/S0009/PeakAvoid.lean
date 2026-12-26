import KiwiLean.S0009.PeakLower

/-! Independent passages amplify the one-block lower bound.
This yields a uniform left tail for the preliminary maximum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def Avoid (V : Tilt) (x : ℝ) (n : ℕ) := (V.Peak x)ᶜ ∩ pass n

lemma avoid_price (x : ℝ) (n : ℕ) :
    V.drift.law.real (V.Avoid x n) = (V.through n).real (V.Peak x)ᶜ := by
  rw [through,measureReal_def,measureReal_def,Measure.restrict_apply (word_meas _)]
  rfl

lemma avoid_factor (x : ℝ) (a b : ℕ) :
    V.Avoid x (a+b) ⊆ join (V.Avoid x a) (V.Avoid x b) := by
  rintro w ⟨u,h⟩
  rw [Nat.cast_add,pass_add (Or.inl ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩)] at h
  obtain ⟨w,hw,v,hv,rfl⟩ := h
  refine ⟨w,⟨?_,hw⟩,v,⟨?_,hv⟩,rfl⟩
  · rintro ⟨z,hz⟩
    apply u
    refine ⟨z,hz.trans ?_⟩
    unfold height
    rw [localCount_append]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) V.speed_pos.le
  rintro ⟨z,hz⟩
  apply u
  refine ⟨z+tip w,hz.trans ?_⟩
  unfold height
  rw [localCount_append,add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) V.speed_pos.le

lemma avoid_mul (x : ℝ) (a b : ℕ) :
    (V.through (a+b)).real (V.Peak x)ᶜ ≤
      (V.through a).real (V.Peak x)ᶜ * (V.through b).real (V.Peak x)ᶜ := by
  have P (n : ℕ) : Stop (V.Avoid x n) := (pass_stop _).subset inter_subset_right
  rw [←avoid_price,←avoid_price,←avoid_price,←V.drift.join_real (P a)]
  exact measureReal_mono (V.avoid_factor _ _ _) (V.drift.finite ((P a).join (P b)))

lemma avoid_many (x : ℝ) (n k h : ℕ) (u : n*k ≤ h) :
    (V.through h).real (V.Peak x)ᶜ ≤ ((V.through k).real (V.Peak x)ᶜ)^n := by
  induction n generalizing h with
  | zero => rw [pow_zero,←probReal_univ (μ := V.through h)];exact measureReal_mono (subset_univ _)
  | succ n ih =>
    rw [Nat.succ_mul] at u
    have H := V.avoid_mul x (h-k) k
    rw [Nat.sub_add_cancel (by omega)] at H
    rw [pow_succ]
    exact H.trans (mul_le_mul_of_nonneg_right (ih _ (by omega)) measureReal_nonneg)

lemma block_count {x : ℝ} (p : 1 ≤ x) {h : ℕ} (g : 4*x ≤ h*V.speed) :
    ∃ k n : ℕ, x ≤ k*V.speed ∧ n*k ≤ h ∧ h*V.speed ≤ 4*n*x := by
  let k := ⌈x/V.speed⌉₊
  let n := h/k
  have S := V.speed_pos
  have xp : 0 < x := by linarith
  have kp : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have L : x ≤ k*V.speed := (div_le_iff₀ S).mp (Nat.le_ceil _)
  have U : (k:ℝ) < x/V.speed+1 := Nat.ceil_lt_add_one (by positivity)
  have F : k*V.speed ≤ 2*x := by
    linarith [(lt_div_iff₀ S).mp (show (k:ℝ)-1 < x/V.speed by linarith),V.speed_lt]
  refine ⟨k,n,L,Nat.div_mul_le_self _ _,?_⟩
  have B : h < n*k+k := Nat.lt_div_mul_add kp
  have E := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr B.le) S.le
  rw [Nat.cast_add,Nat.cast_mul] at E
  linarith [mul_le_mul_of_nonneg_left F (Nat.cast_nonneg (α := ℝ) n)]

def avoidRate := driftConstant/4

lemma avoidRate_pos : 0 < avoidRate := div_pos driftConstant_pos (by norm_num)

theorem avoid_bound {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8)
    {h : ℕ} (g : 4*x ≤ h*V.speed) :
    (V.through h).real (V.Peak x)ᶜ ≤ exp (-(avoidRate*(h*V.speed)*(x*exp (-x)))) := by
  obtain ⟨k,n,l,u,b⟩ := V.block_count (by linarith : 1 ≤ x) g
  have D : (V.through k).real (V.Peak x)ᶜ ≤ exp (-(driftConstant*x^2*exp (-x))) := by
    rw [probReal_compl_eq_one_sub (word_meas _)]
    linarith [V.drift_lower p q l,add_one_le_exp (-(driftConstant*x^2*exp (-x)))]
  apply ((V.avoid_many x n k h u).trans (pow_le_pow_left₀ measureReal_nonneg D n)).trans
  rw [←Real.exp_nat_mul,exp_le_exp,avoidRate]
  have C := driftConstant_pos
  have xp : 0 < x := by linarith
  linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ driftConstant*x*exp (-x) by positivity)]

end Tilt
end KiwiLean.S0009
