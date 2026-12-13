import KiwiLean.P9a.TotalDrift
import KiwiLean.P9a.PolynomialWidth

/-! Propagating the half-dimensional hypothesis by polynomial width. -/
namespace KiwiLean.P9a
noncomputable section

def widthCost (d : ℕ) := 17*(d:ℝ)^4
def PowerBound (d : ℕ) (C a : ℝ) :=
  ∀ P : Poly d, (P.vertices.card : ℝ) ≤ C * (P.pts.card : ℝ)^a

variable {m j d : ℕ} {C : ℝ}

theorem one_le_widthCost (hd : 1 ≤ d) : 1 ≤ widthCost d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hd))

private theorem widthCost_mono (h : j ≤ d) : widthCost j ≤ widthCost d := by
  unfold widthCost
  gcongr

private theorem lift_one (hm : 1 ≤ m) (hj : m ≤ j) (hd : j+1 ≤ d)
    (hC : 0 ≤ C) (h : PowerBound j C (drift m j)) :
    PowerBound (j+1) (C * (widthCost d)^(2/(m:ℝ))) (drift m (j+1:ℕ)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (m:ℝ) ≤ j := by exact_mod_cast hj
  have hw := one_le_widthCost (show 1 ≤ d by omega)
  obtain ⟨ha, ha', _⟩ := drift_range hm' hj'
  intro P
  rcases P.pts.eq_empty_or_nonempty with hem | hne
  · have hh : P.vertices = ∅ := Finset.eq_empty_of_forall_notMem
      (fun z hz ↦ by have hh := P.vertices_sub hz; simp [hem] at hh)
    rw [hh, Finset.card_empty, Nat.cast_zero]
    positivity
  have hL : (0:ℝ) < P.pts.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  obtain ⟨f, hf, hb⟩ := polynomial_width (Nat.succ_pos j) P
  have hb' : ((P.pts.image f).card : ℝ) ≤
      widthCost d * (P.pts.card:ℝ)^(1/((j:ℝ)+1)) := by
    rw [← Nat.cast_succ]
    exact hb.trans (mul_le_mul_of_nonneg_right (widthCost_mono hd) (by positivity))
  refine (P.total_slice hf hC ha ha' h).trans ?_
  rw [Nat.cast_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hb' (sub_nonneg.mpr ha'))
      (by positivity)).trans (width_cost_step hm' hj' hw hL)) hC

private theorem lift_many (hm : 1 ≤ m) (hC : 0 ≤ C) (h : TotalBound m C)
    (hj : m ≤ j) (hd : j ≤ d) :
    PowerBound j (C * (widthCost d)^(2*((j:ℝ)-m)/m)) (drift m j) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hw := one_le_widthCost (show 1 ≤ d by omega)
  induction j, hj using Nat.le_induction with
  | base =>
    rw [drift_start hm', sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one]
    exact h
  | succ j hj ih =>
    have hh := lift_one hm hj hd (by positivity) (ih (by omega))
    rw [mul_assoc, ← Real.rpow_add (by positivity),
      show 2*((j:ℝ)-m)/m + 2/(m:ℝ) = 2*(((j+1:ℕ):ℝ)-m)/m by rw [Nat.cast_succ]; ring] at hh
    exact hh

theorem half_lift (hm : 1 ≤ m) (hj : m ≤ j) (hd : j+1 ≤ 2*m)
    (hC : 0 ≤ C) (h : TotalBound m C) :
    PowerBound j (C * widthCost (j+1)^2) (drift m j) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : (j:ℝ)+1 ≤ 2*m := by exact_mod_cast hd
  have he : 2*((j:ℝ)-m)/m ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hw := one_le_widthCost (Nat.succ_pos j)
  have hk := Real.rpow_le_rpow_of_exponent_le hw he
  rw [Real.rpow_two] at hk
  intro P
  exact (lift_many hm hC h hj (Nat.le_succ j) P).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hC) (by positivity))

#print axioms half_lift
end
end KiwiLean.P9a
