import KiwiLean.P9a.TotalLine
import KiwiLean.P9a.TotalLift
import KiwiLean.P9a.FrameBudget

/-! The two branches of the total-count recurrence. -/
namespace KiwiLean.P9a
open _root_.KiwiLean.P9a.Geometry
noncomputable section

def thinFee (d : ℕ) := (16*(d:ℝ)^6+1) ^ (2/(d:ℝ))
def bulkFee (d : ℕ) := widthCost d ^ 2 * Frame.scaleCost d * (1+2/saving d)

variable {j m d : ℕ} {A B C : ℝ}

theorem thinFee_nonneg (d : ℕ) : 0 ≤ thinFee d := by unfold thinFee; positivity
theorem bulkFee_nonneg (d : ℕ) : 0 ≤ bulkFee d := by
  unfold bulkFee Frame.scaleCost Frame.layerCost saving
  positivity

private theorem thin_branch {P : Poly (j+1)} (F : Frame P) (hj : 1 ≤ j)
    (ht : ShortDual (transported F.g) (((j+1:ℕ):ℝ)^3/capRadius (j+1)))
    (hA : 0 ≤ A) (ha : TotalBound j A) :
    (P.vertices.card : ℝ) ≤ A * thinFee (j+1) * (P.pts.card : ℝ)^exponent (j+1:ℕ) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hL : (1:ℝ) ≤ P.pts.card := by
    exact_mod_cast (show 1 ≤ P.pts.card from Finset.card_pos.mpr ⟨_, F.ho⟩)
  obtain ⟨f, hf, hw⟩ := F.thin_levels (Nat.succ_pos j) ht
  have he : exponent j ≤ exponent (j+1:ℕ) := by
    rw [exponent, exponent, Nat.cast_succ]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith)) _
  refine (P.total_slice hf hA (exponent_nonneg hj') (exponent_le_one (by positivity)) ha).trans ?_
  rw [mul_assoc, thinFee, show 1 - exponent j = 2/((j+1:ℕ):ℝ) by
    rw [exponent, sub_sub_cancel, Nat.cast_succ]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.rpow_le_rpow (by positivity) hw (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hL he) (by positivity) (by positivity)) hA

private theorem bulk_branch {P : Poly (j+1)} (F : Frame P)
    (ht : ¬ShortDual (transported F.g) (((j+1:ℕ):ℝ)^3/capRadius (j+1)))
    (hm : 1 ≤ m) (hj : m ≤ j) (hd : j+1 ≤ 2*m)
    (hB : 0 ≤ B) (hb : TotalBound m B) :
    (P.vertices.card : ℝ) ≤ B * bulkFee (j+1) * (P.pts.card : ℝ)^exponent (j+1:ℕ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (m:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨h0, h1, _⟩ := drift_range hm' hj'
  have hg : drift m j + saving (j+1:ℕ) ≤ exponent (j+1:ℕ) := by
    rw [Nat.cast_succ]
    exact drift_gap hm' hj' (by exact_mod_cast hd)
  have hc : 0 ≤ B * widthCost (j+1)^2 := by positivity
  exact (F.large_branch ht hc h0 h1 (by unfold saving; positivity) hg
    (half_lift hm hj hd hB hb)).trans_eq (by unfold bulkFee; ring)

theorem total_step (hd : 2 ≤ d) (hm : 1 ≤ m) (hj : m < d) (ha : d ≤ 2*m)
    (hA : 0 ≤ A) (h₁ : TotalBound (d-1) A) (hB : 0 ≤ B) (h₂ : TotalBound m B)
    (ht : A * thinFee d ≤ C) (hb : B * bulkFee d ≤ C) : TotalBound d C := by
  obtain _ | j := d
  · omega
  rw [Nat.succ_sub_one] at h₁
  intro P
  rcases P.pts.eq_empty_or_nonempty with hem | hne
  · have hh : P.vertices = ∅ := Finset.eq_empty_of_forall_notMem
      (fun z hz ↦ by have hh := P.vertices_sub hz; simp [hem] at hh)
    have hc := (mul_nonneg hA (thinFee_nonneg _)).trans ht
    rw [hh, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨F⟩ := frame_exists (by omega) P hne
  by_cases h : ShortDual (transported F.g) (((j+1:ℕ):ℝ)^3/capRadius (j+1))
  · exact (thin_branch F (by omega) h hA h₁).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  exact (bulk_branch F h hm (by omega) ha hB h₂).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

#print axioms total_step
end
end KiwiLean.P9a
