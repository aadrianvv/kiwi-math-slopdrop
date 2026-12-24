import KiwiLean.R411.ShortReference

/-! # Exact comparisons at the twenty-two complementary orders 4,…,25 -/
namespace KiwiLean.R411.Short
variable {r : ℕ}

private def q (r : ℕ) : ℚ := 0.29*(1-(r:ℚ)/100)^2

private def closeCost (r : ℕ) : ℚ :=
  2/(2*(100-(r:ℚ))+1)*(2.719*(1/(1+q r))^(r-1)) +
  (1+((r:ℚ)-1)/151)*(1-(q r)^2)*(1-q r)^(r-2)/(r-1:ℚ)

private def centerCost (r : ℕ) : ℚ :=
  (1+1.16*(1+0.32*r))^2 * (if r ≤ 5 then 2 else 5) / r *
    ((((r:ℚ)-1)/(r-2))^2*(2*r-1))^(r-2)

set_option maxHeartbeats 1500000 in
private theorem checks :
    ∀ i : Fin 26, 4 ≤ i.val →
      closeCost i.val ≤ 0.39*0.84^i.val ∧
      centerCost i.val ≤ (0.39*0.84^i.val)^2 * 100^(i.val-1) ∧
      (5 ≤ i.val → centerCost i.val ≤ (0.49*i.val)^2 * 100^(i.val-3)) := by
  decide +kernel

noncomputable def lower (r : ℕ) := 0.29*(1-(r:ℝ)/100)^2

noncomputable def pre (r : ℕ) : ℝ := if r ≤ 5 then 2 else 5

noncomputable def cost (r : ℕ) : ℝ :=
  (1+1.16*(1+0.32*r))^2 * pre r / r *
    ((((r:ℝ)-1)/(r-2))^2*(2*r-1))^(r-2)

theorem close_cost (hl : 4 ≤ r) (hu : r ≤ 25) :
    2/(2*(100-(r:ℝ))+1)*(2.719*(1/(1+lower r))^(r-1)) +
    (1+((r:ℝ)-1)/151)*(1-(lower r)^2)*(1-lower r)^(r-2)/(r-1:ℝ) ≤
    0.39*0.84^r := by
  have h := (Rat.cast_le (K := ℝ)).mpr (checks ⟨r,by omega⟩ hl).1
  dsimp only [closeCost,q] at h
  unfold lower
  push_cast at h ⊢
  exact h

theorem center_cost (hl : 4 ≤ r) (hu : r ≤ 25) :
    cost r ≤ (0.39*0.84^r)^2 * 100^(r-1) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (checks ⟨r,by omega⟩ hl).2.1
  dsimp only [centerCost] at h
  unfold cost pre
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h

theorem center_prev (hl : 5 ≤ r) (hu : r ≤ 25) :
    cost r ≤ (0.49*r)^2 * 100^(r-3) := by
  have h := (Rat.cast_le (K := ℝ)).mpr ((checks ⟨r,by omega⟩ (show 4 ≤ r by omega)).2.2 hl)
  dsimp only [centerCost] at h
  unfold cost pre
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h

#print axioms center_prev
#print axioms close_cost
end KiwiLean.R411.Short
