import KiwiLean.R404.TriangularShieldModeGeometry

/-! R404 §8, exact rectangle/hidden-block interaction. The zero
window can meet only the first reservoir; a joining window can meet
only its adjacent pair, and contains both boxes completely. Closed
crossing windows meet none of the withheld interiors. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private theorem reservoirBox_x_bounds {k l : ℕ} {j : Fin k} {x : Site}
    (hx : x ∈ shieldReservoirBox l j) :
    (8*((j.val:ℤ)+1)-1)*(l:ℤ) ≤ x.1 ∧ x.1 ≤ (8*((j.val:ℤ)+1)+1)*(l:ℤ) := by
  change x ∈ boxAround (shieldCenter l ((j.val:ℤ)+1)) l at hx
  rw [boxAround_eq_prod] at hx
  have h₁ := hx.1.1
  have h₂ := hx.1.2
  change 8*((j.val:ℤ)+1)*(l:ℤ)-(l:ℤ) ≤ x.1 at h₁
  change x.1 ≤ 8*((j.val:ℤ)+1)*(l:ℤ)+(l:ℤ) at h₂
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem shieldRootWindow_touches_first_only {k l : ℕ} (hl : 0 < l) {j : Fin k} {x : Site}
    (hx : x ∈ shieldReservoirBox l j) (hR : x ∈ shieldRootWindow l) : j.val = 0 := by
  by_contra hn
  have H : (15:ℤ) ≤ 8*((j.val:ℤ)+1)-1 := by omega
  have hl' : 0 < (l:ℤ) := by exact_mod_cast hl
  have H' := mul_le_mul_of_nonneg_right H hl'.le
  have hx' := (reservoirBox_x_bounds hx).1
  have hR' : x.1 ≤ 10*(l:ℤ) := hR.2.1
  nlinarith only [H',hx',hR',hl']

theorem shieldJoinWindow_touches_pair_only {k l : ℕ} (hl : 0 < l)
    {i : ShieldOpenIndex} (hi : i.1 ≠ 0) {j : Fin k} {x : Site}
    (hx : x ∈ shieldReservoirBox l j) (hR : x ∈ shieldOpenWindow l i) :
    (j.val:ℤ)+1 = i.2 ∨ (j.val:ℤ)+1 = i.2+1 := by
  rw [shieldOpenWindow,ite_eq_right hi] at hR
  obtain ⟨h₁,h₂⟩ := reservoirBox_x_bounds hx
  have hl' : 0 < (l:ℤ) := by exact_mod_cast hl
  have H₁ : i.2 ≤ (j.val:ℤ)+1 := by
    by_contra! hn
    have H : 8*((j.val:ℤ)+1)+1 < 8*i.2-2 := by omega
    exact (not_lt_of_ge ((show (8*i.2-2)*(l:ℤ) ≤ x.1 from hR.1).trans h₂))
      (mul_lt_mul_of_pos_right H hl')
  have H₂ : (j.val:ℤ)+1 ≤ i.2+1 := by
    by_contra! hn
    have H : 8*i.2+10 < 8*((j.val:ℤ)+1)-1 := by omega
    exact (not_lt_of_ge (h₁.trans (show x.1 ≤ (8*i.2+10)*(l:ℤ) from hR.2.1)))
      (mul_lt_mul_of_pos_right H hl')
  omega

namespace ShieldMode

variable {k l : ℕ} (m : ShieldMode k l) (hl : 0 < l)

theorem rootWindow_contains_boundary_of_touches (j : Fin k) {x : Site}
    (hx : x ∈ (m.layout hl).interior j) (hR : x ∈ shieldRootWindow l) :
    (m.layout hl).boundary j ⊆ shieldRootWindow l := by
  have he := shieldRootWindow_touches_first_only hl ((m j).inside_subset_box hx) hR
  intro z hz
  have H := (m j).boundary_subset_box hz
  have hJ : (j.val:ℤ)+1 = 1 := by rw [he]; norm_num
  rw [hJ] at H
  exact shieldRootWindow_contains_first_box l H

theorem joinWindow_contains_boundary_of_touches {i : ShieldOpenIndex} (hi : i.1 ≠ 0)
    (j : Fin k) {x : Site} (hx : x ∈ (m.layout hl).interior j) (hR : x ∈ shieldOpenWindow l i) :
    (m.layout hl).boundary j ⊆ shieldOpenWindow l i := by
  have hJ := shieldJoinWindow_touches_pair_only hl hi ((m j).inside_subset_box hx) hR
  intro z hz
  have H := (m j).boundary_subset_box hz
  rcases hJ with hJ | hJ
  · rw [hJ] at H
    exact shieldOpenWindow_contains_circuit_box l i H
  · rw [hJ] at H
    exact shieldOpenWindow_contains_next_box l i hi H

end ShieldMode

private theorem closed_window_x_bounds {k : ℕ} {i : ShieldClosedIndex}
    (hi : i ∈ shieldClosedIndices k) :
    -6 ≤ shieldClosedCenter k i-shieldClosedHalfWidth i ∧
      shieldClosedCenter k i+shieldClosedHalfWidth i ≤ 8*(k:ℤ)+6 := by
  rcases Finset.mem_union.mp hi with hi | hi
  · rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hF,hI⟩ := Finset.mem_product.mp hi
      obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hI
      have h₂ : i.1.val < 2 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hF
        rcases hF with H | H <;> rw [H] <;> decide
      unfold shieldClosedCenter shieldClosedHalfWidth
      rw [ite_eq_left h₂,ite_eq_left h₂]
      omega
    · obtain ⟨hF,hI⟩ := Finset.mem_product.mp hi
      obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hI
      have H : 2 ≤ i.1.val ∧ i.1.val < 4 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hF
        rcases hF with H | H <;> rw [H] <;> decide
      unfold shieldClosedCenter shieldClosedHalfWidth
      rw [ite_eq_right H.1.not_gt,ite_eq_left H.2,ite_eq_right H.1.not_gt]
      omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · change -6 ≤ -5-1 ∧ -5+1 ≤ 8*(k:ℤ)+6
      omega
    · change -6 ≤ (0+8*(k:ℤ)+5)-1 ∧ (0+8*(k:ℤ)+5)+1 ≤ 8*(k:ℤ)+6
      omega

theorem shieldClosedWindow_subset_rectangle {k l : ℕ} {i : ShieldClosedIndex}
    (hi : i ∈ shieldClosedIndices k) : shieldClosedWindow k l i ⊆ reservoirShieldRectangle k l := by
  obtain ⟨ha,hb⟩ := closed_window_x_bounds hi
  unfold shieldClosedWindow
  split_ifs <;> exact shieldWindow_subset_rectangle ha hb (by norm_num) (by norm_num)

theorem ShieldMode.closedWindow_subset_visible {k l : ℕ} (m : ShieldMode k l) (hl : 0 < l)
    {i : ShieldClosedIndex} (hi : i ∈ shieldClosedIndices k) :
    shieldClosedWindow k l i ⊆ (m.layout hl).visibleBox (shieldExtent k l) := by
  intro z hz
  refine ⟨?_,shieldRectangle_subset_extent k l (shieldClosedWindow_subset_rectangle hi hz)⟩
  intro j hj
  exact Set.disjoint_left.mp (shieldClosedWindow_disjoint_central hl hi)
    (shieldReservoirBox_subset_central j ((m j).inside_subset_box hj)) hz

#print axioms ShieldMode.rootWindow_contains_boundary_of_touches
#print axioms ShieldMode.joinWindow_contains_boundary_of_touches
#print axioms ShieldMode.closedWindow_subset_visible

end KiwiLean.R404.Triangular

