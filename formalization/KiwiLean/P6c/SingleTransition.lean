import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The two leading endpoints cross exactly once. An elementary finite
Bernoulli argument gives strict decrease even on the closed interval. -/

namespace KiwiLean.P6c.Global
open Finset
noncomputable section

variable {r : ℕ}

private def base (r : ℕ) (D : ℝ) := 1 - D / r

def leadingOne (r : ℕ) (D : ℝ) : ℝ := 1 + D / (r * (1 - D))

def leadingAll (r : ℕ) (D : ℝ) : ℝ := (1 - D / r)⁻¹ ^ r

/-- Continuous extension of (F_r - 1) / (F_1 - 1). -/
def transitionRatio (r : ℕ) (D : ℝ) : ℝ :=
  ∑ j ∈ range r, (1 - D) * (base r D)⁻¹ ^ (j + 1)

private theorem base_pos (hr : 2 ≤ r) {x : ℝ} (hx : x ≤ 1) : 0 < base r x := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (r : ℝ))).mpr (by linarith))

private theorem ratio_term_mono (hr : 2 ≤ r) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) {k : ℕ} (hk : k ≤ r) :
    (1 - y) * (base r y)⁻¹ ^ k ≤ (1 - x) * (base r x)⁻¹ ^ k := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hx' := base_pos hr (hxy.le.trans hy)
  have hy' := base_pos hr hy
  have hrx : 0 < (r : ℝ) - x := by linarith
  have hry : 0 < (r : ℝ) - y := by linarith
  have hk' : (k : ℝ) * (1 - x) ≤ (r : ℝ) - x := by
    calc
      _ ≤ (r : ℝ) * (1 - x) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk) (by linarith)
      _ ≤ _ := by nlinarith
  let q := ((r : ℝ) - y) / ((r : ℝ) - x)
  have hq : q = base r y / base r x := by
    apply (div_eq_div_iff hrx.ne' hx'.ne').mpr
    unfold base
    field_simp
  have hq₀ : 0 ≤ q := div_nonneg hry.le hrx.le
  have hb := one_add_mul_sub_le_pow (by linarith : -1 ≤ q) k
  have he : 1 - y ≤ (1 - x) * (1 + (k : ℝ) * (q - 1)) := by
    have H := mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hxy.le)
    unfold q
    field_simp
    linarith only [H]
  have hp := he.trans (mul_le_mul_of_nonneg_left hb (by linarith))
  rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hx' _)] at hp
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos hy' _) (pow_pos hx' _)]
  exact hp

theorem transitionRatio_strict (hr : 2 ≤ r) :
    StrictAntiOn (transitionRatio r) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold transitionRatio
  apply Finset.sum_lt_sum
  · intro j hj
    exact ratio_term_mono hr hx.1 hxy hy.2 (mem_range.mp hj)
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hr₀ : (0 : ℝ) < r := by linarith
    simp only [zero_add, pow_one, ← div_eq_mul_inv]
    rw [div_lt_div_iff₀ (base_pos hr hy.2) (base_pos hr hx.2)]
    unfold base
    field_simp
    linarith only [mul_pos (show 0 < (r : ℝ) - 1 by linarith) (sub_pos.mpr hxy)]

theorem transitionRatio_continuous (hr : 2 ≤ r) :
    ContinuousOn (transitionRatio r) (Set.Icc 0 1) := by
  unfold transitionRatio
  apply continuousOn_finsetSum
  intro j _
  have hb : ContinuousOn (base r) (Set.Icc 0 1) := by unfold base; fun_prop
  exact (continuousOn_const.sub continuousOn_id).mul
    ((hb.inv₀ (fun _ hx ↦ (base_pos hr hx.2).ne')).pow _)

private theorem leadingOne_pos (hr : 2 ≤ r) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < leadingOne r x - 1 := by
  have hrr : 0 < r := by omega
  rw [leadingOne, add_sub_cancel_left]
  exact div_pos hx.1 (mul_pos (by positivity) (sub_pos.mpr hx.2))

private theorem transitionRatio_mul (hr : 2 ≤ r) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (leadingOne r x - 1) * transitionRatio r x = leadingAll r x - 1 := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h₁ := sub_pos.mpr hx.2
  have he : (leadingOne r x - 1) * (1 - x) = 1 - base r x := by
    rw [leadingOne, add_sub_cancel_left, base, sub_sub_cancel]
    field_simp
  let z := (base r x)⁻¹
  have hz : base r x * z = 1 := mul_inv_cancel₀ (base_pos hr hx.2.le).ne'
  calc
    _ = ∑ j ∈ range r, (z ^ (j + 1) - z ^ j) := by
      rw [transitionRatio, mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, he]
      change (1 - base r x) * z ^ (j + 1) = _
      rw [pow_succ', sub_mul, one_mul, ← mul_assoc, hz, one_mul]
    _ = _ := by
      rw [sum_range_sub (fun j ↦ z ^ j), pow_zero]
      rfl

theorem transitionRatio_eq (hr : 2 ≤ r) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    transitionRatio r x = (leadingAll r x - 1) / (leadingOne r x - 1) := by
  rw [eq_div_iff (leadingOne_pos hr hx).ne', mul_comm, transitionRatio_mul hr hx]

/-- At every smaller D the balanced endpoint strictly wins, at every
larger D the concentrated endpoint strictly wins, and the crossing is unique. -/
theorem single_transition (hr : 2 ≤ r) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (leadingOne r x < leadingAll r x ↔ x < c) ∧
      (leadingOne r x = leadingAll r x ↔ x = c) ∧
      (leadingAll r x < leadingOne r x ↔ c < x) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hz : transitionRatio r 0 = (r : ℝ) := by simp [transitionRatio, base]
  have ho : transitionRatio r 1 = 0 := by simp [transitionRatio]
  have hmid : (1 : ℝ) ∈ Set.Icc (transitionRatio r 1) (transitionRatio r 0) := by
    rw [hz, ho]
    exact ⟨zero_le_one, by linarith⟩
  obtain ⟨c,hc,he⟩ := (intermediate_value_Icc' (zero_le_one' ℝ)
    (transitionRatio_continuous hr)) hmid
  have hlo : 0 < c := by
    by_contra! h
    rw [le_antisymm h hc.1, hz] at he
    linarith
  have hhi : c < 1 := by
    by_contra! h
    rw [le_antisymm hc.2 h, ho] at he
    linarith
  refine ⟨c, ⟨hlo,hhi⟩, ?_⟩
  intro x hx
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hmul := transitionRatio_mul hr hx
  have hp := leadingOne_pos hr hx
  rcases lt_trichotomy x c with h | h | h
  · have H := transitionRatio_strict hr hx' hc h
    rw [he] at H
    have hf : leadingOne r x < leadingAll r x := by
      linarith [mul_lt_mul_of_pos_left H hp]
    exact ⟨iff_of_true hf h, iff_of_false hf.ne h.ne, iff_of_false hf.not_gt h.not_gt⟩
  · rw [← h] at he
    rw [he] at hmul
    have hf : leadingOne r x = leadingAll r x := by linarith
    subst x
    simp [hf]
  · have H := transitionRatio_strict hr hc hx' h
    rw [he] at H
    have hf : leadingAll r x < leadingOne r x := by
      linarith [mul_lt_mul_of_pos_left H hp]
    exact ⟨iff_of_false hf.not_gt h.not_gt, iff_of_false hf.ne' h.ne', iff_of_true hf h⟩

theorem unique_transition (hr : 2 ≤ r) :
    ∃! c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧ leadingOne r c = leadingAll r c := by
  obtain ⟨c,hc,h⟩ := single_transition hr
  exact ⟨c, ⟨hc, (h c hc).2.1.mpr rfl⟩, fun x hx ↦ (h x hx.1).2.1.mp hx.2⟩

#print axioms transitionRatio_strict
#print axioms transitionRatio_eq
#print axioms single_transition
#print axioms unique_transition
end
end KiwiLean.P6c.Global
