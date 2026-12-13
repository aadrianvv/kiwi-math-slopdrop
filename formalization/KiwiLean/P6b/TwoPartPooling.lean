import KiwiLean.P6b.TwoPartSegment

/-! Geometric subadditivity removes the distinction between one long
incomparable segment and several shorter ones. A single truncation level
controls the full multiplier even as the burden diverges. -/
namespace KiwiLean.P6b.TwoPart
open Finset Filter Topology
open scoped Classical
noncomputable section

def extra (b : ℝ) (r : ℕ) : ℝ := ∑ s ∈ range r, b^(s+1)

theorem series_decomp (b : ℝ) (r : ℕ) : series b r = 1+extra b r := by
  rw [series,sum_range_succ',pow_zero,add_comm]
  rfl

variable {b : ℝ}

theorem extra_mono (hb : 0 ≤ b) : Monotone (extra b) :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ pow_nonneg hb _)

theorem extra_subadd (hb : 0 ≤ b) (hb' : b ≤ 1) (r s : ℕ) :
    extra b (r+s) ≤ extra b r + extra b s := by
  unfold extra
  rw [sum_range_add]
  refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
  rw [Nat.add_assoc,pow_add]
  exact mul_le_of_le_one_left (pow_nonneg hb _) (pow_le_one₀ hb hb')

theorem pooled_extra {Z : Type} [Fintype Z] (l : Z → ℕ) (H : ℕ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) {h : ℕ} (hh : h ≤ ∑ z, l z) :
    series b (min h H) ≤ 1+∑ z, extra b (min H (l z)) := by
  have hsum (S : Finset Z) :
      extra b (min (∑ z ∈ S, l z) H) ≤ ∑ z ∈ S, extra b (min H (l z)) := by
    induction S using Finset.induction_on with
    | empty => simp [extra]
    | @insert z S hz ih =>
      rw [sum_insert hz,sum_insert hz]
      refine (extra_mono hb (show min (l z + ∑ y ∈ S, l y) H ≤
        min H (l z) + min (∑ y ∈ S, l y) H by omega)).trans ?_
      exact (extra_subadd hb hb' _ _).trans (add_le_add le_rfl ih)
  rw [series_decomp]
  exact add_le_add le_rfl ((extra_mono hb (min_le_min hh le_rfl)).trans (hsum univ))

theorem series_truncate (hb : 0 ≤ b) (hb' : b < 1) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ H : ℕ, ∀ h : ℕ, (1-ε)*series b h ≤ series b (min h H) := by
  obtain ⟨H,hH⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').eventually_lt_const hε).exists
  refine ⟨H,?_⟩
  intro h
  rcases le_total h H with hl|hl
  · rw [min_eq_left hl]
    exact mul_le_of_le_one_left (sum_nonneg (fun _ _ ↦ pow_nonneg hb _)) (by linarith)
  · rw [min_eq_right hl]
    have h₀ : b^(H+1) ≤ ε := (pow_le_pow_of_le_one hb hb'.le (Nat.le_succ H)).trans hH.le
    refine (mul_le_mul_of_nonneg_left (series_upper hb hb' h)
      (sub_nonneg.mpr hε'.le)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (sub_pos.mpr hb'),series,geom_sum_mul_neg]
    exact sub_le_sub_left h₀ _

#print axioms pooled_extra
#print axioms series_truncate
end
end KiwiLean.P6b.TwoPart
