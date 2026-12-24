module

public import KiwiLean.P5a.SparseSummed

/-! # Joint event for all sparse frontiers and resolutions

The probability budget accounts for two spatial comparisons per depth
and dyadic density. No union over the selected subset, resolution, or
schedule is necessary to bound the charges in the actual streams. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset Filter MeasureTheory Real ClockGrid SparseReplay

set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n : ℕ} {C : ℝ}

private theorem slot_scale {L : ℝ} {j : ℕ} (hL : 2 ≤ L) (hh : L^4 ≤ (2:ℝ)^(j+1)) :
    3 ≤ j+1 ∧ L ≤ (2:ℝ)^(j+1-3) ∧ L ≤ (2:ℝ)^j := by
  have hj : 4 ≤ j+1 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((pow_le_pow_left₀ (by norm_num) hL 4).trans hh)
  have he : (2:ℝ)^(j+1-3) * 2^3 = (2:ℝ)^(j+1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have h₀ : 0 ≤ L := by linarith
  have ha := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3) h₀
  have h : L ≤ (2:ℝ)^(j+1-3) := by linarith only [ha,he,hh]
  exact ⟨by omega,h,h.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

theorem ClockLaw.scan_inputs (h : ClockLaw X μ) (hn : 2 ≤ n) (hd : 2^d ≤ n)
    (hL : 2 ≤ log n) (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 2 * (1/(n:ℝ)^8) ∧ ∀ ω ∉ E, ∀ j ≤ d,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
      ScanInputs (clock μ (X 0)) (walk (sample X ω)) n r d (log n) ((2:ℝ)^j)
        (movingConstant μ X C) (movingConstant μ X (12*C)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let P (p : ℕ × ℕ) (ω : Ω) :=
    let j := p.1
    let l := p.2
    let K := clock μ (X 0)
    let S := walk (sample X ω)
    l+1 ≤ d → (log n)^4 ≤ (2:ℝ)^(l+1) →
    occupation K S n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
      3 ≤ l+1 ∧ LevelErrors K S n r d l
        (splitBudget d ((2:ℝ)^j) (movingConstant μ X C)) ∧
        SlotBound K S n r d (l+1)
          (skipBudget d ((2:ℝ)^j) (movingConstant μ X (12*C)))
  have hsingle (p : ℕ × ℕ) : ∃ E : Set Ω, μ.real E ≤ 2 * (1/(n:ℝ)^10) ∧
      ∀ ω ∉ E, P p ω := by
    obtain ⟨j,l⟩ := p
    by_cases h₁ : l+1 ≤ d ∧ (log n)^4 ≤ (2:ℝ)^(l+1)
    · obtain ⟨h₀,h₂,h₃⟩ := slot_scale hL h₁.2
      obtain ⟨E,hE,he⟩ := h.dense_errors (ρ := (2:ℝ)^j) hn h₁.1 h₃
        (one_le_pow₀ (by norm_num)) hC hc r
      obtain ⟨F,hF,hf⟩ := h.skip_slots (ρ := (2:ℝ)^j) hn h₀ h₁.1 h₂
        (one_le_pow₀ (by norm_num)) hC hc r
      refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
        (two_mul _).symm),?_⟩
      intro ω hω
      dsimp only [P]
      intro _ _ hocc
      exact ⟨h₀,he ω (fun a => hω (Or.inl a)) hocc,hf ω (fun a => hω (Or.inr a)) hocc⟩
    exact ⟨∅,by rw [measureReal_empty]; positivity,fun _ _ h₂ h₃ => False.elim (h₁ ⟨h₂,h₃⟩)⟩
  choose E hE he using hsingle
  let T := range (d+1) ×ˢ range (d+1)
  have ht : (T.card : ℝ) ≤ (n:ℝ)^2 := by
    have hh : d+1 ≤ n := d.lt_two_pow_self.trans_le hd
    rw [show T.card = (d+1)*(d+1) by simp [T], Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hh) 2
  refine ⟨⋃ p ∈ T, E p,?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun p _ => hE p).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp
  intro ω hω j hj hocc l hld hl
  have hp : (j,l) ∈ T := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  exact he (j,l) ω (fun a => hω (Set.mem_iUnion₂.mpr ⟨(j,l),hp,a⟩)) hld hl hocc

end KiwiLean.P5a
