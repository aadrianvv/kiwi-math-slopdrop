module

public import KiwiLean.P7a.Basic

/-! The finite minimization for the leading coefficient of the booksize. -/

@[expose] public section
namespace KiwiLean.P7a
open Finset

/-- The minimum over the baseline and all positive integer pairs `r,j`.
The three inequalities are the lower bounds `1/j`, `j/r`, and `1/2 - c/r`. -/
structure Optimal (c q : ℝ) : Prop where
  pos : 0 < q
  third : q ≤ 1 / 3
  attain : q = 1 / 3 ∨ ∃ r j : ℕ, 0 < r ∧ 0 < j ∧
    1 ≤ (j : ℝ) * q ∧ (j : ℝ) ≤ (r : ℝ) * q ∧ (r : ℝ) * (1 / 2 - q) ≤ c
  minimal : ∀ (r j : ℕ) (p : ℝ), 0 < r → 0 < j → 1 ≤ (j : ℝ) * p →
    (j : ℝ) ≤ (r : ℝ) * p → (r : ℝ) * (1 / 2 - p) ≤ c → q ≤ p

private noncomputable def candidate (c : ℝ) (r j : ℕ) : ℝ :=
  max (1 / (j : ℝ)) (max ((j : ℝ) / r) (1 / 2 - c / r))

private theorem candidate_le {c p : ℝ} {r j : ℕ} (hr : 0 < r) (hj : 0 < j) :
    candidate c r j ≤ p ↔
      1 ≤ (j : ℝ) * p ∧ (j : ℝ) ≤ (r : ℝ) * p ∧ (r : ℝ) * (1 / 2 - p) ≤ c := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [candidate, max_le_iff, max_le_iff, div_le_iff₀' hj', div_le_iff₀' hr',
    sub_le_comm, le_div_iff₀' hr']

/-- Only indices with `j ≤ r ≤ 6c` can improve upon the baseline. -/
theorem exists_optimal (c : ℝ) : ∃ q, Optimal c q := by
  let s := insert (1 / 3 : ℝ) ((Icc 1 ⌊6 * c⌋₊).biUnion fun r ↦
    (Icc 1 r).image (candidate c r))
  have hs : (1 / 3 : ℝ) ∈ s := mem_insert_self _ _
  let q := s.min' ⟨_, hs⟩
  have hq : q ≤ 1 / 3 := s.min'_le _ hs
  have ha : q = 1 / 3 ∨ ∃ r j : ℕ, 0 < r ∧ 0 < j ∧
      1 ≤ (j : ℝ) * q ∧ (j : ℝ) ≤ (r : ℝ) * q ∧ (r : ℝ) * (1 / 2 - q) ≤ c := by
    have hmem : q ∈ s := s.min'_mem _
    rcases mem_insert.mp hmem with he | h
    · exact Or.inl he
    obtain ⟨r, hr, h⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    have hr' : 0 < r := (mem_Icc.mp hr).1
    have hj' : 0 < j := (mem_Icc.mp hj).1
    exact Or.inr ⟨r, j, hr', hj', (candidate_le hr' hj').mp he.le⟩
  refine ⟨q, ?_, hq, ha, ?_⟩
  · rcases ha with he | ⟨r, j, _, _, h, _⟩
    · rw [he]; norm_num
    by_contra! hq'
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hq'
    linarith
  · intro r j p hr hj h₁ h₂ h₃
    by_cases hp : 1 / 3 ≤ p
    · exact hq.trans hp
    have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hp) (Nat.cast_nonneg (α := ℝ) r)
    have hrc : r ≤ ⌊6 * c⌋₊ := Nat.le_floor (by linarith only [hmul, h₃])
    have hjr : j ≤ r := (Nat.cast_le (α := ℝ)).mp (by
      linarith only [h₂, hmul, Nat.cast_nonneg (α := ℝ) r])
    have hmem : candidate c r j ∈ s := mem_insert_of_mem (mem_biUnion.mpr
      ⟨r, mem_Icc.mpr ⟨hr, hrc⟩, mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj, hjr⟩, rfl⟩⟩)
    exact (s.min'_le _ hmem).trans ((candidate_le hr hj).mpr ⟨h₁, h₂, h₃⟩)

variable {c q : ℝ}

/-- If there is slack in the edge budget and the first constraint, then
the second constraint cannot also be strict at the optimum. -/
theorem Optimal.cap (o : Optimal c q) {k r : ℕ} (hk : 1 < ((k : ℝ) + 1) * q)
    (hc : (r : ℝ) * (1 / 2 - q) < c) : (r : ℝ) * q ≤ (k : ℝ) + 1 := by
  by_contra! h
  have hr : 0 < r := by
    by_contra! h₀
    have : r = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hj : 0 < k + 1 := Nat.succ_pos _
  have hj' : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
  have hlt : candidate c r (k + 1) < q := by
    refine max_lt ((div_lt_iff₀' hj').mpr ?_) (max_lt ((div_lt_iff₀' hr').mpr ?_)
      (sub_lt_comm.mpr ((lt_div_iff₀' hr').mpr hc)))
    · simpa only [Nat.cast_add, Nat.cast_one] using hk
    · simpa only [Nat.cast_add, Nat.cast_one] using h
  obtain ⟨ha, hb, hd⟩ := (candidate_le (c := c) hr hj).mp le_rfl
  exact hlt.not_ge (o.minimal r (k + 1) _ hr hj ha hb hd)

/-- The integer part of the reciprocal of the optimum. -/
theorem exists_index (o : Optimal c q) :
    ∃ k : ℕ, 3 ≤ k ∧ (k : ℝ) * q ≤ 1 ∧ 1 < ((k : ℝ) + 1) * q := by
  refine ⟨⌊1 / q⌋₊, Nat.le_floor ?_, (le_div_iff₀ o.pos).mp
    (Nat.floor_le (div_nonneg zero_le_one o.pos.le)),
    (div_lt_iff₀ o.pos).mp (Nat.lt_floor_add_one _)⟩
  rw [le_div_iff₀ o.pos]
  norm_num
  linarith [o.third]

alias Optimal.exists_index := exists_index

end KiwiLean.P7a
