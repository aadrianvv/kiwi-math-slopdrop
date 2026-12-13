import Mathlib

/-! Exact lattice-score comparison. At least one of the two remaining
indices is free of penalties. Ties are settled at the smaller index. -/
namespace KiwiLean.P6b.Spread
noncomputable section

def offsetScore (γ J : ℝ) (h : ℕ → ℕ) (j : ℕ) : ℝ :=
  Real.exp (-γ*((j:ℝ)-J))/((h j:ℝ)+1)

def candidateMaximum (γ J : ℝ) (h : ℕ → ℕ) : ℝ :=
  max (offsetScore γ J h ⌊J⌋₊)
    (max (offsetScore γ J h ⌈J⌉₊) (offsetScore γ J h (⌈J⌉₊+1)))

def leftIndex (J : ℝ) (h : ℕ → ℕ) :=
  if h ⌈J⌉₊ = 0 then ⌊J⌋₊ else ⌈J⌉₊

def rightIndex (J : ℝ) (h : ℕ → ℕ) :=
  if h ⌈J⌉₊ = 0 then ⌈J⌉₊ else ⌈J⌉₊+1

def bestIndex (γ J : ℝ) (h : ℕ → ℕ) : ℕ :=
  if (h (leftIndex J h):ℝ)+1 ≤ Real.exp (γ*((rightIndex J h:ℝ)-leftIndex J h))
  then leftIndex J h else rightIndex J h

variable {γ J : ℝ} {h : ℕ → ℕ} {i j : ℕ}

theorem free_le_score (hj : h j = 0) :
    offsetScore γ J h j ≤ offsetScore γ J h i ↔
      (h i:ℝ)+1 ≤ Real.exp (γ*((j:ℝ)-i)) := by
  rw [offsetScore, hj, Nat.cast_zero, zero_add, div_one, offsetScore,
    le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ (Real.exp_pos _),
    ← Real.exp_sub, show -γ*((i:ℝ)-J) - -γ*((j:ℝ)-J) = γ*((j:ℝ)-i) by ring]

theorem score_le_free (hj : h j = 0) :
    offsetScore γ J h i ≤ offsetScore γ J h j ↔
      Real.exp (γ*((j:ℝ)-i)) ≤ (h i:ℝ)+1 := by
  rw [offsetScore, offsetScore, hj, Nat.cast_zero, zero_add, div_one,
    div_le_iff₀ (by positivity), mul_comm (Real.exp _) ((h i:ℝ)+1),
    ← div_le_iff₀ (Real.exp_pos _),
    ← Real.exp_sub, show -γ*((i:ℝ)-J) - -γ*((j:ℝ)-J) = γ*((j:ℝ)-i) by ring]

theorem score_le_earlier_free (hγ : 0 ≤ γ) (hj : h j = 0) (hji : j ≤ i) :
    offsetScore γ J h i ≤ offsetScore γ J h j := by
  rw [score_le_free hj]
  have hji' : (j:ℝ) ≤ i := by exact_mod_cast hji
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.mpr hji'))
  exact he.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The extra candidate after the ceiling matters only if the
ceiling itself costs something. In that case the floor is redundant. -/
theorem candidate_pair (hγ : 0 ≤ γ) (hf : h (⌈J⌉₊+1) = 0)
    (hc : h ⌈J⌉₊ ≠ 0 → ⌊J⌋₊ ≠ ⌈J⌉₊ → Real.exp (2*γ) ≤ (h ⌊J⌋₊:ℝ)+1) :
    candidateMaximum γ J h =
      max (offsetScore γ J h (leftIndex J h)) (offsetScore γ J h (rightIndex J h)) := by
  unfold candidateMaximum leftIndex rightIndex
  split_ifs with h₀
  · rw [max_eq_left (score_le_earlier_free (J := J) hγ h₀ (Nat.le_succ _))]
  · rw [max_eq_right]
    by_cases he : ⌊J⌋₊ = ⌈J⌉₊
    · rw [he]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      rw [score_le_free hf]
      refine le_trans (Real.exp_le_exp.mpr ?_) (hc h₀ he)
      have hgap : (⌈J⌉₊:ℝ) ≤ (⌊J⌋₊:ℝ)+1 := by exact_mod_cast Nat.ceil_le_floor_add_one J
      rw [Nat.cast_add, Nat.cast_one, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) hγ

theorem right_free (hf : h (⌈J⌉₊+1) = 0) : h (rightIndex J h) = 0 := by
  unfold rightIndex
  split <;> assumption

theorem bestIndex_score (hγ : 0 ≤ γ) (hf : h (⌈J⌉₊+1) = 0)
    (hc : h ⌈J⌉₊ ≠ 0 → ⌊J⌋₊ ≠ ⌈J⌉₊ → Real.exp (2*γ) ≤ (h ⌊J⌋₊:ℝ)+1) :
    offsetScore γ J h (bestIndex γ J h) = candidateMaximum γ J h := by
  rw [candidate_pair hγ hf hc]
  unfold bestIndex
  split
  next he => exact (max_eq_left ((free_le_score (right_free hf)).mpr he)).symm
  next he => exact (max_eq_right ((score_le_free (right_free hf)).mpr (le_of_not_ge he))).symm

theorem bestIndex_cost (hγ : 0 ≤ γ) (hf : h (⌈J⌉₊+1) = 0) :
    (h (bestIndex γ J h):ℝ)+1 ≤ Real.exp γ := by
  have hg : rightIndex J h ≤ leftIndex J h + 1 := by
    unfold rightIndex leftIndex
    split_ifs
    · exact Nat.ceil_le_floor_add_one J
    · exact le_rfl
  have hg' : (rightIndex J h:ℝ) ≤ (leftIndex J h:ℝ)+1 := by exact_mod_cast hg
  unfold bestIndex
  split
  next he =>
    refine he.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_of_le_one_right hγ (by linarith)
  next =>
    rw [right_free hf, Nat.cast_zero, zero_add]
    exact Real.one_le_exp_iff.mpr hγ

theorem bestIndex_bounds (γ J : ℝ) (h : ℕ → ℕ) :
    ⌊J⌋₊ ≤ bestIndex γ J h ∧ bestIndex γ J h ≤ ⌈J⌉₊+1 := by
  have hh := Nat.floor_le_ceil J
  unfold bestIndex leftIndex rightIndex
  split_ifs <;> omega

theorem bestIndex_range (γ : ℝ) (h : ℕ → ℕ) (hJ : 0 ≤ J) :
    -1 ≤ (bestIndex γ J h:ℝ)-J ∧ (bestIndex γ J h:ℝ)-J ≤ 2 := by
  obtain ⟨hl,hu⟩ := bestIndex_bounds γ J h
  have hl' : (⌊J⌋₊:ℝ) ≤ bestIndex γ J h := by exact_mod_cast hl
  have hu' : (bestIndex γ J h:ℝ) ≤ (⌈J⌉₊:ℝ)+1 := by exact_mod_cast hu
  constructor
  · linarith [Nat.lt_floor_add_one J]
  · linarith [Nat.ceil_lt_add_one hJ]

theorem candidate_lower (hγ : 0 ≤ γ) (hJ : 0 ≤ J) (hf : h (⌈J⌉₊+1) = 0) :
    Real.exp (-2*γ) ≤ candidateMaximum γ J h := by
  unfold candidateMaximum
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [offsetScore, hf, Nat.cast_zero, zero_add, div_one, Real.exp_le_exp,
    Nat.cast_add, Nat.cast_one, show -2*γ = -γ*2 by ring]
  exact mul_le_mul_of_nonpos_left (by linarith [Nat.ceil_lt_add_one hJ]) (neg_nonpos.mpr hγ)

#print axioms candidate_pair
#print axioms bestIndex_score
#print axioms bestIndex_cost
#print axioms bestIndex_range
#print axioms candidate_lower
end
end KiwiLean.P6b.Spread
