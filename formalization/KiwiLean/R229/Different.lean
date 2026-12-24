import KiwiLean.R229.Central
import Mathlib.Tactic

namespace KiwiLean.R229

variable {r : ℕ}

def otherSum (V : Fin r → ℕ) (i : Fin r) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, (V j : ℤ)

structure DistinctHeads (A B : Fin r → ℕ) (i j : Fin r) where
  hAB : nint A = nint B
  hij : i ≠ j
  hAi : threshold A B ≤ (A i : ℤ)
  hBj : threshold A B ≤ (B j : ℤ)
  hAunique : ∀ k, k ≠ i → A k < A i
  hBunique : ∀ k, k ≠ j → B k < B j
  hgap : nint A - threshold A B < threshold A B

theorem otherSum_add_head (V : Fin r → ℕ) (i : Fin r) :
    otherSum V i + (V i : ℤ) = nint V := by
  have h := Finset.sum_erase_add Finset.univ (fun j => (V j : ℤ)) (Finset.mem_univ i)
  rw [otherSum, nint, deg]
  push_cast
  exact h

theorem coord_le_otherSum_of_ne {V : Fin r → ℕ} {i j : Fin r} (h : j ≠ i) :
    (V j : ℤ) ≤ otherSum V i := by
  rw [otherSum]
  refine Finset.single_le_sum (f := fun k : Fin r => (V k : ℤ))
    (s := Finset.univ.erase i) (fun k _ => by positivity) ?_
  exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩

theorem otherSum_mono {V W : Fin r → ℕ} (h : ∀ i, V i ≤ W i) (i : Fin r) :
    otherSum V i ≤ otherSum W i := by
  apply Finset.sum_le_sum
  intro j _
  exact_mod_cast h j

theorem otherSum_le_sub_of_le_head {V : Fin r → ℕ} {i : Fin r} {b : ℤ}
    (hb : b ≤ (V i : ℤ)) : otherSum V i ≤ nint V - b := by
  have h := otherSum_add_head V i
  omega

theorem distinct_central_data {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) :
    maxCoord (cap A B) ≤ nint A - threshold A B ∧
      nint (cap A B) ≤ 2 * (nint A - threshold A B) ∧
      supportStart (cap A B) ≤ nint A - threshold A B := by
  let C := cap A B
  let T := nint A - threshold A B
  have hT0 : 0 ≤ T := by
    have hi := coord_le_nint A i
    have hi' := h.hAi
    dsimp [T]
    omega
  have hOA : otherSum A i ≤ T := otherSum_le_sub_of_le_head h.hAi
  have hOB : otherSum B j ≤ T := by
    have hb := otherSum_le_sub_of_le_head (V := B) (i := j) h.hBj
    rw [← h.hAB] at hb
    exact hb
  have hCi : (C i : ℤ) ≤ T := by
    change (cap A B i : ℤ) ≤ T
    have hle : (cap A B i : ℤ) ≤ (B i : ℤ) := by exact_mod_cast cap_le_right A B i
    have hco := coord_le_otherSum_of_ne (V := B) (i := j) (j := i) h.hij
    omega
  have hmax : maxCoord C ≤ T := by
    apply (maxCoord_le_iff C T hT0).mpr
    intro k
    change (cap A B k : ℤ) ≤ T
    by_cases hki : k = i
    · subst k
      exact hCi
    · have hle : (cap A B k : ℤ) ≤ (A k : ℤ) := by exact_mod_cast cap_le_left A B k
      have hco := coord_le_otherSum_of_ne (V := A) (i := i) (j := k) hki
      omega
  have hOC : otherSum C i ≤ otherSum A i := otherSum_mono (cap_le_left A B) i
  have hc2 : nint C ≤ 2 * T := by
    have hs := otherSum_add_head C i
    omega
  have hs : supportStart C ≤ T := by
    apply max_le
    · exact (halfCeil_le_iff (nint_nonneg C) T).mpr hc2
    · exact hmax
  exact ⟨hmax, hc2, hs⟩

theorem hseq_central_step_eq_drop_of_distinct {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {k : ℤ}
    (hkT : nint A - threshold A B ≤ k) (hk : k < threshold A B) :
    hseq A B (k + 1) - hseq A B k = D (cap A B) k := by
  obtain ⟨-, hc2, hs⟩ := distinct_central_data h
  have hS : Sseq A B k = Sseq A B (k + 1) := Sseq_flat_of_middle h.hAB hkT hk
  have hupper : 2 * k ≥ nint (cap A B) := by omega
  have hg := p_gain_upper (V := cap A B) (k := k) hupper
  simp only [Sseq] at hS
  simp only [hseq]
  linarith

theorem hseq_strict_central_of_distinct {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {k : ℤ}
    (hkT : nint A - threshold A B ≤ k) (hk : k < threshold A B)
    (hkc : k ≤ nint (cap A B)) : hseq A B k < hseq A B (k + 1) := by
  obtain ⟨-, -, hs⟩ := distinct_central_data h
  have hstep := hseq_central_step_eq_drop_of_distinct h hkT hk
  have hD : 0 < D (cap A B) k :=
    (D_pos_start (cap A B) k).mpr ⟨le_trans hs hkT, hkc⟩
  linarith

theorem hseq_flat_central_of_distinct {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {k : ℤ}
    (hkT : nint A - threshold A B ≤ k) (hk : k < threshold A B)
    (hkc : nint (cap A B) < k) : hseq A B k = hseq A B (k + 1) := by
  have hstep := hseq_central_step_eq_drop_of_distinct h hkT hk
  have hD : D (cap A B) k = 0 := D_eq_zero_of_deg_lt hkc
  linarith

theorem upperResidual_pos_of_distinct_flat {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {ℓ : ℤ} (hℓB : threshold A B ≤ ℓ)
    (hℓE : ℓ ≤ nint A) (hc : nint (cap A B) < threshold A B) :
    0 < upperResidual A B ℓ := by
  have hDzero : D (cap A B) (threshold A B) = 0 := D_eq_zero_of_deg_lt hc
  have hDsum : 0 < dropSum A B (threshold A B) := by
    apply (dropSum_pos_iff h.hAB _).mpr
    constructor
    · exact le_refl _
    · have hi := coord_le_nint A i
      omega
  have hres : 0 < upperResidual A B (threshold A B) := by
    rw [upperResidual, hDzero]
    simpa using hDsum
  exact upperResidual_pos_of_pos_of_threshold h.hAB hℓB (le_refl _) hℓE hres

theorem hseq_strict_upper_of_distinct_flat {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {ℓ : ℤ} (hℓB : threshold A B ≤ ℓ)
    (hℓE : ℓ ≤ nint A) (hc : nint (cap A B) < threshold A B) :
    hseq A B (ℓ + 1) < hseq A B ℓ := by
  have hres := upperResidual_pos_of_distinct_flat h hℓB hℓE hc
  have hh := halfCeil_le_threshold A B h.hAB
  have huB : 2 * threshold A B ≥ nint A := upper_of_halfCeil_le (nint_nonneg A) hh
  have huℓ : 2 * ℓ ≥ nint A := by omega
  exact hseq_strict_upper_of_residual_pos h.hAB huℓ hres

theorem nonincreasing_tail_of_distinct {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {k ℓ : ℤ} (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ)
    (hℓE : ℓ ≤ nint A) (hstep : hseq A B (k + 1) ≤ hseq A B k) :
    hseq A B (ℓ + 1) ≤ hseq A B ℓ := by
  by_cases hkLower : k < nint A - threshold A B
  · have ht := hseq_strict_lower_of_lt_threshold h.hAB hk0 hkLower
    omega
  · by_cases hkCentral : k < threshold A B
    · have hkT : nint A - threshold A B ≤ k := by omega
      by_cases hkc : k ≤ nint (cap A B)
      · have ht := hseq_strict_central_of_distinct h hkT hkCentral hkc
        omega
      · have hcK : nint (cap A B) < k := by omega
        have hcB : nint (cap A B) < threshold A B := lt_trans hcK hkCentral
        by_cases hℓCentral : ℓ < threshold A B
        · have hℓT : nint A - threshold A B ≤ ℓ := by omega
          have hcℓ : nint (cap A B) < ℓ := by omega
          have hf := hseq_flat_central_of_distinct h hℓT hℓCentral hcℓ
          omega
        · have hℓB : threshold A B ≤ ℓ := by omega
          have hres := upperResidual_pos_of_distinct_flat h hℓB hℓE hcB
          have hh := halfCeil_le_threshold A B h.hAB
          have huℓ : 2 * ℓ ≥ nint A :=
            upper_of_halfCeil_le (nint_nonneg A) (le_trans hh hℓB)
          have ht := hseq_strict_upper_of_residual_pos h.hAB huℓ hres
          omega
    · exact nonincreasing_tail_of_upper h.hAB (le_of_not_gt hkCentral) hkℓ hℓE hstep

#print axioms KiwiLean.R229.distinct_central_data
theorem strict_tail_of_distinct {A B : Fin r → ℕ} {i j : Fin r}
    (h : DistinctHeads A B i j) {k ℓ : ℤ} (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ)
    (hℓE : ℓ ≤ nint A) (hstep : hseq A B (k + 1) < hseq A B k) :
    hseq A B (ℓ + 1) < hseq A B ℓ := by
  let T := nint A - threshold A B
  let b := threshold A B
  by_cases hkLower : k < T
  · have hs := hseq_strict_lower_of_lt_threshold h.hAB hk0 hkLower
    omega
  by_cases hkCentral : k < b
  · have hkT : T ≤ k := by omega
    have hs := hseq_central_step_eq_drop_of_distinct h hkT hkCentral
    have hD := D_nonneg r (cap A B) k
    omega
  · exact strict_tail_of_upper h.hAB (by omega) hkℓ hℓE hstep

#print axioms KiwiLean.R229.hseq_central_step_eq_drop_of_distinct
#print axioms KiwiLean.R229.hseq_strict_central_of_distinct
#print axioms KiwiLean.R229.hseq_flat_central_of_distinct
#print axioms KiwiLean.R229.hseq_strict_upper_of_distinct_flat

end KiwiLean.R229
