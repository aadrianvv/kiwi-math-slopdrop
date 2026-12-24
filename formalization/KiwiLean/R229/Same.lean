import KiwiLean.R229.Central
import Mathlib.Tactic

namespace KiwiLean.R229

variable {r : ℕ}

theorem cap_cons (a b : ℕ) (R S : Fin r → ℕ) :
    cap (Fin.cons a R) (Fin.cons b S) = Fin.cons (min a b) (cap R S) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem supportStart_cons_of_unique {a : ℕ} {R : Fin r → ℕ}
    (htail : ∀ j, R j < a) (ha : halfCeil (nint (Fin.cons a R)) ≤ (a : ℤ)) :
    supportStart (Fin.cons a R) = (a : ℤ) := by
  have ha0 : 0 ≤ (a : ℤ) := le_trans (halfCeil_nonneg (nint_nonneg _)) ha
  have hR : maxCoord R ≤ (a : ℤ) := by
    apply (maxCoord_le_iff R (a : ℤ) ha0).mpr
    intro j
    exact_mod_cast (htail j).le
  have hmax : maxCoord (Fin.cons a R) = (a : ℤ) := by
    apply le_antisymm
    · rw [maxCoord]
      exact max_le (le_refl _) hR
    · simpa using coord_le_maxCoord (Fin.cons a R) 0
  rw [supportStart, hmax, max_eq_right ha]

theorem threshold_eq_min_heads {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ)) :
    threshold (Fin.cons a R) (Fin.cons b S) = min (a : ℤ) (b : ℤ) := by
  have hhA : halfCeil (nint (Fin.cons a R)) ≤ (a : ℤ) :=
    le_trans (halfCeil_le_threshold _ _ hAB) hbA
  have hhB : halfCeil (nint (Fin.cons b S)) ≤ (b : ℤ) := by
    rw [← hAB]
    exact le_trans (halfCeil_le_threshold _ _ hAB) hbB
  have hSA := supportStart_cons_of_unique htailA hhA
  have hSB := supportStart_cons_of_unique htailB hhB
  rw [threshold, hSA, hSB]

theorem supportStart_cap_eq_threshold {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S)) :
    supportStart (cap (Fin.cons a R) (Fin.cons b S)) =
      threshold (Fin.cons a R) (Fin.cons b S) := by
  let A : Fin (r + 1) → ℕ := Fin.cons a R
  let B : Fin (r + 1) → ℕ := Fin.cons b S
  let T := threshold A B
  have hth : T = min (a : ℤ) (b : ℤ) := threshold_eq_min_heads hAB htailA htailB hbA hbB
  have hT0 : 0 ≤ T := by
    dsimp [T, threshold]
    exact le_min (supportStart_nonneg A) (supportStart_nonneg B)
  have htailC : ∀ j, cap R S j < T := by
    intro j
    rcases le_total a b with hab | hab
    · have hTa : T = (a : ℤ) := by rw [hth, min_eq_left (by exact_mod_cast hab)]
      rw [hTa]
      change ((min (R j) (S j) : ℕ) : ℤ) < (a : ℤ)
      have hle : ((min (R j) (S j) : ℕ) : ℤ) ≤ (R j : ℤ) := by
        exact_mod_cast (min_le_left (R j) (S j))
      have hlt : (R j : ℤ) < (a : ℤ) := by exact_mod_cast htailA j
      exact lt_of_le_of_lt hle hlt
    · have hTb : T = (b : ℤ) := by rw [hth, min_eq_right (by exact_mod_cast hab)]
      rw [hTb]
      change ((min (R j) (S j) : ℕ) : ℤ) < (b : ℤ)
      have hle : ((min (R j) (S j) : ℕ) : ℤ) ≤ (S j : ℤ) := by
        exact_mod_cast (min_le_right (R j) (S j))
      have hlt : (S j : ℤ) < (b : ℤ) := by exact_mod_cast htailB j
      exact lt_of_le_of_lt hle hlt
  have hcap : cap A B = Fin.cons (min a b) (cap R S) := cap_cons a b R S
  have hmax : maxCoord (cap A B) = T := by
    apply le_antisymm
    · rw [hcap, maxCoord]
      apply max_le
      · simp only [Fin.cons_zero, Nat.cast_min]
        rw [← hth]
      · apply (maxCoord_le_iff _ _ hT0).mpr
        intro j
        exact_mod_cast (htailC j).le
    · have hc := coord_le_maxCoord (cap A B) 0
      rw [hth]
      rw [hcap] at hc ⊢
      simpa only [Fin.cons_zero, Nat.cast_min] using hc
  have hc2 : nint (cap A B) ≤ 2 * T := by
    have hgap' : nint A - T < T := hgap
    have hc := nint_cap_le_left A B
    dsimp [T] at hgap' ⊢
    omega
  have hh : halfCeil (nint (cap A B)) ≤ T :=
    (halfCeil_le_iff (nint_nonneg _) _).mpr hc2
  rw [supportStart, hmax, max_eq_right hh]

theorem hseq_flat_of_shared_head {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    {k : ℤ} (hkT : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) ≤ k)
    (hk : k < threshold (Fin.cons a R) (Fin.cons b S)) :
    hseq (Fin.cons a R) (Fin.cons b S) k = hseq (Fin.cons a R) (Fin.cons b S) (k + 1) := by
  let A : Fin (r + 1) → ℕ := Fin.cons a R
  let B : Fin (r + 1) → ℕ := Fin.cons b S
  have hs := supportStart_cap_eq_threshold hAB htailA htailB hbA hbB hgap
  have hS : Sseq A B k = Sseq A B (k + 1) := Sseq_flat_of_middle hAB hkT hk
  have hCt : nint (cap A B) - supportStart (cap A B) ≤ k := by
    rw [hs]
    change nint (cap A B) - threshold A B ≤ k
    have hkT' : nint A - threshold A B ≤ k := hkT
    have hc := nint_cap_le_left A B
    omega
  have hck : k < supportStart (cap A B) := by rwa [hs]
  have hC := p_step_eq_of_middle hCt hck
  simp only [Sseq] at hS
  simp only [hseq]
  linarith

theorem upperResidual_nonneg_at_shared_head {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    (ha : (a : ℤ) = threshold (Fin.cons a R) (Fin.cons b S)) :
    0 ≤ upperResidual (Fin.cons a R) (Fin.cons b S) (a : ℤ) := by
  let A : Fin (r + 1) → ℕ := Fin.cons a R
  let B : Fin (r + 1) → ℕ := Fin.cons b S
  let R0 : Fin r → ℕ := cap R S
  have hth := threshold_eq_min_heads hAB htailA htailB hbA hbB
  have hmin : min a b = a := by
    have hth' := hth
    rw [← ha] at hth'
    omega
  have hcap : cap A B = Fin.cons a R0 := by
    change cap (Fin.cons a R) (Fin.cons b S) = Fin.cons a (cap R S)
    rw [cap_cons, hmin]
  have hh := halfCeil_le_threshold A B hAB
  have hupperA : 2 * (a : ℤ) ≥ nint A := by
    apply upper_of_halfCeil_le (nint_nonneg A)
    rw [ha]
    exact hh
  have hupperC : 2 * (a : ℤ) ≥ nint (cap A B) := by
    have hc := nint_cap_le_left A B
    omega
  have hDA := D_cons_high (a := a) (R := R) (k := (a : ℤ)) hupperA
  have hDC := D_cons_high (a := a) (R := R0) (k := (a : ℤ)) (by rw [← hcap]; exact hupperC)
  have hgap' : nint A - (a : ℤ) < (a : ℤ) := by
    have hg := hgap
    rw [← ha] at hg
    exact hg
  have hR : nint R < (a : ℤ) + 1 := by
    rw [show nint A = nint R + (a : ℤ) from nint_cons a R] at hgap'
    omega
  have hR0 : nint R0 < (a : ℤ) + 1 := by
    have hm : nint R0 ≤ nint R := by
      dsimp [R0]
      exact nint_mono (cap_le_left R S)
    omega
  have hzA : p R ((a : ℤ) + 1) = 0 := p_zero_of_deg_lt (by omega)
  have hzC : p R0 ((a : ℤ) + 1) = 0 := p_zero_of_deg_lt (by omega)
  have hcompare : D (cap A B) (a : ℤ) ≤ D A (a : ℤ) := by
    rw [hcap, hDA, hDC]
    rw [show (a : ℤ) - (a : ℤ) = 0 by ring, hzA, hzC]
    simp only [sub_zero]
    exact p_mono (cap_le_left R S) 0
  rw [upperResidual, dropSum]
  have hB := D_nonneg (r + 1) B (a : ℤ)
  linarith

theorem upperResidual_nonneg_of_shared_head {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    (ha : (a : ℤ) = threshold (Fin.cons a R) (Fin.cons b S))
    {k : ℤ} (hk : threshold (Fin.cons a R) (Fin.cons b S) ≤ k)
    (_hkE : k ≤ nint (Fin.cons a R)) :
    0 ≤ upperResidual (Fin.cons a R) (Fin.cons b S) k := by
  let A : Fin (r + 1) → ℕ := Fin.cons a R
  let B : Fin (r + 1) → ℕ := Fin.cons b S
  have hbase := upperResidual_nonneg_at_shared_head hAB htailA htailB hbA hbB hgap ha
  have hak : (a : ℤ) ≤ k := by rwa [ha]
  have haE : (a : ℤ) ≤ nint A := by
    rw [show nint A = nint R + (a : ℤ) from nint_cons a R]
    have hn := nint_nonneg R
    omega
  have hSk : 0 < dropSum A B (a : ℤ) := by
    apply (dropSum_pos_iff hAB _).mpr
    exact ⟨by rw [ha], haE⟩
  exact upperResidual_nonneg_of_nonneg hak hSk hbase

theorem nonincreasing_tail_of_shared_head {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    (ha : (a : ℤ) = threshold (Fin.cons a R) (Fin.cons b S)) {k ℓ : ℤ}
    (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ) (hℓE : ℓ ≤ nint (Fin.cons a R))
    (hstep : hseq (Fin.cons a R) (Fin.cons b S) (k + 1) ≤
      hseq (Fin.cons a R) (Fin.cons b S) k) :
    hseq (Fin.cons a R) (Fin.cons b S) (ℓ + 1) ≤
      hseq (Fin.cons a R) (Fin.cons b S) ℓ := by
  by_cases hkLower : k < nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S)
  · have ht := hseq_strict_lower_of_lt_threshold hAB hk0 hkLower
    omega
  · by_cases hkCentral : k < threshold (Fin.cons a R) (Fin.cons b S)
    · by_cases hℓCentral : ℓ < threshold (Fin.cons a R) (Fin.cons b S)
      · have hℓT : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) ≤ ℓ := by omega
        have hf := hseq_flat_of_shared_head hAB htailA htailB hbA hbB hgap hℓT hℓCentral
        omega
      · have hℓB : threshold (Fin.cons a R) (Fin.cons b S) ≤ ℓ := by omega
        have hres := upperResidual_nonneg_of_shared_head hAB htailA htailB hbA hbB hgap ha hℓB hℓE
        have hh := halfCeil_le_threshold _ _ hAB
        have huℓ : 2 * ℓ ≥ nint (Fin.cons a R) :=
          upper_of_halfCeil_le (nint_nonneg _) (le_trans hh hℓB)
        exact hseq_upper_nonpos_of_residual_nonneg hAB huℓ hres
    · exact nonincreasing_tail_of_upper hAB (le_of_not_gt hkCentral) hkℓ hℓE hstep

theorem strict_tail_of_shared_head {a b : ℕ} {R S : Fin r → ℕ}
    (hAB : nint (Fin.cons a R) = nint (Fin.cons b S))
    (htailA : ∀ j, R j < a) (htailB : ∀ j, S j < b)
    (hbA : threshold (Fin.cons a R) (Fin.cons b S) ≤ (a : ℤ))
    (hbB : threshold (Fin.cons a R) (Fin.cons b S) ≤ (b : ℤ))
    (hgap : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) <
      threshold (Fin.cons a R) (Fin.cons b S))
    {k ℓ : ℤ} (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ)
    (hℓE : ℓ ≤ nint (Fin.cons a R))
    (hstep : hseq (Fin.cons a R) (Fin.cons b S) (k + 1) <
      hseq (Fin.cons a R) (Fin.cons b S) k) :
    hseq (Fin.cons a R) (Fin.cons b S) (ℓ + 1) <
      hseq (Fin.cons a R) (Fin.cons b S) ℓ := by
  by_cases hkLower : k < nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S)
  · have hs := hseq_strict_lower_of_lt_threshold hAB hk0 hkLower
    omega
  by_cases hkCentral : k < threshold (Fin.cons a R) (Fin.cons b S)
  · have hkT : nint (Fin.cons a R) - threshold (Fin.cons a R) (Fin.cons b S) ≤ k := by omega
    have hs := hseq_flat_of_shared_head hAB htailA htailB hbA hbB hgap hkT hkCentral
    omega
  · exact strict_tail_of_upper hAB (le_of_not_gt hkCentral) hkℓ hℓE hstep

#print axioms KiwiLean.R229.supportStart_cap_eq_threshold
#print axioms KiwiLean.R229.hseq_flat_of_shared_head
#print axioms KiwiLean.R229.upperResidual_nonneg_at_shared_head
#print axioms KiwiLean.R229.upperResidual_nonneg_of_shared_head

end KiwiLean.R229
