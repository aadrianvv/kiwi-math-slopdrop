import KiwiLean.R229.Central
import Mathlib.Tactic

namespace KiwiLean.R229

variable {r : ℕ}

theorem maxCoord_mono {V W : Fin r → ℕ} (h : ∀ i, V i ≤ W i) :
    maxCoord V ≤ maxCoord W := by
  apply (maxCoord_le_iff V (maxCoord W) (maxCoord_nonneg W)).mpr
  intro i
  exact le_trans (by exact_mod_cast h i) (coord_le_maxCoord W i)

theorem threshold_eq_halfCeil_of_maxCoord_lt {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hmax : maxCoord A < threshold A B) :
    threshold A B = halfCeil (nint A) := by
  have hh := halfCeil_le_threshold A B hAB
  have hs : threshold A B ≤ supportStart A := min_le_left _ _
  rw [supportStart] at hs
  rcases le_total (halfCeil (nint A)) (maxCoord A) with h | h
  · rw [max_eq_right h] at hs
    omega
  · rw [max_eq_left h] at hs
    omega

theorem odd_central_data {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B) :
    nint A = 2 * (nint A - threshold A B) + 1 ∧
      threshold A B = (nint A - threshold A B) + 1 ∧
      supportStart (cap A B) ≤ nint A - threshold A B := by
  have hEq := threshold_eq_halfCeil_of_maxCoord_lt hAB hmax
  have heOdd : nint A = 2 * (nint A - threshold A B) + 1 := by
    rw [hEq] at hgap ⊢
    unfold halfCeil at hgap ⊢
    have hn := nint_nonneg A
    omega
  have hT : threshold A B = (nint A - threshold A B) + 1 := by omega
  have hcap : maxCoord (cap A B) ≤ nint A - threshold A B := by
    have hm := maxCoord_mono (cap_le_left A B)
    omega
  have hc : nint (cap A B) ≤ 2 * (nint A - threshold A B) := by omega
  have hs : supportStart (cap A B) ≤ nint A - threshold A B := by
    apply max_le
    · exact (halfCeil_le_iff (nint_nonneg (cap A B)) _).mpr hc
    · exact hcap
  exact ⟨heOdd, hT, hs⟩

theorem hseq_strict_central_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    (hc : nint A - threshold A B ≤ nint (cap A B)) :
    hseq A B (nint A - threshold A B) < hseq A B (nint A - threshold A B + 1) := by
  let T := nint A - threshold A B
  let C := cap A B
  obtain ⟨heOdd, hT, hs⟩ := odd_central_data hAB hC hmax hgap
  have hS : Sseq A B T = Sseq A B (T + 1) :=
    Sseq_flat_of_middle hAB (k := T) (by dsimp [T]; omega) (by dsimp [T]; omega)
  have hD : 0 < D C T := by
    apply (D_pos_start C T).mpr
    exact ⟨hs, hc⟩
  have hc2 : nint C ≤ 2 * T := ((supportStart_le_iff C T).mp hs).1
  have hg := p_gain_upper (V := C) (k := T) (by omega)
  simp only [Sseq] at hS
  change p A T + p B T - p C T < p A (T + 1) + p B (T + 1) - p C (T + 1)
  linarith

theorem hseq_flat_central_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    (hc : nint (cap A B) < nint A - threshold A B) :
    hseq A B (nint A - threshold A B) = hseq A B (nint A - threshold A B + 1) := by
  let T := nint A - threshold A B
  let C := cap A B
  obtain ⟨heOdd, hT, hs⟩ := odd_central_data hAB hC hmax hgap
  have hS : Sseq A B T = Sseq A B (T + 1) :=
    Sseq_flat_of_middle hAB (k := T) (by dsimp [T]; omega) (by dsimp [T]; omega)
  have hzero : p C T = 0 := p_zero_of_deg_lt hc
  have hzero1 : p C (T + 1) = 0 := by
    apply p_zero_of_deg_lt
    change nint (cap A B) < nint A - threshold A B + 1
    omega
  simp only [Sseq] at hS
  change p A T + p B T - p C T = p A (T + 1) + p B (T + 1) - p C (T + 1)
  linarith

theorem hseq_strict_after_flat_central_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    (hc : nint (cap A B) < nint A - threshold A B) :
    hseq A B (nint A - threshold A B + 1 + 1) <
      hseq A B (nint A - threshold A B + 1) := by
  let T := nint A - threshold A B
  let C := cap A B
  obtain ⟨heOdd, hT, hs⟩ := odd_central_data hAB hC hmax hgap
  have hupper : 2 * (T + 1) ≥ nint A := by
    change 2 * (nint A - threshold A B + 1) ≥ nint A
    omega
  have hstep := hseq_upper_step hAB (k := T + 1) hupper
  have hDsum : 0 < dropSum A B (T + 1) := by
    apply (dropSum_pos_iff hAB _).mpr
    constructor
    · dsimp [T] at hT ⊢
      omega
    · have hTnonneg : 0 ≤ T := le_trans (supportStart_nonneg C) hs
      dsimp [T] at hTnonneg ⊢
      omega
  have hDzero : D C (T + 1) = 0 := by
    apply D_eq_zero_of_deg_lt
    change nint (cap A B) < nint A - threshold A B + 1
    omega
  have hres : 0 < upperResidual A B (T + 1) := by
    rw [upperResidual, hDzero]
    simpa using hDsum
  rw [← hstep] at hres
  change hseq A B (T + 1 + 1) < hseq A B (T + 1)
  linarith

theorem upperResidual_pos_of_flat_central_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    (hc : nint (cap A B) < nint A - threshold A B) :
    0 < upperResidual A B (nint A - threshold A B + 1) := by
  let T := nint A - threshold A B
  let C := cap A B
  obtain ⟨heOdd, hT, hs⟩ := odd_central_data hAB hC hmax hgap
  have hDsum : 0 < dropSum A B (T + 1) := by
    apply (dropSum_pos_iff hAB _).mpr
    constructor
    · dsimp [T] at hT ⊢
      omega
    · have hTnonneg : 0 ≤ T := le_trans (supportStart_nonneg C) hs
      dsimp [T] at hTnonneg ⊢
      omega
  have hDzero : D C (T + 1) = 0 := by
    apply D_eq_zero_of_deg_lt
    change nint (cap A B) < nint A - threshold A B + 1
    omega
  rw [upperResidual, hDzero]
  simpa using hDsum

theorem upperResidual_pos_of_flat_central_odd_later {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A)
    (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    (hc : nint (cap A B) < nint A - threshold A B) {ℓ : ℤ}
    (hℓB : threshold A B ≤ ℓ) (hℓE : ℓ ≤ nint A) : 0 < upperResidual A B ℓ := by
  have hbase := upperResidual_pos_of_flat_central_odd hAB hC hmax hgap hc
  have hEq := (odd_central_data hAB hC hmax hgap).2.1
  apply upperResidual_pos_of_pos_of_threshold
    (k := nint A - threshold A B + 1) hAB ?_ ?_ hℓE hbase
  · calc
      nint A - threshold A B + 1 = threshold A B := hEq.symm
      _ ≤ ℓ := hℓB
  · exact hEq.le

theorem nonincreasing_tail_of_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B) {k ℓ : ℤ}
    (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ) (hℓE : ℓ ≤ nint A)
    (hstep : hseq A B (k + 1) ≤ hseq A B k) : hseq A B (ℓ + 1) ≤ hseq A B ℓ := by
  obtain ⟨heOdd, hT, hs⟩ := odd_central_data hAB hC hmax hgap
  by_cases hkLower : k < nint A - threshold A B
  · have ht := hseq_strict_lower_of_lt_threshold hAB hk0 hkLower
    omega
  · by_cases hkCentral : k < threshold A B
    · have hkT : k = nint A - threshold A B := by omega
      subst k
      by_cases hc : nint A - threshold A B ≤ nint (cap A B)
      · have ht := hseq_strict_central_odd hAB hC hmax hgap hc
        omega
      · have hc' : nint (cap A B) < nint A - threshold A B := by omega
        by_cases hℓCentral : ℓ < threshold A B
        · have hℓT : ℓ = nint A - threshold A B := by omega
          subst ℓ
          have hf := hseq_flat_central_odd hAB hC hmax hgap hc'
          omega
        · have hℓB : threshold A B ≤ ℓ := by omega
          have hres := upperResidual_pos_of_flat_central_odd_later hAB hC hmax hgap hc' hℓB hℓE
          have hh := halfCeil_le_threshold A B hAB
          have huℓ : 2 * ℓ ≥ nint A :=
            upper_of_halfCeil_le (nint_nonneg A) (le_trans hh hℓB)
          have ht := hseq_strict_upper_of_residual_pos hAB huℓ hres
          omega
    · exact nonincreasing_tail_of_upper hAB (le_of_not_gt hkCentral) hkℓ hℓE hstep

#print axioms KiwiLean.R229.odd_central_data
theorem strict_tail_of_odd {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hC : nint (cap A B) < nint A) (hmax : maxCoord A < threshold A B)
    (hgap : nint A - threshold A B < threshold A B)
    {k ℓ : ℤ} (hk0 : 0 ≤ k) (hkℓ : k ≤ ℓ) (hℓE : ℓ ≤ nint A)
    (hstep : hseq A B (k + 1) < hseq A B k) : hseq A B (ℓ + 1) < hseq A B ℓ := by
  obtain ⟨-, hT, -⟩ := odd_central_data hAB hC hmax hgap
  let T := nint A - threshold A B
  let b := threshold A B
  by_cases hkLower : k < T
  · have hs := hseq_strict_lower_of_lt_threshold hAB hk0 hkLower
    omega
  by_cases hkCentral : k < b
  · have hkT : T ≤ k := by omega
    have hkEq : k = T := by
      dsimp [T, b]
      omega
    subst k
    by_cases hc : T ≤ nint (cap A B)
    · have hs := hseq_strict_central_odd hAB hC hmax hgap hc
      have hs' : hseq A B T < hseq A B (T + 1) := by simpa [T] using hs
      omega
    · have hc' : nint (cap A B) < T := by omega
      have hs := hseq_flat_central_odd hAB hC hmax hgap hc'
      have hs' : hseq A B T = hseq A B (T + 1) := by simpa [T] using hs
      omega
  · exact strict_tail_of_upper hAB (by omega) hkℓ hℓE hstep

#print axioms KiwiLean.R229.hseq_strict_central_odd
#print axioms KiwiLean.R229.hseq_flat_central_odd
#print axioms KiwiLean.R229.hseq_strict_after_flat_central_odd

end KiwiLean.R229
