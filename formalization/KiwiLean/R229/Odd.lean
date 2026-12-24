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

#print axioms KiwiLean.R229.odd_central_data
#print axioms KiwiLean.R229.hseq_strict_central_odd
#print axioms KiwiLean.R229.hseq_flat_central_odd
#print axioms KiwiLean.R229.hseq_strict_after_flat_central_odd

end KiwiLean.R229
