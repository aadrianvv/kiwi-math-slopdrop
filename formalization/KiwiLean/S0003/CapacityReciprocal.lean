import Mathlib.Tactic

/-! Uniform reciprocal stability for the Green-energy infimum.
The cross-block perturbation is measured after multiplication by the
sum of the individual capacities. -/
namespace KiwiLean.S0003
noncomputable section

theorem capacity_reciprocal_bounds (S I ε δ : ℝ)
    (hS : 0 < S) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsmall : ε+S*δ ≤ 1/2)
    (hl : (1-ε)/S-δ ≤ I) (hu : I ≤ (1+ε)/S+δ) :
    0 < I ∧ |1/I/S-1| ≤ 2*(ε+S*δ) := by
  let e := ε+S*δ
  have he : 0 ≤ e := add_nonneg hε (mul_nonneg hS.le hδ)
  have hehalf : e ≤ 1/2 := hsmall
  have hls : 1-e ≤ S*I := by
    have hh := mul_le_mul_of_nonneg_left hl hS.le
    have hrew : S*((1-ε)/S-δ)=1-e := by
      dsimp [e]
      field_simp
      ring
    rwa [hrew] at hh
  have hus : S*I ≤ 1+e := by
    have hh := mul_le_mul_of_nonneg_left hu hS.le
    have hrew : S*((1+ε)/S+δ)=1+e := by
      dsimp [e]
      field_simp
      ring
    rwa [hrew] at hh
  have hsI : 0 < S*I := by linarith
  have hI : 0 < I := pos_of_mul_pos_right hsI hS.le
  refine ⟨hI,?_⟩
  have hdiff : |1-S*I| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh : 1/I/S-1 = (1-S*I)/(S*I) := by
    field_simp
  rw [hh,abs_div,abs_of_pos hsI]
  apply (div_le_iff₀ hsI).mpr
  change |1-S*I| ≤ (2*e)*(S*I)
  apply hdiff.trans
  have hp := mul_le_mul_of_nonneg_left (show 1/2 ≤ S*I by linarith) he
  nlinarith only [hp]

#print axioms capacity_reciprocal_bounds
end
end KiwiLean.S0003
