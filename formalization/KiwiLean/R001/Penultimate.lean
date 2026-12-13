import KiwiLean.Wave3_7Cut

/-! The permitted facet sawteeth are realized by actual strict corner cuts. -/

namespace KiwiLean.R001
open KiwiLean.Wave3_7
open Polynomial

/-- Fractional part of `rk/m` at integer arguments, in rational form. -/
def facetFraction (m r k : ℕ) : ℚ := ((r*k)%m : ℕ) / (m : ℚ)

private theorem cutResidue_compl (m r k : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    cutResidue (((((m-r)*k)%m : ℕ) : ℚ) / m) = facetFraction m r k := by
  let x := ((m-r)*k)%m
  let y := (r*k)%m
  have hx : x < m := Nat.mod_lt _ hm
  have hy : y < m := Nat.mod_lt _ hm
  have hxy : x+y = if x+y < m then 0 else m := by
    have h := @Nat.mod_add_mod_eq ((m-r)*k) (r*k) m
    rw [← Nat.add_mul, Nat.sub_add_cancel hr, Nat.mul_mod_right, zero_add] at h
    exact h
  have hm' : (m : ℚ) ≠ 0 := by positivity
  change cutResidue ((x : ℚ)/m) = (y : ℚ)/m
  by_cases hz : x = 0
  · have hy' : y = 0 := by simpa [hz,hy] using hxy
    simp [cutResidue,hz,hy']
  · have hnot : ¬ x+y < m := fun h ↦ hz (by simp only [ite_eq_left h] at hxy; omega)
    rw [ite_eq_right hnot] at hxy
    have hq : (x : ℚ)+(y : ℚ)=m := by exact_mod_cast hxy
    rw [cutResidue, ite_eq_right (div_ne_zero (Nat.cast_ne_zero.mpr hz) hm')]
    field_simp
    linarith

/-- Residue polynomial of the removed open corner at depth `(m-r)/m`,
with the sign of a removal. The ambient dimension is `d+1`. -/
noncomputable def signedCutPolynomial (d m r k : ℕ) : ℚ[X] :=
  -((cutPolynomial d m (((((m-r)*k)%m : ℕ) : ℚ) / m)).comp (C ((m-r : ℕ) : ℚ)*X))

/-- The cut scale in the highest fluctuating degree is positive. -/
def cutAmplitude (d m r : ℕ) : ℚ :=
  (((m-r : ℕ) : ℚ) / m)^d / (d.factorial : ℚ)

theorem cutAmplitude_pos (d m r : ℕ) (hm : 0 < m) (hr : r < m) :
    0 < cutAmplitude d m r := by
  have hd : 0 < m-r := Nat.sub_pos_of_lt hr
  unfold cutAmplitude
  positivity

theorem signedCut_eval (d m r k : ℕ) (hm : 0 < m) :
    (signedCutPolynomial d m r k).eval (k : ℚ) =
      -(Nat.card (StrictCut (d+1) m ((m-r)*k)) : ℚ) := by
  simp only [signedCutPolynomial, eval_neg, eval_comp, eval_mul, eval_C, eval_X]
  rw [← Nat.cast_mul, strict_cut_eval d m _ hm]

theorem signedCut_periodic (d m r : ℕ) :
    Function.Periodic (signedCutPolynomial d m r) m := by
  intro k
  simp only [signedCutPolynomial,Nat.mul_add]
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

theorem signedCut_above (d m r k j : ℕ) (hj : d < j) :
    (signedCutPolynomial d m r k).coeff j = (signedCutPolynomial d m r 0).coeff j := by
  simp only [signedCutPolynomial, coeff_neg, comp_C_mul_X_coeff, Nat.mul_zero,
    Nat.zero_mod, Nat.cast_zero, zero_div]
  rw [cut_above_penultimate d m j hj]

/-- At the penultimate degree a real corner deletion contributes precisely
a negative sawtooth times a positive amplitude. -/
theorem signedCut_top (d m r k : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    (signedCutPolynomial d m r k).coeff d - (signedCutPolynomial d m r 0).coeff d =
      -cutAmplitude d m r * facetFraction m r k := by
  simp only [signedCutPolynomial, coeff_neg, comp_C_mul_X_coeff, cut_penultimate,
    Nat.mul_zero, Nat.zero_mod, Nat.cast_zero, zero_div, cutResidue_compl m r k hm hr]
  have h0 : cutResidue 0 = 0 := by simp [cutResidue]
  rw [h0]
  simp only [cutAmplitude, div_eq_mul_inv, inv_pow]
  ring

/-- There is no cancellation between the nonzero facet sawteeth: a time
shift is a period exactly when it is a period of every positively weighted
summand. Thus the active denominators, rather than a linear-independence
assumption, determine the least period. -/
theorem facetSum_period_iff (m t : ℕ) (hm : 0 < m) (c : ℕ → ℚ)
    (hc : ∀ r ∈ Finset.Ico 1 m, 0 ≤ c r) :
    Function.Periodic (fun k : ℕ ↦ -∑ r ∈ Finset.Ico 1 m, c r * facetFraction m r k) t ↔
      ∀ r ∈ Finset.Ico 1 m, 0 < c r → m ∣ r*t := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · intro h r hr hr0
    have hz : (∑ j ∈ Finset.Ico 1 m, c j * facetFraction m j t) = 0 := by
      have hh := h 0
      simpa [facetFraction] using hh
    have hn (j : ℕ) (hj : j ∈ Finset.Ico 1 m) : 0 ≤ c j * facetFraction m j t :=
      mul_nonneg (hc j hj) (div_nonneg (by positivity) hm'.le)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz r hr
    have hfrac : facetFraction m r t = 0 := (mul_eq_zero.mp hterm).resolve_left hr0.ne'
    have hnum : (((r*t)%m : ℕ) : ℚ) = 0 :=
      (div_eq_zero_iff.mp hfrac).resolve_right hm'.ne'
    exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast hnum)
  · intro h k
    change -(∑ r ∈ Finset.Ico 1 m, c r * facetFraction m r (k+t)) = _
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hz : c r = 0
    · simp [hz]
    · have hrt := Nat.mod_eq_zero_of_dvd (h r hr (lt_of_le_of_ne (hc r hr) (Ne.symm hz)))
      simp only [facetFraction, Nat.mul_add]
      rw [Nat.add_mod, hrt, Nat.add_zero, Nat.mod_mod]

#print axioms facetSum_period_iff
#print axioms signedCut_top
#print axioms signedCut_eval
end KiwiLean.R001
