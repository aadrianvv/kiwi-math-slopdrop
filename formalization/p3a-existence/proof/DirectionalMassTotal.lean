import DirectionalAxisPeriod

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem polynomialOrthantTail_zero {σ : Type*} (P : MvPolynomial σ ℤ) :
    polynomialOrthantTail (0 : σ→ℕ) P = MvPolynomial.eval (fun _ => (1:ℤ)) P := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum,polynomial_eval_one_as_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [polynomialOrthantTail_monomial,ite_eq_left (show (0 : σ→ℕ) ≤ (⇑a) from fun _ => Nat.zero_le _)]

theorem polynomialOrthantTail_of_large_coordinate {σ : Type*}
    (P : MvPolynomial σ ℤ) (x : σ → ℕ) (r : σ)
    (h : ∀ a ∈ P.support, a r < x r) :
    polynomialOrthantTail x P = 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [polynomialOrthantTail_monomial,ite_eq_right]
  exact fun H => (not_le_of_gt (h a ha)) (H r)

theorem directional_axis_mass_diff_integer {σ : Type*} [Fintype σ]
    (m : ℕ) (hm : 0 < m) (u : σ →₀ ℕ) (P : MvPolynomial σ ℤ)
    (r : σ) (hr : 0<u r) (s : ℕ) :
    ∃ Z : ℤ, directionalOrthantTail m u P (orthantAxis r s) =
      directionalOrthantTail m u P 0 - (Z:ℚ) := by
  classical
  let v : σ→ℕ := ⇑(m • u)
  have hv : 0 < v r := Nat.mul_pos hm hr
  have hp : 0 < latticeGrade v := hv.trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ _))
  have hz : orthantZeroMask v (orthantAxis r s) = 0 := by
    funext j
    by_cases h : j=r
    · subst j
      simp [orthantZeroMask,hv.ne']
    · simp [orthantZeroMask,orthantAxis,h]
  obtain ⟨Z,hZ⟩ := directional_tail_integer_drop P.support
    (fun a : σ→₀ℕ => ⇑a) v (orthantAxis r s) P.coeff hp
  rw [hz] at hZ
  exact ⟨Z,hZ⟩

theorem grouped_orthant_mass_zero {ι : Type*} [Fintype ι]
    (hd : 0 < Fintype.card ι) (S : Finset ℕ) (w : ι → ℕ)
    (T : (S → ℕ) → ℚ) (Q : MvPolynomial S ℤ)
    (hQ : MvPolynomial.eval (fun _ => (1:ℤ)) Q = -1)
    (hT : ∀ x, (∑ i,T (x-valuationVector S (w i)))=(polynomialOrthantTail x Q:ℚ)) :
    T 0= -(1/(Fintype.card ι:ℚ)) := by
  have H := hT 0
  rw [polynomialOrthantTail_zero, hQ, Int.cast_neg,Int.cast_one] at H
  have hs (i : ι) : (0 : S→ℕ)-valuationVector S (w i) = 0 := by
    funext j
    exact Nat.zero_sub _
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [←neg_div]
  exact (eq_div_iff (by exact_mod_cast hd.ne' : (Fintype.card ι:ℚ)≠0)).mpr (by
    simpa only [mul_comm] using H)

#print axioms grouped_orthant_mass_zero
#print axioms directional_axis_mass_diff_integer
end KiwiLean.P3a
