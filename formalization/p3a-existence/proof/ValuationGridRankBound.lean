import ValuationGridSupport

namespace KiwiLean.P3a
open scoped BigOperators

theorem coarse_quadratic_support_excludes_rank_three_grid {ι σ : Type*} [Fintype ι] [Fintype σ]
    (a : σ→ℕ) (u : ι→σ→ℕ) (hu : LinearIndependent ℚ (fun j i => (u j i:ℚ)))
    (e : (σ→ℕ)→ℤ) (he : ∀ n : ι→ℕ,e (natValuationGrid a u n)≠0)
    (B : ℝ)
    (hB : ∀ (T : ℕ) (F : Finset (σ→ℕ)),
      (∀ v∈F, (∑ p,v p)≤T ∧ e v≠0) → (F.card:ℝ)≤B^2*((T:ℝ)+1)^2) :
    Fintype.card ι≤2 := by
  by_contra! h
  let A := ∑ i,a i
  let D := ∑ i,∑ j,u j i
  obtain ⟨T,hT⟩ := exists_nat_gt (B^2*((A:ℝ)+D+1)^2)
  obtain ⟨F,hF,hprop⟩ := nonzero_support_grid_lower a u hu e he T
  have H := hB (A+T*D) F hprop
  have HL : ((T:ℝ)+1)^3 ≤ (F.card:ℝ) := by
    exact_mod_cast (show (T+1)^3≤F.card by rw [hF]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have HU : (((A+T*D : ℕ):ℝ)+1) ≤ ((A:ℝ)+D+1)*((T:ℝ)+1) := by
    push_cast
    have H₁ : 0≤(A:ℝ)*T := by positivity
    have H₂ : 0≤(D:ℝ) := by positivity
    have H₃ : 0≤(T:ℝ) := by positivity
    nlinarith only [H₁,H₂,H₃]
  have HS : ((((A+T*D : ℕ):ℝ)+1)^2) ≤ (((A:ℝ)+D+1)*((T:ℝ)+1))^2 :=
    pow_le_pow_left₀ (by positivity) HU _
  have HE := HL.trans (H.trans (mul_le_mul_of_nonneg_left HS (sq_nonneg B)))
  rw [mul_pow,←mul_assoc,pow_succ ((T:ℝ)+1) 2,mul_comm (((T:ℝ)+1)^2) _] at HE
  have Hfinal := le_of_mul_le_mul_right HE (by positivity)
  linarith only [Hfinal,hT]

#print axioms coarse_quadratic_support_excludes_rank_three_grid
end KiwiLean.P3a
