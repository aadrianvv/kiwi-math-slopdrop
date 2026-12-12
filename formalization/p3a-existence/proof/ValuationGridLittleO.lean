import ValuationGridRankBound

namespace KiwiLean.P3a
open scoped BigOperators

theorem subquadratic_support_excludes_rank_two_grid {ι σ : Type*} [Fintype ι] [Fintype σ]
    (a : σ→ℕ) (u : ι→σ→ℕ) (hu : LinearIndependent ℚ (fun j i => (u j i:ℚ)))
    (e : (σ→ℕ)→ℤ) (he : ∀ n : ι→ℕ,e (natValuationGrid a u n)≠0)
    (hB : ∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (σ→ℕ),
      (∀ v∈F, (∑ p,v p)≤T ∧ e v≠0) → (F.card:ℝ)≤ε*((T:ℝ)+1)^2) :
    Fintype.card ι≤1 := by
  by_contra! h
  let A := ∑ i,a i
  let D := ∑ i,∑ j,u j i
  let C : ℝ := (A:ℝ)+D+2
  have hc : 0<C := by dsimp [C]; positivity
  let ε : ℝ := (1/2)/C^2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεC : ε*C^2=1/2 := div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')
  obtain ⟨T,hT⟩ := hB ε hε
  let U := A+T*(D+1)
  have hUT : T≤U := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
  obtain ⟨F,hF,hprop⟩ := nonzero_support_grid_lower a u hu e he T
  have HD : A+T*D≤U := Nat.add_le_add_left (Nat.mul_le_mul_left T (by omega)) A
  have H := hT U hUT F (fun v hv => ⟨(hprop v hv).1.trans HD,(hprop v hv).2⟩)
  have HL : ((T:ℝ)+1)^2 ≤ (F.card:ℝ) := by
    exact_mod_cast (show (T+1)^2≤F.card by rw [hF]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have HU : (U:ℝ)+1≤C*((T:ℝ)+1) := by
    dsimp [U,C]
    push_cast
    have H₁ : 0≤(A:ℝ)*T := by positivity
    have H₂ : 0≤(D:ℝ) := by positivity
    have H₃ : 0≤(T:ℝ) := by positivity
    nlinarith only [H₁,H₂,H₃]
  have HS : ((U:ℝ)+1)^2 ≤ (C*((T:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) HU _
  have HE := HL.trans (H.trans (mul_le_mul_of_nonneg_left HS hε.le))
  rw [mul_pow,←mul_assoc,hεC] at HE
  have HP : 0<((T:ℝ)+1)^2 := by positivity
  linarith only [HE,HP]

#print axioms subquadratic_support_excludes_rank_two_grid
end KiwiLean.P3a
