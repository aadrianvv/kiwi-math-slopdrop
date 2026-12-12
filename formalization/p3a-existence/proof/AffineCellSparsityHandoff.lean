import AffineCellRays

namespace KiwiLean.P3a
open scoped BigOperators

theorem affine_cell_nonzero_support_periodic_rays {σ τ : Type*} [Fintype σ] [Fintype τ]
    (A : τ→σ→ℤ) (b : τ→ℤ) (P : MvPolynomial σ ℝ)
    (e : (σ→ℕ)→ℤ) (M : ℝ) (hM : ∀ x, |(e x:ℝ)|≤M)
    (he : ∀ x : σ→ℕ, (∀ i,b i≤latticeForm (A i) x) → (e x:ℝ)=MvPolynomial.eval (fun j => (x j:ℝ)) P)
    (hs : ∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (σ→ℕ),
      (∀ v∈F, (∑ p,v p)≤T ∧ e v≠0) → (F.card:ℝ)≤ε*((T:ℝ)+1)^2) :
    ∃ (B : Finset (σ→ℕ)) (v : σ→ℕ),
      ∀ x : σ→ℕ, ((∀ i,b i≤latticeForm (A i) x) ∧ e x≠0) ↔
        ∃ w∈B,∃ k : ℕ,x=w+k • v := by
  classical
  obtain ⟨B,hB,hCov⟩ := affine_cell_nonzero_support_finite_translates A b P e M hM he
  by_cases hn : B.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have H (u : Fin 2 → σ→ℕ) (hu : ∀ j i,0≤latticeForm (A i) (u j)) :
        ¬LinearIndependent ℚ (fun j i => (u j i:ℚ)) := by
      intro hi
      have hG (n : Fin 2→ℕ) : e (natValuationGrid w u n)≠0 := by
        apply ((hCov _).mpr ?_).2
        let d := ∑ j,n j • u j
        have hxd : natValuationGrid w u n = w+d := by
          funext i
          simp [natValuationGrid,d,Pi.add_apply,nsmul_eq_mul]
        refine ⟨w,hw,d,hxd,?_⟩
        intro i
        have hsum (S : Finset (Fin 2)) : 0≤latticeForm (A i) (∑ j∈S,n j • u j) := by
          induction S using Finset.induction_on with
          | empty => simp [latticeForm]
          | insert j S hj ih =>
            rw [Finset.sum_insert hj,latticeForm_add,latticeForm_nsmul]
            exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (hu j i)) ih
        exact hsum Finset.univ
      have hh := subquadratic_support_excludes_rank_two_grid w u hi e hG hs
      norm_num at hh
    obtain ⟨v,hv⟩ := homogeneous_cell_single_ray_of_no_grid A H
    refine ⟨B,v,?_⟩
    intro x
    rw [hCov]
    constructor
    · rintro ⟨w,hw,d,hd,hd'⟩
      obtain ⟨k,rfl⟩ := (hv d).mp hd'
      exact ⟨w,hw,k,hd⟩
    · rintro ⟨w,hw,k,hk⟩
      exact ⟨w,hw,k • v,hk,(hv _).mpr ⟨k,rfl⟩⟩
  · refine ⟨B,0,fun x => ?_⟩
    rw [hCov]
    constructor
    · rintro ⟨w,hw,_⟩
      exact (hn ⟨w,hw⟩).elim
    · rintro ⟨w,hw,_⟩
      exact (hn ⟨w,hw⟩).elim

#print axioms affine_cell_nonzero_support_periodic_rays
end KiwiLean.P3a
