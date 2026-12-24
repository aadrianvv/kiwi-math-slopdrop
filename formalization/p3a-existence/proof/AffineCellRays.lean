import AffineCellConstant
import ValuationGridLittleO
import PrimitiveForwardRay
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace KiwiLean.P3a
open scoped BigOperators

theorem homogeneous_cell_pair_collinear_of_no_grid {σ τ : Type*} [Fintype σ]
    (A : τ→σ→ℤ)
    (hRank : ∀ u : Fin 2→σ→ℕ, (∀ j i,0≤latticeForm (A i) (u j)) →
      ¬ LinearIndependent ℚ (fun j i => (u j i:ℚ)))
    (d x : σ→ℕ) (hd : d≠0)
    (hdc : ∀ i,0≤latticeForm (A i) d) (hxc : ∀ i,0≤latticeForm (A i) x) :
    ∀ i j,d i*x j=d j*x i := by
  let u : Fin 2→σ→ℕ := ![x,d]
  have hu (j : Fin 2) (i : τ) : 0≤latticeForm (A i) (u j) := by
    fin_cases j
    · exact hxc i
    · exact hdc i
  have H := hRank u hu
  rw [linearIndependent_fin2] at H
  have hn : (fun i : σ => (d i:ℚ)) ≠ 0 := by
    intro he
    apply hd
    funext j
    have H : (d j:ℚ)=0 := congrFun he j
    change d j=0
    exact_mod_cast H
  push Not at H
  obtain ⟨q,hq⟩ := H (by simpa [u] using hn)
  have he (i : σ) : q*(d i:ℚ)=(x i:ℚ) := congrFun hq i
  intro i j
  have h : (d i:ℚ)*x j=(d j:ℚ)*x i := by rw [←he i,←he j]; ring
  exact_mod_cast h

theorem homogeneous_cell_single_ray_of_no_grid {σ τ : Type*} [Fintype σ]
    (A : τ→σ→ℤ)
    (hRank : ∀ u : Fin 2→σ→ℕ, (∀ j i,0≤latticeForm (A i) (u j)) →
      ¬ LinearIndependent ℚ (fun j i => (u j i:ℚ))) :
    ∃ v : σ→ℕ,∀ x : σ→ℕ,(∀ i,0≤latticeForm (A i) x) ↔ ∃ k : ℕ,x=k • v := by
  classical
  by_cases H : ∃ d : σ→ℕ,d≠0 ∧ ∀ i,0≤latticeForm (A i) d
  · obtain ⟨d,hd,hda⟩ := H
    let D : σ→₀ℕ := Finsupp.equivFunOnFinite.symm d
    have hD (j : σ) : D j=d j := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply d) j
    obtain ⟨V,g,hg,hV,he,hpr⟩ := primitive_forward_ray D (by
      intro h; exact hd (funext fun j => by rw [←hD,h,Finsupp.zero_apply]; rfl))
    let v : σ→ℕ := V
    have hdv : d=g • v := by
      funext i
      rw [←hD,he]
      rfl
    have hva (i : τ) : 0≤latticeForm (A i) v := by
      have hh := hda i
      rw [hdv,latticeForm_nsmul] at hh
      exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hg : (0:ℤ)<g)
    refine ⟨v,fun x => ⟨?_,?_⟩⟩
    · intro hx
      let X : σ→₀ℕ := Finsupp.equivFunOnFinite.symm x
      have hX (j : σ) : X j=x j := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x) j
      obtain ⟨k,hk⟩ := ray_primitive_multiple V X hV hpr (fun i j => by
        have h := homogeneous_cell_pair_collinear_of_no_grid A hRank d x hd hda hx i j
        rw [hdv] at h
        simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id,mul_assoc] at h
        rw [hX,hX]
        exact Nat.eq_of_mul_eq_mul_left hg h)
      exact ⟨k,funext fun j => by rw [←hX,hk]; rfl⟩
    · rintro ⟨k,rfl⟩ i
      rw [latticeForm_nsmul]
      exact mul_nonneg (Int.natCast_nonneg _) (hva i)
  · have hzero (x : σ→ℕ) (hx : ∀ i,0≤latticeForm (A i) x) : x=0 := by
      by_contra hn
      exact H ⟨x,hn,hx⟩
    refine ⟨0,fun x => ⟨fun hx => ⟨0,by simpa using hzero x hx⟩,?_⟩⟩
    rintro ⟨k,rfl⟩ i
    simp [latticeForm]

#print axioms homogeneous_cell_single_ray_of_no_grid
end KiwiLean.P3a
