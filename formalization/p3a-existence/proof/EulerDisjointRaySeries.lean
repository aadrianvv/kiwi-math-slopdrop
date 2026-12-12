import EulerDisjointRaySupport

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def weightedEulerRay {σ : Type*} (w v : σ→₀ℕ) (c : ℤ) :
    MvPowerSeries σ ℤ :=
  if v=0 then monomial w c else monomial w c*eulerRay v

theorem weightedEulerRay_coeff {σ : Type*} [Fintype σ]
    (w v a : σ→₀ℕ) (c : ℤ) :
    coeff a (weightedEulerRay w v c) =
      if onLatticeRay (⇑w) (⇑v) (⇑a) then c else 0 := by
  classical
  by_cases hv : v=0
  · subst v
    rw [weightedEulerRay,ite_eq_left rfl,coeff_monomial]
    have H : onLatticeRay (⇑w) (⇑(0:σ→₀ℕ)) (⇑a) ↔ w=a := by
      constructor
      · rintro ⟨k,hk⟩
        apply Finsupp.ext
        intro i
        have h := congrFun hk i
        simpa [Finsupp.coe_zero] using h.symm
      · rintro rfl
        exact ⟨0,by simp⟩
    simp only [H]
    by_cases h : w=a <;> simp [h,eq_comm]
  · rw [weightedEulerRay,ite_eq_right hv,coeff_monomial_mul,eulerRay_coeff]
    have H : onLatticeRay (⇑w) (⇑v) (⇑a) ↔ w≤a ∧ ∃ k : ℕ,k • v=a-w := by
      constructor
      · rintro ⟨k,hk⟩
        have H' : a=w+k • v := by
          ext i
          exact congrFun hk i
        refine ⟨?_,k,?_⟩
        · rw [H']
          exact le_add_right le_rfl
        · rw [H',add_tsub_cancel_left]
      · rintro ⟨hwa,k,hk⟩
        refine ⟨k,?_⟩
        have H' : a=w+k • v := by rw [hk,add_tsub_cancel_of_le hwa]
        exact congrArg (fun z : σ→₀ℕ => (⇑z)) H'
    by_cases h : w≤a
    · simp [H,h,mul_ite]
    · simp [H,h]

theorem Euler_eq_disjointRaySeries {σ : Type*} [Fintype σ]
    (E : MvPowerSeries σ ℤ) (e : (σ→ℕ)→ℤ)
    (he : ∀ x,e x=coeff (Finsupp.equivFunOnFinite.symm x) E)
    (R : Finset ((σ→ℕ) × (σ→ℕ)))
    (hs : ∀ x,e x≠0 ↔ ∃ ray∈R,onLatticeRay ray.1 ray.2 x)
    (hval : ∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1)
    (hdisj : ∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) :
    E=∑ ray∈R,weightedEulerRay (Finsupp.equivFunOnFinite.symm ray.1)
      (Finsupp.equivFunOnFinite.symm ray.2) (e ray.1) := by
  classical
  ext a
  have H := he (⇑a)
  have hA : Finsupp.equivFunOnFinite.symm (⇑a)=a :=
    Finsupp.equivFunOnFinite.symm_apply_apply a
  rw [hA] at H
  rw [←H,map_sum]
  simp only [weightedEulerRay_coeff]
  by_cases ha : e (⇑a)=0
  · rw [ha]
    symm
    apply Finset.sum_eq_zero
    intro ray hr
    exact ite_eq_right (fun h => ((hs _).mpr ⟨ray,hr,h⟩) ha)
  · obtain ⟨ray,hr,k,hk⟩ := (hs _).mp ha
    rw [Finset.sum_eq_single_of_mem ray hr]
    · rw [ite_eq_left ⟨k,hk⟩,hk,hval ray hr]
    · intro p hp hnr
      exact ite_eq_right (fun h => hnr (hdisj p hp ray hr _ h ⟨k,hk⟩))

#print axioms Euler_eq_disjointRaySeries
end KiwiLean.P3a
