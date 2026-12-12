import EulerRayInverse

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem nsmul_inj_of_positive_coordinate {σ : Type*} (u : σ→₀ℕ) (i : σ)
    (hi : 0<u i) : Function.Injective (fun k : ℕ => k • u) := by
  intro k l he
  have H := DFunLike.congr_fun he i
  simp only [Finsupp.smul_apply,nsmul_eq_mul] at H
  exact Nat.eq_of_mul_eq_mul_right hi H

theorem le_coordinate_of_nsmul_le {σ : Type*} (u a : σ→₀ℕ) (i : σ)
    (hi : 0<u i) (k : ℕ) (hk : k • u≤a) : k≤a i := by
  have H := Finsupp.le_def.mp hk i
  simp only [Finsupp.smul_apply,nsmul_eq_mul] at H
  exact (Nat.le_mul_of_pos_right _ hi).trans H

theorem eulerRay_mul_coeff_finite_sum {σ : Type*} (u a : σ→₀ℕ) (i : σ)
    (hi : 0<u i) (G : MvPowerSeries σ ℤ) :
    coeff a (eulerRay u * G) =
      ∑ k ∈ (Finset.range (a i+1)).filter (fun k => k • u≤a), coeff (a-k • u) G := by
  classical
  rw [coeff_mul]
  simp only [eulerRay_coeff,ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  symm
  let T := (Finset.range (a i+1)).filter (fun k => k • u≤a)
  let W := (Finset.antidiagonal a).filter (fun p => ∃ k : ℕ,k • u=p.1)
  change ∑ k∈T, coeff (a-k • u) G = ∑ p∈W, coeff p.2 G
  refine Finset.sum_bij (fun k _ => (k • u,a-k • u)) ?_ ?_ ?_ ?_
  · intro k hk
    have H := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le H),k,rfl⟩
  · intro k _ l _ he
    exact nsmul_inj_of_positive_coordinate u i hi (congrArg Prod.fst he)
  · intro p hp
    obtain ⟨hp',k,hk⟩ := Finset.mem_filter.mp hp
    have hpa := Finset.mem_antidiagonal.mp hp'
    have hle : k • u≤a := by rw [hk,←hpa]; exact le_add_right le_rfl
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_coordinate_of_nsmul_le u a i hi k hle)),hle⟩,Prod.ext hk ?_⟩
    rw [hk,←hpa,add_tsub_cancel_left]
  · intro k _
    rfl

#print axioms eulerRay_mul_coeff_finite_sum
end KiwiLean.P3a
