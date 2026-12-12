import EulerRayCoefficient

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def rayCut {σ : Type*} (u a : σ→₀ℕ) (hu : u≠0) : ℕ :=
  u.support.inf' (Finsupp.support_nonempty_iff.mpr hu) (fun i => a i / u i)

theorem nsmul_le_iff_le_rayCut {σ : Type*} (u a : σ→₀ℕ) (hu : u≠0) (k : ℕ) :
    k • u≤a ↔ k≤rayCut u a hu := by
  classical
  rw [rayCut,Finset.le_inf'_iff,Finsupp.le_def]
  constructor
  · intro h i hi
    have hu := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have H := h i
    exact (Nat.le_div_iff_mul_le hu).mpr
      (show k*u i≤a i by simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using H)
  · intro h i
    by_cases H : u i=0
    · simp [Finsupp.smul_apply,H]
    · have h' := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero H)).mp (h i (Finsupp.mem_support_iff.mpr H))
      simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using h'

theorem eulerRay_mul_coeff_cut {σ : Type*} (u a : σ→₀ℕ) (hu : u≠0) (G : MvPowerSeries σ ℤ) :
    coeff a (eulerRay u*G)=∑ k∈Finset.range (rayCut u a hu+1), coeff (a-k • u) G := by
  classical
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
  have H := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  rw [eulerRay_mul_coeff_finite_sum u a i H]
  congr 1
  ext k
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.lt_succ_iff,Nat.lt_succ_iff,
    ←nsmul_le_iff_le_rayCut]
  exact ⟨And.right,fun hk => ⟨le_coordinate_of_nsmul_le u a i H k hk,hk⟩⟩

#print axioms eulerRay_mul_coeff_cut
end KiwiLean.P3a
