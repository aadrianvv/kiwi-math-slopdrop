import AffineFiniteSupport
import PeriodicAffineRayClosure

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem affineCells_are_periodic {σ : Type*} [Fintype σ] {f : (σ→ℤ)→ℚ}
    (h : IsAffineCellFn f) : IsPeriodicAffineCellFn f := by
  refine ⟨1,by decide,fun a => h.congr ?_⟩
  intro x
  simp [resVal]

theorem coeffZeroExt_eulerRay {σ : Type*} [Fintype σ]
    (G : MvPowerSeries σ ℤ) (u : σ→₀ℕ) (i₀ : σ) (hi : 0<u i₀) :
    coeffZeroExt (eulerRay u*G)=rayFold (latticeToInt u) i₀ (coeffZeroExt G) := by
  classical
  funext x
  unfold rayFold
  by_cases hx : ∀ i,0≤x i
  · let a := latticeToNat x
    have xa (i : σ) : (a i:ℤ)=x i := Int.toNat_of_nonneg (hx i)
    rw [coeffZeroExt,ite_eq_left hx,eulerRay_mul_coeff_finite_sum u a i₀ hi,Int.cast_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k.toNat) ?_ ?_ ?_ ?_
    · intro k hk hk'
      obtain ⟨hk0,hkU⟩ := Finset.mem_Icc.mp hk
      have hkN : (k.toNat:ℤ)=k := Int.toNat_of_nonneg hk0
      have hka : k.toNat≤a i₀ := by rw [←xa i₀] at hkU; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hka),?_⟩
      apply Finsupp.le_def.mpr
      intro i
      have H : ∀ i,0 ≤ x i-k*(u i:ℤ) := by
        by_contra hn
        exact hk' (ite_eq_right hn)
      have Hi : (k.toNat:ℤ)*(u i:ℤ)≤(a i:ℤ) := by rw [hkN,xa]; linarith only [H i]
      simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using (by exact_mod_cast Hi : k.toNat*u i≤a i)
    · intro k hk _ l hl _ he
      have Hk := (Finset.mem_Icc.mp hk).1
      have Hl := (Finset.mem_Icc.mp hl).1
      omega
    · intro k hk hn
      obtain ⟨hk,hku⟩ := Finset.mem_filter.mp hk
      have hkI : (k:ℤ)∈Finset.Icc 0 (x i₀) := by
        apply Finset.mem_Icc.mpr
        exact ⟨Int.natCast_nonneg _,by rw [←xa]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
      have H : (fun i => x i-(k:ℤ)*latticeToInt u i)=latticeToInt (a-k • u) := by
        funext i
        simp only [latticeToInt,Finsupp.tsub_apply,Nat.cast_sub (Finsupp.le_def.mp hku i),xa]
        simp [Finsupp.smul_apply]
      refine ⟨(k:ℤ),hkI,?_,by simp⟩
      rwa [H,coeffZeroExt_at_nat]
    · intro k hk hk'
      obtain ⟨hk0,_⟩ := Finset.mem_Icc.mp hk
      have hkN : (k.toNat:ℤ)=k := Int.toNat_of_nonneg hk0
      have H : ∀ i,0 ≤ x i-k*(u i:ℤ) := by
        by_contra hn
        exact hk' (ite_eq_right hn)
      have hku : k.toNat • u≤a := by
        apply Finsupp.le_def.mpr
        intro i
        have Hi : (k.toNat:ℤ)*(u i:ℤ)≤(a i:ℤ) := by rw [hkN,xa]; linarith only [H i]
        simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using (by exact_mod_cast Hi : k.toNat*u i≤a i)
      have he : (fun i => x i-k*latticeToInt u i)=latticeToInt (a-k.toNat • u) := by
        funext i
        simp only [latticeToInt,Finsupp.tsub_apply,Nat.cast_sub (Finsupp.le_def.mp hku i),xa]
        simp [Finsupp.smul_apply,hkN]
      rw [he,coeffZeroExt_at_nat]
  · rw [coeffZeroExt,ite_eq_right hx]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk0 := (Finset.mem_Icc.mp hk).1
    apply ite_eq_right
    intro H
    exact hx (fun i => by have h := H i; exact le_trans h (by
      change 0 ≤ x i-k*latticeToInt u i at h
      have hu : 0≤k*latticeToInt u i := mul_nonneg hk0 (Int.natCast_nonneg _)
      linarith only [h,hu]))

theorem polynomial_times_rays_periodic_cells {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℤ) (L : Multiset (σ→₀ℕ)) (hL : ∀ u∈L,u≠0) :
    IsPeriodicAffineCellFn (coeffZeroExt ((P:MvPowerSeries σ ℤ)*eulerRayProduct L)) := by
  induction L using Multiset.induction_on with
  | empty => simpa [eulerRayProduct] using affineCells_are_periodic (coeffZeroExt_polynomial_affine P)
  | cons u L ih =>
    have hu := hL u (by simp)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
    have hh := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have H := ih (fun v hv => hL v (Multiset.mem_cons_of_mem hv))
    have hr := affine_ray_fold_preserves_periodic_cells (latticeToInt u) i _
      H
    rw [←coeffZeroExt_eulerRay _ _ _ hh] at hr
    simpa [eulerRayProduct, mul_left_comm] using hr

#print axioms polynomial_times_rays_periodic_cells
end KiwiLean.P3a
