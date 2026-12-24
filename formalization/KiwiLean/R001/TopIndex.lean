import KiwiLean.Wave3_7WedgeBody
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The local arithmetic witness for the index of a wedge's exposed top box. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

private def topOrigin (n i a p k : ℕ) : WedgeAxis n i → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun u ↦ u.elim ((a:ℝ)*k/p) (fun _ ↦ 0))

private theorem topOrigin_mem (n i a p k : ℕ) :
    topOrigin n i a p k ∈ wedgeTop n i a p k := by
  simp [topOrigin,wedgeTop]

private theorem height_of_mem_affineSpan {n i a p k : ℕ} {x : WedgeAxis n i → ℝ}
    (hx : x ∈ affineSpan ℝ (wedgeTop n i a p k)) : x (.inr none) = (a:ℝ)*k/p := by
  let L : (WedgeAxis n i → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (.inr none)
  let A := AffineSubspace.mk' (topOrigin n i a p k) L.ker
  have hc : wedgeTop n i a p k ⊆ A := by
    intro y hy
    apply AffineSubspace.mem_mk'.mpr
    rw [LinearMap.mem_ker]
    change y (.inr none) - (a:ℝ)*k/p = 0
    exact sub_eq_zero.mpr hy.2.1
  have hxA := affineSpan_le.mpr hc hx
  dsimp [A] at hxA
  rw [AffineSubspace.mem_mk',LinearMap.mem_ker] at hxA
  change x (.inr none) - (a:ℝ)*k/p = 0 at hxA
  exact sub_eq_zero.mp hxA

/-- At scale `k` the affine span of the wedge top meets the lattice exactly
when `p` divides `k`, provided the apex numerator is a unit modulo `p`. -/
theorem wedgeTop_index_iff (n i a p k : ℕ) (hp : 0 < p) (hcop : p.Coprime a) :
    (∃ z : WedgeAxis n i → ℤ, castPoint z ∈ affineSpan ℝ (wedgeTop n i a p k)) ↔ p ∣ k := by
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · rintro ⟨z,hz⟩
    have hh := height_of_mem_affineSpan hz
    change ((z (.inr none):ℤ):ℝ) = (a:ℝ)*k/p at hh
    have hprod := (eq_div_iff hpR).mp hh
    have hI : z (.inr none) * (p:ℤ) = ((a*k:ℕ):ℤ) := by exact_mod_cast hprod
    have hd : (p:ℤ) ∣ ((a*k:ℕ):ℤ) := ⟨z (.inr none),hI.symm.trans (mul_comm ..)⟩
    exact hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hd)
  · rintro ⟨v,rfl⟩
    let z : WedgeAxis n i → ℤ := Sum.elim (fun _ ↦ 0) (fun u ↦ u.elim (a*v:ℤ) (fun _ ↦ 0))
    refine ⟨z,subset_affineSpan ℝ _ ?_⟩
    change (∀ j, castPoint z (.inl j)=0) ∧ castPoint z (.inr none)=(a:ℝ)*(p*v:ℕ)/p ∧
      ∀ j, castPoint z (.inr (some j)) ∈ Icc 0 ((p*v:ℕ):ℝ)
    have h : (a:ℝ)*v = (a:ℝ)*(p*v:ℕ)/p := by
      push_cast
      field_simp
    exact ⟨by simp [castPoint,z],by simpa [castPoint,z] using h,by simp [castPoint,z,Nat.cast_nonneg,mul_nonneg]⟩

/-- Height exposes precisely the top box of the cap. -/
theorem wedgeTop_isExposed (n i a p U k : ℕ) (ha : 0 < a) (hp : 0 < p)
    (hU : 0 < U) (hk : 0 < k) :
    IsExposed ℝ (wedgeBody n i a p U k) (wedgeTop n i a p k) := by
  let L : (WedgeAxis n i → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr none)
  let A := (a:ℝ)*k/p
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hUR : 0 < (U:ℝ) := by exact_mod_cast hU
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have hA : (p:ℝ)*U*A = (a:ℝ)*U*k := by dsimp [A]; field_simp
  have inside : wedgeTop n i a p k ⊆ wedgeBody n i a p U k := by
    intro x hx
    rw [wedgeBody_hull n i a p U k ha hp hU hk]
    exact subset_convexHull ℝ _ (Or.inr hx)
  have bound (x : WedgeAxis n i → ℝ) (hx : x ∈ wedgeBody n i a p U k) :
      (a:ℝ)*(∑ j, x (.inl j)) + (p:ℝ)*U*x (.inr none) ≤ (p:ℝ)*U*A := by
    have hh : (a:ℝ)*(∑ j, x (.inl j)) + ((p*U:ℕ):ℝ)*x (.inr none)
        ≤ ((a*U*k:ℕ):ℝ) := hx.2.1
    push_cast at hh
    rwa [hA]
  have upper (x : WedgeAxis n i → ℝ) (hx : x ∈ wedgeBody n i a p U k) :
      x (.inr none) ≤ A := by
    have hsum : 0 ≤ ∑ j, x (.inl j) := Finset.sum_nonneg fun j _ ↦ hx.1 _
    exact le_of_mul_le_mul_left ((le_add_of_nonneg_left (mul_nonneg haR.le hsum)).trans
      (bound x hx)) (mul_pos hpR hUR)
  refine fun _ ↦ ⟨L, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨inside hx,fun y hy ↦ ?_⟩
    change y (.inr none) ≤ x (.inr none)
    exact (upper y hy).trans_eq hx.2.1.symm
  · intro x hx
    have hex : x (.inr none) = A := le_antisymm (upper x hx.1)
      (hx.2 _ (inside (topOrigin_mem n i a p k)))
    have hh := bound x hx.1
    rw [hex,add_le_iff_nonpos_left] at hh
    have hsum := nonpos_of_mul_nonpos_right hh haR
    refine ⟨fun j ↦ le_antisymm ?_ (hx.1.1 _),hex,fun j ↦ ⟨hx.1.1 _,?_⟩⟩
    · exact (Finset.single_le_sum (fun j _ ↦ hx.1.1 (.inl j)) (Finset.mem_univ _)).trans hsum
    · have hJ : x (.inr (some j)) + (p:ℝ)*x (.inr none) ≤ (((1+a)*k:ℕ):ℝ) := hx.1.2.2 j
      rw [hex] at hJ
      push_cast at hJ
      have hPa : (p:ℝ)*A = (a:ℝ)*k := by dsimp [A]; field_simp
      rw [hPa] at hJ
      linarith

theorem wedgeTop_closed (n i a p k : ℕ) : IsClosed (wedgeTop n i a p k) := by
  have eq : wedgeTop n i a p k =
      (⋂ j : Fin n, {y | y (.inl j) = 0}) ∩
        ({y | y (.inr none) = (a:ℝ)*k/p} ∩
          ⋂ j : Fin i, (fun y : WedgeAxis n i → ℝ ↦ y (.inr (some j))) ⁻¹' Icc 0 (k:ℝ)) := by
    ext x
    simp [wedgeTop]
  rw [eq]
  exact (isClosed_iInter (fun j ↦ isClosed_eq (continuous_apply (.inl j : WedgeAxis n i)) continuous_const)).inter
    ((isClosed_eq (continuous_apply (.inr none : WedgeAxis n i)) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply (.inr (some j) : WedgeAxis n i))))

/-- At positive integer scale, the top box is the actual dilation of the
base-scale top, not merely a set with a matching affine span. -/
theorem wedgeTop_scale (n i a p k : ℕ) (hk : 0 < k) :
    (fun x : WedgeAxis n i → ℝ ↦ (k:ℝ) • x) '' wedgeTop n i a p 1 = wedgeTop n i a p k := by
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun j ↦ by simp [hy.1 j],?_,fun j ↦ ?_⟩
    · change (k:ℝ)*y (.inr none) = (a:ℝ)*k/p
      rw [hy.2.1]
      push_cast
      ring
    · exact ⟨mul_nonneg K.le (hy.2.2 j).1,
        (mul_le_mul_of_nonneg_left (hy.2.2 j).2 K.le).trans_eq (by simp)⟩
  · intro hx
    refine ⟨(k:ℝ)⁻¹ • x,⟨fun j ↦ by simp [hx.1 j],?_,fun j ↦ ?_⟩,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_one]
      rw [hx.2.1]
      field_simp
    · exact ⟨mul_nonneg (inv_nonneg.mpr K.le) (hx.2.2 j).1,
        (mul_le_mul_of_nonneg_left (hx.2.2 j).2 (inv_nonneg.mpr K.le)).trans_eq (by
          rw [inv_mul_cancel₀ K.ne',Nat.cast_one])⟩
    · change (k:ℝ) • ((k:ℝ)⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ K.ne',one_smul]

#print axioms wedgeTop_index_iff
#print axioms wedgeTop_isExposed
#print axioms wedgeTop_scale
end
end KiwiLean.R001
