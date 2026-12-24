import KiwiLean.R001.GlobalWitnesses
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exact lattice-spacing test for the rational simplex left by a strict cut. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset
noncomputable section

variable {J : Type*} [Fintype J]

private def cutSectionLocal (J : Type*) [Fintype J] (p M : ℕ) :=
  graftSection (cutHeightOn J p) (closedOrthant J) M

private theorem coord_axis [DecidableEq J] (q : ℝ) (j : J) :
    ∑ i : J, (fun i ↦ if i = j then q else 0) i = q := by
  simp

private theorem axis_mem_section [DecidableEq J] (p M : ℕ) (hp : 0 < p) (j : J) :
    (fun i : J ↦ if i = j then (M:ℝ)/p else 0) ∈ cutSectionLocal J p M := by
  refine ⟨fun i ↦ ?_,?_⟩
  · change 0 ≤ (if i = j then (M:ℝ)/p else 0)
    split <;> positivity
  · change cutHeightOn J p _ = (M:ℝ)
    rw [cutHeightOn_eval,coord_axis]
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp

private theorem cutSection_scale (p M k : ℕ) (hk : 0 < k) :
    (fun x : J → ℝ ↦ (k:ℝ) • x) '' cutSectionLocal J p M = cutSectionLocal J p (M*k) := by
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun j ↦ mul_nonneg K.le (hy.1 j),?_⟩
    change cutHeightOn J p ((k:ℝ) • y) = ((M*k:ℕ):ℝ)
    rw [map_smul,hy.2,smul_eq_mul,Nat.cast_mul,mul_comm]
  · intro hx
    refine ⟨(k:ℝ)⁻¹ • x,⟨fun j ↦ mul_nonneg (inv_nonneg.mpr K.le) (hx.1 j),?_⟩,?_⟩
    · change cutHeightOn J p ((k:ℝ)⁻¹ • x) = (M:ℝ)
      rw [map_smul,hx.2,smul_eq_mul,Nat.cast_mul,mul_left_comm,inv_mul_cancel₀ K.ne',mul_one]
    · change (k:ℝ) • ((k:ℝ)⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ K.ne',one_smul]

variable [Nonempty J]

theorem cutSection_span_index_iff (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ
      ((fun x ↦ (k:ℝ) • x) '' graftSection (cutHeightOn J p) (closedOrthant J) M)) ↔ p ∣ M*k := by
  classical
  let j : J := Classical.choice inferInstance
  change (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ
    ((fun x ↦ (k:ℝ) • x) '' cutSectionLocal J p M)) ↔ _
  rw [cutSection_scale _ _ _ hk]
  let o : J → ℝ := fun i ↦ if i = j then ((M*k:ℕ):ℝ)/p else 0
  have ho : o ∈ cutSectionLocal J p (M*k) := axis_mem_section p _ hp j
  let A := AffineSubspace.mk' o (cutHeightOn J p).ker
  have hA : cutSectionLocal J p (M*k) ⊆ A := by
    intro x hx
    apply AffineSubspace.mem_mk'.mpr
    rw [LinearMap.mem_ker]
    change cutHeightOn J p (x-o) = 0
    rw [map_sub,hx.2,ho.2,sub_self]
  constructor
  · rintro ⟨z,hz⟩
    have H := (affineSpan_le.mpr hA) hz
    change castPoint z ∈ AffineSubspace.mk' o (cutHeightOn J p).ker at H
    rw [AffineSubspace.mem_mk',LinearMap.mem_ker] at H
    change cutHeightOn J p (castPoint z-o) = 0 at H
    rw [map_sub,ho.2,sub_eq_zero,cutHeightOn_eval] at H
    have hi : (p:ℤ)*(∑ j, z j) = ((M*k:ℕ):ℤ) := by
      exact_mod_cast (show (p:ℝ)*(∑ j, (z j:ℝ)) = ((M*k:ℕ):ℝ) from H)
    exact Int.natCast_dvd_natCast.mp ⟨∑ j, z j,hi.symm⟩
  · rintro ⟨u,hu⟩
    let z : J → ℤ := fun i ↦ if i=j then (u:ℤ) else 0
    refine ⟨z,subset_affineSpan ℝ _ ?_⟩
    have eq : castPoint z = o := by
      funext i
      have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hR : ((M*k:ℕ):ℝ) / p = (u:ℝ) := by
        rw [hu,Nat.cast_mul]
        field_simp
      change ((if i=j then (u:ℤ) else 0 : ℤ):ℝ) =
        (if i=j then ((M*k:ℕ):ℝ)/p else 0)
      by_cases h : i=j
      · simp only [ite_eq_left h,Int.cast_natCast,hR]
      · simp [h]
    exact eq.symm ▸ ho

/-- The cut section is a simplex of codimension one. -/
theorem cutSection_finrank (p M : ℕ) (hp : 0 < p) (hM : 0 < M) :
    Module.finrank ℝ (affineSpan ℝ
      (graftSection (cutHeightOn J p) (closedOrthant J) M)).direction = Fintype.card J - 1 := by
  classical
  let A := (M:ℝ)/p
  have ha : 0 < A := div_pos (by exact_mod_cast hM) (by exact_mod_cast hp)
  have he (j : J) : rationalPoint (cutVertex J p M j) =
      A • (Pi.basisFun ℝ J j) := by
    funext i
    by_cases h : j=i <;> simp [rationalPoint,cutVertex,A,h,Pi.basisFun_apply]
  have hi : AffineIndependent ℝ (fun j : J ↦ A • Pi.basisFun ℝ J j) :=
    (affineIndependent_smul (k := ℝ) (a := Units.mk0 A ha.ne')).mpr
      (Pi.basisFun ℝ J).linearIndependent.affineIndependent
  rw [cutSection_hull J p M hp hM,affineSpan_convexHull,direction_affineSpan]
  rw [funext he]
  exact hi.finrank_vectorSpan (by have := Fintype.card_pos (α := J); omega)

#print axioms cutSection_finrank
#print axioms cutSection_span_index_iff
end
end KiwiLean.R001
