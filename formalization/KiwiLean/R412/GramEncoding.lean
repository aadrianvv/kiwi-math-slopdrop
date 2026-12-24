import KiwiLean.R412.SearchEncoding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# R412: the determinant bound for a full-rank system

Use all tight rows at once rather than selecting a square subsystem.
The integer normal matrix has entries bounded by nL², and one
common denominator (the absolute determinant) suffices for the
entire rational vertex. It is independent of every objective.
-/

set_option autoImplicit false
open Finset Matrix
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {ι : Type*} {m L n : ℕ} {x : Point m}

theorem determinant_bound (A : Matrix (Fin m) (Fin m) ℤ) (ha : ∀ i j, |A i j| ≤ L) :
    A.det.natAbs ≤ m.factorial * L^m := by
  have he (σ : Equiv.Perm (Fin m)) :
      |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ) * ∏ i, A (σ i) i| ≤ (L:ℤ)^m := by
    have hu : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> simp
    rw [abs_mul,hu,one_mul,abs_prod]
    simpa using prod_le_prod₀ (s := univ) (f := fun i => |A (σ i) i|) (g := fun _ => (L:ℤ))
      (fun i _ => abs_nonneg _) (fun i _ => ha _ _)
  have hh : |A.det| ≤ (m.factorial:ℤ) * L^m := by
    rw [det_apply']
    apply (abs_sum_le_sum_abs ..).trans
    have hh := sum_le_card_nsmul univ
      (fun σ : Equiv.Perm (Fin m) => |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i|)
      ((L:ℤ)^m) (fun σ _ => he σ)
    simpa only [nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin,Int.cast_id] using hh
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

def rat : ℤ →+* ℚ := Int.castRingHom ℚ

theorem square_encoding (A : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ)
    (hu : IsUnit (rat.mapMatrix A)) (he : rat.mapMatrix A *ᵥ x = rat ∘ b) :
    Encoded x A.det.natAbs := by
  have hh : A.det ≠ 0 := by
    intro hz
    have hd := ((rat.mapMatrix A).isUnit_iff_isUnit_det.mp hu).ne_zero
    rw [← rat.map_det,hz,map_zero] at hd
    exact hd rfl
  have hz : (A.det.natAbs : ℚ) = |rat A.det| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rfl
  refine ⟨A.det.natAbs,Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh),le_rfl,fun i => ?_⟩
  have hv : rat ((A.adjugate *ᵥ b) i) = x i * rat A.det := by
    rw [rat.map_mulVec,← he,← RingHom.mapMatrix_apply,rat.map_adjugate,
      mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,← rat.map_det]
    exact mul_comm _ _
  rw [hz]
  rcases le_total 0 (rat A.det) with h|h
  · rw [abs_of_nonneg h]
    exact ⟨_,hv.symm⟩
  · rw [abs_of_nonpos h,mul_neg,← hv,← map_neg]
    exact ⟨_,rfl⟩

variable [Fintype ι]

theorem gram_unit (A : Matrix ι (Fin m) ℚ)
    (h : ∀ d : Point m, A *ᵥ d = 0 → d = 0) : IsUnit (Aᵀ * A) := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  apply h
  have hv : (Aᵀ*A) *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
  rw [← mulVec_mulVec] at hv
  have he := congrArg (dotProduct (u-v)) hv
  rwa [dotProduct_mulVec,vecMul_transpose,dotProduct_zero,dotProduct_self_eq_zero] at he

theorem gram_encoding (A : Matrix ι (Fin m) ℤ) (b : ι → ℤ)
    (hn : Fintype.card ι ≤ n) (ha : ∀ i j, |A i j| ≤ L)
    (he : A.map rat *ᵥ x = rat ∘ b)
    (h : ∀ d : Point m, A.map rat *ᵥ d = 0 → d = 0) :
    Encoded x (m.factorial * (n * L^2)^m) := by
  have hu : IsUnit (rat.mapMatrix (Aᵀ*A)) := by
    rw [RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
    exact gram_unit _ h
  have hh : rat.mapMatrix (Aᵀ*A) *ᵥ x = rat ∘ (Aᵀ *ᵥ b) := by
    rw [RingHom.mapMatrix_apply,Matrix.map_mul,← mulVec_mulVec,he]
    exact funext fun i => (rat.map_mulVec _ _ i).symm
  apply (square_encoding _ _ hu hh).mono
  apply determinant_bound
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  have hb (k : ι) : |Aᵀ i k * A k j| ≤ (L:ℤ)^2 := by
    rw [transpose_apply,abs_mul,pow_two]
    exact mul_le_mul (ha _ _) (ha _ _) (abs_nonneg _) (by positivity)
  have ht := sum_le_card_nsmul univ _ ((L:ℤ)^2) (fun k _ => hb k)
  rw [card_univ,nsmul_eq_mul] at ht
  push_cast
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _))

end KiwiLean.R412.Adaptive
