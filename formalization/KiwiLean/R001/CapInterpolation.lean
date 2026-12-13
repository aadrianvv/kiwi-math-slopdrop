import KiwiLean.R001.BernoulliMoment
import KiwiLean.Wave3_7Pivot
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Extract every Bernoulli degree from the plus-cap fluctuations by using
one positive scale per column of the Vandermonde system. -/

namespace KiwiLean.R001

open scoped BigOperators
open Polynomial

variable {N : ℕ} [NeZero N]
local notation "G" => (ZMod N)ˣ

private noncomputable def shiftAverageLinear (d : ℕ) :
    (ZMod N → ℚ) →ₗ[ℚ] (ZMod N → ℚ) where
  toFun := shiftAverage d
  map_add' f g := by
    funext x
    simp [shiftAverage, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    funext x
    simp only [shiftAverage, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]
    ring

private noncomputable def removePeriodsLinear (ds : List ℕ) :
    (ZMod N → ℚ) →ₗ[ℚ] (ZMod N → ℚ) :=
  match ds with
  | [] => LinearMap.id
  | d :: ds => removePeriodsLinear ds -
      (shiftAverageLinear d).comp (removePeriodsLinear ds)

private theorem removePeriodsLinear_apply (ds : List ℕ) (f : ZMod N → ℚ) :
    removePeriodsLinear ds f = removePeriods ds f := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [removePeriodsLinear, LinearMap.sub_apply, LinearMap.comp_apply, ih, removePeriods]
    rfl

/-- Rational-linearity of the primitive-period projector. -/
noncomputable def exactOrderLinear : (ZMod N → ℚ) →ₗ[ℚ] (ZMod N → ℚ) :=
  removePeriodsLinear (properPeriods N)

@[simp] theorem exactOrderLinear_apply (f : ZMod N → ℚ) :
    exactOrderLinear f = exactOrder f := removePeriodsLinear_apply _ _

/-- Vector-valued Vandermonde inversion over the rationals. -/
theorem mem_span_vandermonde_samples {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (c : Fin n → V) (x : Fin n → ℚ) (hx : Function.Injective x) (j : Fin n) :
    c j ∈ Submodule.span ℚ (Set.range (fun i ↦
      ∑ k : Fin n, x i ^ (k : ℕ) • c k)) := by
  let A := Matrix.vandermonde x
  have ha : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have he (k : Fin n) : (∑ i : Fin n, A⁻¹ j i * x i ^ (k : ℕ)) = if j = k then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ M j k)
      (A.nonsing_inv_mul ha)
    simpa only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.vandermonde_apply] using h
  have hsum : (∑ i : Fin n, A⁻¹ j i • (∑ k : Fin n, x i ^ (k : ℕ) • c k)) ∈
      Submodule.span ℚ (Set.range (fun i ↦ ∑ k : Fin n, x i ^ (k : ℕ) • c k)) := by
    exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))
  simp only [Finset.smul_sum, smul_smul] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.sum_smul, he, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  exact hsum

/-- Equation (R001 §1) for the degree-i residue of the plus cap. Index `n`
is one less than the simplex slice dimension, as in Wave 3.7's notation. -/
noncomputable def plusCapResidue (n U : ℕ) (a : ZMod N) : ℚ :=
  KiwiLean.Wave3_7.capResiduePlus n ((N : ℚ) * U) ((a.val : ℚ) / N)

/-- The positive-scale plus-cap residue formulas fill the rational primitive
space using just the scales `U = 1, …, n+2` and unit dilations. -/
theorem plusCapResidue_span (n : ℕ) (hN : 1 < N) (g : ZMod N → ℚ) :
    exactOrder g ∈ Submodule.span ℚ (Set.range (fun p : Fin (n+2) × G ↦
      exactOrder (fun x ↦ plusCapResidue n (p.1.val+1) ((p.2 : ZMod N) * x)))) := by
  let S := Submodule.span ℚ (Set.range (fun p : Fin (n+2) × G ↦
      exactOrder (fun x ↦ plusCapResidue n (p.1.val+1) ((p.2 : ZMod N) * x))))
  have hBern (u : G) (j : Fin (n+2)) :
      exactOrder (fun x ↦ bernoulliSample (j.val+1) ((u : ZMod N) * x)) ∈ S := by
    let x (i : Fin (n+2)) : ℚ := N * ((i.val : ℚ)+1)
    have hx : Function.Injective x := by
      intro i k h
      have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hh := mul_left_cancel₀ hN' h
      have hk : (i.val : ℚ) = k.val := add_right_cancel hh
      exact Fin.ext (by exact_mod_cast hk)
    let w (k : Fin (n+2)) : ℚ :=
      - (preHilbertPoly ℚ (n+1) 0).coeff k.val / (k.val+1 : ℚ)
    let B (k : Fin (n+2)) : ZMod N → ℚ :=
      exactOrder (fun x ↦ bernoulliSample (k.val+1) ((u : ZMod N) * x))
    let c (k : Fin (n+2)) : ZMod N → ℚ := w k • B k
    have he (i : Fin (n+2)) : (∑ k : Fin (n+2), x i ^ (k : ℕ) • c k) =
        exactOrder (fun a ↦ plusCapResidue n (i.val+1) ((u : ZMod N) * a)) := by
      rw [← exactOrderLinear_apply]
      calc
        _ = exactOrderLinear (∑ k : Fin (n+2), (x i ^ (k : ℕ) * w k) •
            (fun a ↦ bernoulliSample (k.val+1) ((u : ZMod N) * a))) := by
          simp only [map_sum, map_smul, exactOrderLinear_apply, c, B, smul_smul]
        _ = _ := by
          congr 1
          funext a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, plusCapResidue,
            KiwiLean.Wave3_7.capResiduePlus, KiwiLean.Wave3_7.primitiveValue,
            ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range, x, w, bernoulliSample,
            Nat.cast_add, Nat.cast_one]
          apply Finset.sum_congr rfl
          intro k _
          ring
    have hS : Submodule.span ℚ (Set.range (fun i : Fin (n+2) ↦
        ∑ k : Fin (n+2), x i ^ (k : ℕ) • c k)) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (∑ k : Fin (n+2), x i ^ (k : ℕ) • c k) ∈ S
      rw [he]
      exact Submodule.subset_span ⟨(i,u), rfl⟩
    have hc : c j ∈ S := hS (mem_span_vandermonde_samples c x hx j)
    have hw : w j ≠ 0 := div_ne_zero (neg_ne_zero.mpr
      (KiwiLean.Wave3_7.hilbert_coeff_pos (n+1) j.val (by omega)).ne')
      (by positivity)
    have h := S.smul_mem (w j)⁻¹ hc
    simpa only [c, smul_smul, inv_mul_cancel₀ hw, one_smul] using h
  apply (Submodule.span_le.mpr ?_) (actual_bernoulli_pair_spans hN g)
  rintro _ ⟨⟨b,u⟩, rfl⟩
  cases b
  · exact hBern u ⟨1, by omega⟩
  · exact hBern u ⟨0, by omega⟩

#print axioms plusCapResidue_span

end KiwiLean.R001
