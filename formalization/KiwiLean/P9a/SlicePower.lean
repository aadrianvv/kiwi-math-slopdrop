import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import KiwiLean.P9a.LatticeSlice

/-! Quantitative slicing in both the total and nonvertex normalizations. -/
namespace KiwiLean.P9a
open Finset
noncomputable section

theorem concave_budget {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ i, w i ^ a) ≤ (Fintype.card I : ℝ) ^ (1 - a) * (∑ i, w i) ^ a := by
  rcases isEmpty_or_nonempty I with hi | hi
  · simp only [Finset.univ_eq_empty, sum_empty]
    positivity
  let t : ℝ := Fintype.card I
  have ht : 0 < t := by
    unfold t
    exact Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card I)
  have hh : (∑ _ : I, t⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_inv_cancel₀ ht.ne'
  have hj := (Real.concaveOn_rpow ha ha').le_map_sum
    (p := w) (fun _ _ ↦ inv_nonneg.mpr ht.le) hh (fun i _ ↦ hw i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  refine ((inv_mul_le_iff₀ ht).mp hj).trans ?_
  change t * (t⁻¹ * ∑ i, w i) ^ a ≤ t ^ (1 - a) * (∑ i, w i) ^ a
  rw [Real.mul_rpow (inv_nonneg.mpr ht.le) (sum_nonneg fun i _ ↦ hw i),
    Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_one]
  rw [div_eq_mul_inv, ← mul_assoc]

namespace Poly
variable {d : ℕ} {a C : ℝ}

private theorem reward_bound {I : Type} [Fintype I] (P : Poly (d+1)) (Q : I → Poly d)
    (w : Poly d → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : P.vertices.card ≤ ∑ i, (Q i).vertices.card)
    (h : ∀ p : Poly d, (p.vertices.card : ℝ) ≤ C * w p ^ a)
    {L : ℝ} (hl : (∑ i, w (Q i)) ≤ L) :
    (P.vertices.card : ℝ) ≤ C * ((Fintype.card I : ℝ) ^ (1 - a) * L ^ a) := by
  calc
    _ ≤ ∑ i, ((Q i).vertices.card : ℝ) := by exact_mod_cast hv
    _ ≤ ∑ i, C * w (Q i) ^ a := sum_le_sum fun i _ ↦ h _
    _ = C * ∑ i, w (Q i) ^ a := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((concave_budget (fun i ↦ w (Q i)) (fun _ ↦ hw _) ha ha').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (sum_nonneg fun _ _ ↦ hw _) hl ha) (by positivity))) hC

theorem total_slice (P : Poly (d+1)) {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ∀ p : Poly d, (p.vertices.card : ℝ) ≤ C * (p.pts.card : ℝ) ^ a) :
    (P.vertices.card : ℝ) ≤ C * (((P.pts.image f).card : ℝ) ^ (1 - a) *
      (P.pts.card : ℝ) ^ a) := by
  obtain ⟨Q, hc, hv, _⟩ := P.slices hf
  have hh := P.reward_bound Q (fun p ↦ (p.pts.card : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    hC ha ha' hv h (L := P.pts.card) (by exact_mod_cast hc.le)
  simpa only [Fintype.card_coe] using hh

/-- Charging one extra point per slice treats empty and positive nonvertex
budgets uniformly. -/
theorem shifted_slice (P : Poly (d+1)) {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ∀ p : Poly d, (p.vertices.card : ℝ) ≤ C * ((p.extra : ℝ) + 1) ^ a) :
    (P.vertices.card : ℝ) ≤ C * (((P.pts.image f).card : ℝ) ^ (1 - a) *
      ((P.extra : ℝ) + (P.pts.image f).card) ^ a) := by
  obtain ⟨Q, _, hv, he⟩ := P.slices hf
  have hs : (∑ i, (((Q i).extra : ℝ) + 1)) ≤ (P.extra : ℝ) + (P.pts.image f).card := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact add_le_add (by exact_mod_cast he) le_rfl
  have hh := P.reward_bound Q (fun p ↦ (p.extra : ℝ) + 1) (fun _ ↦ by positivity)
    hC ha ha' hv h hs
  simpa only [Fintype.card_coe] using hh
end Poly

#print axioms Poly.total_slice
#print axioms Poly.shifted_slice
end
end KiwiLean.P9a
