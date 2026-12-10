module

public import KiwiLean.Wave2_6Witness
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Pi

/-!
# Exposing the generators of a lattice convex hull

A linear functional that is strictly maximized at one generator exposes that
point in the real convex hull. The published 18 generators admit integer
exposing directions, checked over the full finite table.
-/

@[expose] public section

namespace KiwiLean.Wave2_6

open Set

/-- A point strictly maximizing a linear functional among the generators is
an extreme point of their real convex hull. -/
theorem mem_extremePoints_convexHull_of_strict_linear
    {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {p : E}
    (hp : p ∈ S) (f : E →ₗ[ℝ] ℝ)
    (hstrict : ∀ q ∈ S, q ≠ p → f q < f p) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  let U : Set E := {q | q = p ∨ f q < f p}
  have hUle (q : E) (hq : q ∈ U) : f q ≤ f p := by
    rcases hq with rfl | hlt
    · rfl
    · exact hlt.le
  have hU : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa only [ha0, zero_add] using hab
      simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hy
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by simpa only [hb0, add_zero] using hab
      simpa only [ha1, hb0, one_smul, zero_smul, add_zero] using hx
    have hconv (h : f x < f p ∨ f y < f p) :
        f (a • x + b • y) < f p := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← one_mul (f p), ← hab, add_mul]
      rcases h with hx' | hy'
      · exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx' (lt_of_le_of_ne ha (Ne.symm ha0)))
          (mul_le_mul_of_nonneg_left (hUle y hy) hb)
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (hUle x hx) ha)
          (mul_lt_mul_of_pos_left hy' (lt_of_le_of_ne hb (Ne.symm hb0)))
    change a • x + b • y = p ∨ f (a • x + b • y) < f p
    by_cases he : x = p ∧ y = p
    · left
      rw [he.1, he.2, ← add_smul, hab, one_smul]
    · refine Or.inr (hconv ?_)
      rcases hx with hx | hx
      · exact Or.inr (hy.resolve_left (fun hy => he ⟨hx, hy⟩))
      · exact Or.inl hx
  have hsub : S ⊆ U := fun q hq =>
    (eq_or_ne q p).imp_right (hstrict q hq)
  have hHull := convexHull_min hsub hU
  rw [(convex_convexHull ℝ S).mem_extremePoints_iff_convex_sdiff]
  refine ⟨subset_convexHull ℝ S hp, ?_⟩
  have hcut : convexHull ℝ S \ {p} = convexHull ℝ S ∩ f ⁻¹' Iio (f p) := by
    ext q
    exact ⟨fun h => ⟨h.1, (hHull h.1).resolve_left h.2⟩,
      fun h => ⟨h.1, fun he => (ne_of_lt h.2) (congrArg f he)⟩⟩
  rw [hcut]
  exact (convex_convexHull ℝ S).inter ((convex_Iio _).linear_preimage f)

/-- Interpret an integer direction as a real linear functional. -/
def exposingFunctional {d : ℕ} (w : Fin d → ℤ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (w i : ℝ) * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem exposingFunctional_cast {d : ℕ} (w p : Fin d → ℤ) :
    exposingFunctional w (fun i => (p i : ℝ)) = (((∑ i, w i * p i) : ℤ) : ℝ) := by
  change (∑ i, (w i : ℝ) * (p i : ℝ)) = _
  simp only [Int.cast_sum, Int.cast_mul]

/-- Integer strict-exposure inequalities certify exactly the extreme points
of the real convex hull. -/
theorem extremePoints_of_integer_exposures {d : ℕ} (V : Finset (Fin d → ℤ))
    (h : ∀ p ∈ V, ∃ w : Fin d → ℤ, ∀ q ∈ V, q ≠ p →
      (∑ i, w i * q i) < ∑ i, w i * p i) :
    (convexHull ℝ ((fun p : Fin d → ℤ => fun i => (p i : ℝ)) '' (V : Set _))).extremePoints ℝ =
      (fun p : Fin d → ℤ => fun i => (p i : ℝ)) '' (V : Set _) := by
  refine subset_antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w, hw⟩ := h p hp
  apply mem_extremePoints_convexHull_of_strict_linear (mem_image_of_mem _ hp)
    (exposingFunctional w)
  rintro _ ⟨q, hq, rfl⟩ hne
  rw [exposingFunctional_cast, exposingFunctional_cast]
  have hqp : q ≠ p := by rintro rfl; exact hne rfl
  exact_mod_cast hw q hq hqp

/-- Integer directions strictly exposing the published 18 generators. -/
def normal3 : Fin 18 → ZPoint3 :=
  ![![-1,-1,0], ![-3,-1,-2], ![-2,1,2], ![-2,1,0],
    ![-1,-3,-2], ![1,-2,2], ![-1,-1,-2], ![-1,1,-2], ![-1,2,3], ![-1,2,0],
    ![1,-2,0], ![1,-1,-2], ![2,-1,3], ![1,1,-2], ![1,1,2], ![1,2,0],
    ![2,-1,0], ![2,1,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normal3_exposes :
    ∀ i j : Fin 18, j ≠ i → dot3 (normal3 i) (vertex3 j) < dot3 (normal3 i) (vertex3 i) := by
  decide +kernel

/-- The real convex hull of the 18 generators has precisely those extreme points. -/
theorem hull3_extremePoints :
    hull3.extremePoints ℝ = realPoint3 '' (↑vertices3 : Set ZPoint3) := by
  apply extremePoints_of_integer_exposures
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨normal3 i, ?_⟩
  intro q hq hne
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  exact normal3_exposes i j (fun he => hne (congrArg vertex3 he))

/-- The 18 certified generators give 18 actual extreme points. -/
theorem card_extremePoints_hull3 : (hull3.extremePoints ℝ).ncard = 18 := by
  rw [hull3_extremePoints]
  rw [Set.ncard_image_of_injective _ realPoint3_injective, Set.ncard_coe_finset, vertices3_card]

#print axioms extremePoints_of_integer_exposures
#print axioms hull3_extremePoints
#print axioms card_extremePoints_hull3

end KiwiLean.Wave2_6
