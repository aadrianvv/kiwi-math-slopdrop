import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Wave 1.1: use an actual maximal determinant simplex in any finite
spanning vertex set to get one barycenter for all supporting directions. -/
namespace KiwiLean.Wave1_1MaxSimplex

open Matrix

def vertexMatrix {F I : Type*} (v : F → I → ℝ) (s : I → F) : Matrix I I ℝ :=
  fun i j => v (s j) i

theorem vertexMatrix_update {F I : Type*} [DecidableEq I]
    (v : F → I → ℝ) (s : I → F) (j : I) (x : F) :
    (vertexMatrix v s).updateCol j (v x) = vertexMatrix v (Function.update s j x) := by
  ext a b
  by_cases hb : b = j
  · subst b
    simp [vertexMatrix]
  · simp [vertexMatrix, hb]

/-- In a finite spanning homogeneous vertex configuration, a single maximal
simplex has barycentric coordinates of magnitude at most one for every vertex. -/
theorem exists_bounded_barycentric {F I : Type*} [Fintype F] [Fintype I] [DecidableEq I]
    (v : F → I → ℝ) (i₀ : I) (hhom : ∀ x, v x i₀ = 1)
    (hspan : ∃ s, (vertexMatrix v s).det ≠ 0) :
    ∃ (s : I → F) (c : F → I → ℝ), (vertexMatrix v s).det ≠ 0 ∧
      (∀ x j, |c x j| ≤ 1) ∧ (∀ x, ∑ j, c x j = 1) ∧
      (∀ x, ∑ j, c x j • v (s j) = v x) := by
  classical
  obtain ⟨s₀, h₀⟩ := hspan
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (I → F))
    (fun s => |(vertexMatrix v s).det|) ⟨s₀, Finset.mem_univ _⟩
  let A := vertexMatrix v s
  have hA : A.det ≠ 0 := by
    have hh := hs s₀ (Finset.mem_univ _)
    change |(vertexMatrix v s₀).det| ≤ |A.det| at hh
    exact abs_pos.mp ((abs_pos.mpr h₀).trans_le hh)
  let c (x : F) (j : I) : ℝ := A.cramer (v x) j / A.det
  have hc (x) : ∑ j, c x j • v (s j) = v x := by
    ext i
    have h := congr_fun (Matrix.mulVec_cramer A (v x)) i
    change (∑ j, A i j * A.cramer (v x) j) = A.det * v x i at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ j, (A.cramer (v x) j / A.det) * A i j) = v x i
    simp_rw [div_mul_eq_mul_div, mul_comm (A.cramer (v x) _) (A i _)]
    rw [← Finset.sum_div, h, mul_comm A.det, mul_div_cancel_right₀ _ hA]
  refine ⟨s, c, hA, ?_, ?_, hc⟩
  · intro x j
    have hh := hs (Function.update s j x) (Finset.mem_univ _)
    change |(vertexMatrix v (Function.update s j x)).det| ≤ |A.det| at hh
    rw [← vertexMatrix_update, ← Matrix.cramer_apply] at hh
    unfold c
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hA), one_mul]
    exact hh
  · intro x
    have h := congr_fun (hc x) i₀
    simpa [hhom] using h

/-- A common center controls the width relative to any supporting functional.
Here the center is the barycenter of the chosen maximal simplex. -/
theorem exists_common_support_center {F I : Type*} [Fintype F] [Fintype I] [DecidableEq I]
    (v : F → I → ℝ) (i₀ : I) (hhom : ∀ x, v x i₀ = 1)
    (hspan : ∃ s, (vertexMatrix v s).det ≠ 0) :
    ∃ (s : I → F) (c : I → ℝ), (vertexMatrix v s).det ≠ 0 ∧
      c = (Fintype.card I : ℝ)⁻¹ • ∑ j, v (s j) ∧
      ∀ (u : (I → ℝ) →ₗ[ℝ] ℝ) (H : ℝ), (∀ x, u (v x) ≤ H) →
        ∀ x y, u (v x) - u (v y) ≤ 2 * (Fintype.card I : ℝ) * (H - u c) := by
  classical
  obtain ⟨s, a, hs, habs, ha1, ha⟩ := exists_bounded_barycentric v i₀ hhom hspan
  let c : I → ℝ := (Fintype.card I : ℝ)⁻¹ • ∑ j, v (s j)
  refine ⟨s,c,hs,rfl,?_⟩
  intro u H hH x y
  let d : ℝ := Fintype.card I
  have hd : (Fintype.card I : ℝ) ≠ 0 := by
    have : Nonempty I := ⟨i₀⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  have hsum : d * u c = ∑ j, u (v (s j)) := by
    simp [c, map_sum, hd, d]
  have hbound (z) : |u (v z) - H| ≤ ∑ j, (H - u (v (s j))) := by
    have hmap : u (v z) = ∑ j, a z j * u (v (s j)) := by
      conv_lhs => rw [← ha z]
      simp [map_sum]
    rw [hmap]
    have hsum' : (∑ j, a z j * u (v (s j))) - H =
        ∑ j, a z j * (u (v (s j)) - H) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha1, one_mul]
    rw [hsum']
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hH _))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (habs z j) (sub_nonneg.mpr (hH _))
  have hs' : (∑ j, (H - u (v (s j)))) = d * H - d * u c := by
    rw [hsum]
    simp [Finset.sum_sub_distrib, nsmul_eq_mul, d]
  have hx := (abs_le.mp (hbound x)).2
  have hy := (abs_le.mp (hbound y)).1
  rw [hs'] at hx hy
  change _ ≤ 2 * d * (H - u c)
  linarith

/-- The same center works for the entire convex hull, not just its vertices.
Subtracting the smallest value of a functional from its largest therefore
bounds the width by twice the dimension factor times the support height. -/
theorem convexHull_common_support_center {F I : Type*} [Fintype F] [Fintype I] [DecidableEq I]
    (v : F → I → ℝ) (i₀ : I) (hhom : ∀ x, v x i₀ = 1)
    (hspan : ∃ s, (vertexMatrix v s).det ≠ 0) :
    ∃ c ∈ convexHull ℝ (Set.range v),
      ∀ (u : (I → ℝ) →ₗ[ℝ] ℝ) (H : ℝ), (∀ x, u (v x) ≤ H) →
        ∀ x ∈ convexHull ℝ (Set.range v), ∀ y ∈ convexHull ℝ (Set.range v),
          u x - u y ≤ 2 * (Fintype.card I : ℝ) * (H - u c) := by
  classical
  obtain ⟨s,c,_,hc,hbound⟩ := exists_common_support_center v i₀ hhom hspan
  have : Nonempty I := ⟨i₀⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  refine ⟨c, ?_, ?_⟩
  · rw [hc, Finset.smul_sum]
    refine (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun _ _ => by positivity) ?_ (fun i _ => subset_convexHull ℝ _ ⟨s i,rfl⟩)
    simp [nsmul_eq_mul, hn]
  · intro u H hH z hz w hw
    let B : ℝ := 2 * (Fintype.card I : ℝ) * (H - u c)
    have hfirst (y : F) : u z ≤ B + u (v y) := by
      refine convexHull_min (𝕜 := ℝ) ?_ (convex_halfSpace_le u.isLinear (B + u (v y))) hz
      rintro _ ⟨x, rfl⟩
      change u (v x) ≤ B + u (v y)
      have hh := hbound u H hH x y
      change u (v x) - u (v y) ≤ B at hh
      linarith
    have hsecond : u z - B ≤ u w := by
      refine convexHull_min (𝕜 := ℝ) ?_ (convex_halfSpace_ge u.isLinear (u z - B)) hw
      rintro _ ⟨y, rfl⟩
      change u z - B ≤ u (v y)
      linarith [hfirst y]
    change u z - u w ≤ B
    linarith

/-- Determinant factor for a simplex in coordinates adapted to the base
hyperplane: the first coordinate is the signed height of the apex and zero
on every base displacement. Works over either the integers or the reals. -/
theorem determinant_height_factor {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (hbase : ∀ j : Fin d, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hbase]

/-- In adapted integral coordinates, normalized base determinant is at most
the normalized full determinant whenever the simplex is nondegenerate. -/
theorem base_abs_det_le {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (hbase : ∀ j : Fin d, A 0 j.succ = 0) (hne : A.det ≠ 0) :
    |(A.submatrix Fin.succ Fin.succ).det| ≤ |A.det| := by
  have hh : A 0 0 ≠ 0 := by
    intro hz
    exact hne (by simp [determinant_height_factor A hbase, hz])
  rw [determinant_height_factor A hbase, abs_mul]
  have hpos : 1 ≤ |A 0 0| := by have := abs_pos.mpr hh; omega
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpos
    (abs_nonneg (A.submatrix Fin.succ Fin.succ).det)

end KiwiLean.Wave1_1MaxSimplex

