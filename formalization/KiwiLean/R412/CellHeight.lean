import KiwiLean.R412.StarTuples

/-!
# R412 §7, TREE-HOST (8): the truncated cell height

Use the minimum over a finite set with the cap itself inserted, thereby
also covering an empty forbidden set and a cell equal to the full space.
The Lipschitz and vanishing properties hold on pseudometrics.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation

variable {X : Type*} [Fintype X] (D : PseudoMetricSpace X)
  {A Y : Finset X} {p a : ℝ} {x y : X}

def height (A Y : Finset X) (p : ℝ) (x : X) :=
  (insert p (((univ \ A) ∪ Y).image (pdist D x))).min' (insert_nonempty _ _)

theorem height_le (A Y : Finset X) (p : ℝ) (x : X) : height D A Y p x ≤ p :=
  min'_le _ _ (mem_insert_self _ _)

theorem height_le_dist (h : y ∉ A ∨ y ∈ Y) : height D A Y p x ≤ pdist D x y := by
  apply min'_le
  exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (by simpa using h)))

theorem le_height (hp : a ≤ p) (h : ∀ y, y ∉ A ∨ y ∈ Y → a ≤ pdist D x y) :
    a ≤ height D A Y p x := by
  apply le_min'
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact h y (by simpa using hy)

theorem height_nn (hp : 0 ≤ p) (A Y : Finset X) (x : X) : 0 ≤ height D A Y p x :=
  le_height D hp (fun _ _ => pdist_nn _ _ _)

theorem height_zero (hp : 0 ≤ p) (h : x ∉ A ∨ x ∈ Y) : height D A Y p x = 0 :=
  le_antisymm ((height_le_dist D h).trans_eq (pdist_zero _ _)) (height_nn D hp _ _ _)

theorem height_change (A Y : Finset X) (p : ℝ) (x y : X) :
    height D A Y p x - height D A Y p y ≤ pdist D x y := by
  rw [sub_le_comm]
  apply le_height D
  · linarith [height_le D A Y p x,pdist_nn D x y]
  intro z hz
  linarith [height_le_dist (x := x) (p := p) D hz,pdist_tri D x y z]

/-- At a padded point the cap and every potential minimizing distance
dominate U/(8MC), by forbidden separation and U < a. -/
theorem height_large {M C U : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) (hU : 0 ≤ U) (ha : U ≤ a)
    (hpad : ∀ y, pdist D x y ≤ U/(8*M) → y ∈ A)
    (hy : ∀ y ∈ Y, a ≤ C * pdist D x y) :
    U ≤ 8*(M*C)*height D A Y (U/(8*M)) x := by
  have hm : 0 < M := by linarith
  have hc : 0 < C := by linarith
  rw [mul_comm (8*(M*C)),← div_le_iff₀ (by positivity : 0 < 8*(M*C))]
  have hp : U/(8*(M*C)) ≤ U/(8*M) := by
    exact div_le_div_of_nonneg_left hU (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hC hm.le])
  apply le_height D hp
  intro y h
  rcases h with h|h
  · exact hp.trans (le_of_not_ge (mt (hpad y) h))
  rw [div_le_iff₀ (by positivity : 0 < 8*(M*C))]
  have hh : C * pdist D x y ≤ (8*M)*(C * pdist D x y) :=
    le_mul_of_one_le_left (mul_nonneg hc.le (pdist_nn _ _ _)) (by linarith)
  linarith [hy y h]

end KiwiLean.R412.Perturbation
