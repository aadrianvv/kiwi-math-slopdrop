import KiwiLean.R412.CommonDeletion

/-!
# R412: the localized bumps (L10)

Take the common retained heights and taper against the two walls.
Distances to the complement are capped at the full height s θ, which
does not affect the minimum. The formulas give zero outside either
cell and include level zero without an exceptional branch.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Patch
open Threshold

variable {X Y I : Type*} [Fintype X] (P : Patch X Y) (A : Family I X) (z : X)
  {θ s B K u : ℝ} {x y : X} {j : Y}

def taper (H : ℝ) (x : X) :=
  min (wall P.previous P.carrierᶜ H x) (wall P.profile P.regionᶜ H x)

def value (θ B s : ℝ) (j : Y) (x : X) :=
  min (P.height A z θ B s j x) (P.taper (s*θ) x)

theorem taper_lip (H : ℝ) (x y : X) : |P.taper H x - P.taper H y| ≤
    max (pdist P.previous x y) (pdist P.profile x y) :=
  (abs_min_sub_min_le_max ..).trans (max_le_max (wall_lip _ _ _ _ _) (wall_lip _ _ _ _ _))

theorem value_lip (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (x y : X) :
    |P.value A z θ B s j x - P.value A z θ B s j y| ≤
      max (s * pdist P.metric x y) (max (pdist P.previous x y) (pdist P.profile x y)) :=
  (abs_min_sub_min_le_max ..).trans
    (max_le_max (P.height_lip A z hθ hs B j x y) (P.taper_lip _ x y))

theorem graph_step (hθ : 0 ≤ θ) (hs : 0 < s) (B : ℝ) (j : Y)
    (hd : pdist P.metric x y ≤ 1/s) (hp : pdist P.previous x y ≤ 1)
    (hq : pdist P.profile x y ≤ 1) :
    |P.value A z θ B s j x - P.value A z θ B s j y| ≤ 1 :=
  (P.value_lip A z hθ hs.le B j x y).trans
    (max_le ((le_div_iff₀' hs).mp hd) (max_le hp hq))

theorem value_nn (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (x : X) :
    0 ≤ P.value A z θ B s j x :=
  le_min (P.height_range A z hθ hs B j x).1
    (le_min (wall_nn (mul_nonneg hs hθ)) (wall_nn (mul_nonneg hs hθ)))

theorem taper_outside {H : ℝ} (hh : 0 ≤ H) (hx : x ∉ P.inside) : P.taper H x = 0 := by
  apply le_antisymm _ (le_min (wall_nn hh) (wall_nn hh))
  by_cases h : x ∈ P.carrier
  · have hg : x ∉ P.region := fun h' => hx (mem_inter.mpr ⟨h,h'⟩)
    exact (min_le_right _ _).trans (wall_zero hh (mem_compl.mpr hg)).le
  · exact (min_le_left _ _).trans (wall_zero hh (mem_compl.mpr h)).le

theorem zero_outside (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (hx : x ∉ P.inside) :
    P.value A z θ B s j x = 0 :=
  le_antisymm ((min_le_right _ _).trans (P.taper_outside (mul_nonneg hs hθ) hx).le)
    (P.value_nn A z hθ hs B j x)

theorem value_zero (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ)
    (h : P.color x ≠ j ∨ x ∈ P.blocked) : P.value A z θ B s j x = 0 := by
  by_cases hx : x ∈ P.inside
  · apply le_antisymm _ (P.value_nn A z hθ hs _ _ _)
    apply (min_le_left _ _).trans
    rw [height,P.raw_zero hθ hx h,P.keep_zero A z hθ B s]
  · exact P.zero_outside A z hθ hs B j hx

theorem value_positive (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hv : 0 < P.value A z θ B s j x) :
    x ∈ P.inside ∧ P.color x = j ∧ x ∉ P.blocked := by
  refine ⟨Classical.byContradiction fun hx => hv.ne' (P.zero_outside A z hθ hs _ _ hx),?_⟩
  by_contra! h
  exact hv.ne' (P.value_zero A z hθ hs B
    (or_iff_not_imp_left.mpr fun hn => h (not_not.mp hn)))

theorem value_large (hθ : 0 < θ) (hk : 0 < K) (hs : 0 ≤ s) (hp : P.paid A K)
    (hx : P.raw θ j x = θ) (hu : u ≤ 24*s*θ/25)
    (hc : ∀ y, y ∉ P.carrier → u ≤ pdist P.previous x y)
    (hq : ∀ y, y ∉ P.region → u ≤ pdist P.profile x y) :
    u ≤ P.value A z θ (100*K/θ) s j x := by
  have hh : u ≤ s*θ := by linarith [mul_nonneg hs hθ.le]
  exact le_min (hu.trans (P.height_full A z hθ hk hs hp hx))
    (le_min (le_wall hh fun y hy => hc y (mem_compl.mp hy))
      (le_wall hh fun y hy => hq y (mem_compl.mp hy)))

end KiwiLean.R412.Bump.Patch
