import KiwiLean.R412.TaperedBumps
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# R412: the bump priority argument and the retained interval

If both taper metrics have diameter strictly less than R, a bump
jump of R starts at a nontapered height. This gives (L14) and a
marked subinterval mapping exactly onto the final jump. The upper
endpoint can be tapered, so the intermediate value step is needed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Patch
open Threshold

variable {X Y I : Type*} [Fintype X] (P : Patch X Y) (A : Family I X) (z : X)
  {θ s B R : ℝ} {x y : X} {j : Y} {i : I}

omit [Fintype X] in
theorem keep_continuous (hθ : 0 ≤ θ) (hs : 0 < s) (B : ℝ) :
    Continuous (P.keep A z θ B s) := by
  apply Metric.continuous_iff.mpr
  intro b ε he
  refine ⟨ε/s,by positivity,fun a h => ?_⟩
  rw [Real.dist_eq]
  rw [Real.dist_eq] at h
  exact (P.keep_lip A z hθ hs.le B _ _).trans_lt ((lt_div_iff₀' hs).mp h)

structure Jump (θ B s R : ℝ) (i : I) (j : Y) (x y : X) : Prop where
  src : x ∈ A.points i
  dst : y ∈ A.points i
  earlier : pdist P.previous x y < R
  secondary : pdist P.profile x y < R
  jump : R ≤ P.value A z θ B s j y - P.value A z θ B s j x

namespace Jump

variable {P A z} (J : P.Jump A z θ B s R i j x y)
include J

theorem upper_pos (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hR : 0 < R) : 0 < P.value A z θ B s j y := by
  linarith [J.jump,P.value_nn A z hθ hs B j x]

theorem lower_unclipped :
    P.value A z θ B s j x < P.taper (s*θ) x := by
  have ht := (abs_le.mp (P.taper_lip (s*θ) x y)).1
  have he := max_lt J.earlier J.secondary
  have hb : P.value A z θ B s j y ≤ P.taper (s*θ) y := min_le_right _ _
  linarith [J.jump]

theorem lower_eq : P.value A z θ B s j x = P.height A z θ B s j x :=
  (min_choice _ _).resolve_right (ne_of_lt J.lower_unclipped)

theorem inside (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hR : 0 < R) :
    x ∈ P.inside ∧ y ∈ P.inside := by
  refine ⟨?_,(P.value_positive A z hθ hs (J.upper_pos hθ hs hR)).1⟩
  by_contra hn
  exact ((P.value_nn A z hθ hs B j x).trans_lt J.lower_unclipped).ne'
    (P.taper_outside (mul_nonneg hs hθ) hn)

theorem height_jump : R ≤ P.height A z θ B s j y - P.height A z θ B s j x := by
  rw [← J.lower_eq]
  exact J.jump.trans (sub_le_sub (min_le_left _ _) le_rfl)

theorem distance (hθ : 0 ≤ θ) (hs : 0 < s) : R / s ≤ pdist P.metric x y := by
  apply (div_le_iff₀' hs).mpr
  rw [pdist_sym]
  exact J.height_jump.trans ((le_abs_self _).trans (P.height_lip A z hθ hs.le B j y x))

theorem retained_interval (hθ : 0 ≤ θ) (hs : 0 < s) (hR : 0 < R) :
    ∃ r : ℝ, (P.marks A z θ).lo i ≤ P.raw θ j x ∧ P.raw θ j x ≤ r ∧
      r ≤ (P.marks A z θ).hi i ∧ P.keep A z θ B s r = P.value A z θ B s j y := by
  have he : P.raw θ j x < P.raw θ j y := by
    apply lt_of_not_ge
    intro hn
    have hu : P.height A z θ B s j y ≤ P.height A z θ B s j x :=
      P.keep_mono A z hθ hs.le B hn
    linarith [J.height_jump]
  obtain ⟨hx,hy⟩ := J.inside hθ hs.le hR
  obtain ⟨hl,hu⟩ := P.mark_covers z hθ (F := P.sample A i) inter_subset_right
    (mem_inter.mpr ⟨J.src,hx⟩) (mem_inter.mpr ⟨J.dst,hy⟩) he
  have hb : P.height A z θ B s j x ≤ P.value A z θ B s j y := by
    rw [← J.lower_eq]
    linarith [J.jump]
  obtain ⟨r,⟨hr,hr'⟩,hr''⟩ := intermediate_value_Icc he.le
    (P.keep_continuous A z hθ hs B).continuousOn
    (show P.value A z θ B s j y ∈ Set.Icc (P.height A z θ B s j x)
      (P.height A z θ B s j y) from ⟨hb,min_le_left _ _⟩)
  exact ⟨r,hl,hr,hr'.trans hu,hr''⟩

end Jump

end KiwiLean.R412.Bump.Patch
