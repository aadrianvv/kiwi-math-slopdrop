import KiwiLean.R412.AxisRows

/-!
# R412: the projected axis satisfies every signed row

The paired jumps and forced zeros are geometric premises on the
lift. The oscillation payment is obtained from unit-window load,
not assumed separately. Only the coarse ruler is used in the LP.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive.ProjectionAxis.Sites
open Threshold

variable {X I Y : Type*} {n : ℕ} {D c s K L : ℝ} {A : ProjectionAxis X D}
  (C : A.Sites n) {P : SimpleGraph X} {Z : X → X → Prop}

def ruler (P : SimpleGraph X) (Z : X → X → Prop) (hc : 1 ≤ c) : Ruler X n D where
  left := A.left
  right := A.right
  ρ := A.ρ
  site := C.atSite
  paired := P
  tied := Z
  norm := c
  norm_ge := hc
  hd := A.hd
  first := C.first
  last := C.last
  origin := A.start
  bounds := A.limits
  steps := C.steps
  gaps := C.gaps

theorem legal [MetricSpace Y] {G : SimpleGraph X} {F : Interpolation G Y}
    {M : Family I X} {S : Finset X} {point : ℝ → Y}
    (hs : 0 < s) (hc : 1 ≤ c) (hp : F.Projects M S A.t point)
    (hw : F.window M L) (hl : L ≤ K)
    (hj : ∀ i ∈ M.labels, Interpolation.Joined G (M.points i))
    (he : ∀ x y, P.Adj x y → |A.t x-A.t y| ≤ 1) (hz : ∀ x y, Z x y → A.t x = A.t y) :
    (C.ruler P Z hc).Legal (M.onSupport S) (pdist (A.metric hs))
      (fun j x => signed s (A.t (C.atSite j)) (A.t x)) s K := by
  refine ⟨⟨metric_rows (A.metric hs),fun _ _ => min_le_left ..,
    fun x y h => A.metric_edge hs (he x y h),fun x y h => A.zero_metric hs (hz x y h),
    fun _ _ _ h h' => A.ordered_metric hs h h'⟩,fun j => ?_,C.payable hs hc hp hw hl hj⟩
  exact ⟨fun _ => (signed_abs hs ..).le,fun _ h => signed_left hs (A.before_le h),
    fun _ h => signed_right hs (A.before_le h),fun _ _ => signed_jump hs ..,
    fun _ _ h => signed_mono hs _ (A.before_le h),fun x y h => C.jump hs hc (he x y h) j⟩

end KiwiLean.R412.Adaptive.ProjectionAxis.Sites
