import KiwiLean.R412.ProjectionAxis
import KiwiLean.R412.ProjectedLoad
import KiwiLean.R412.ClockScales

/-!
# R412: the directional LP witness at each scale

The clipped clock and its signed profiles give the actual chain
used by the two greedy nets. This includes order inequalities
with distinguished endpoints, the exact separate edge jump, and
the oscillation inequalities for labels clipped to the support.
No comparison of a single directional distance to the base clock
is needed.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive.ProjectionAxis
open Threshold

variable {X I Y : Type*} {D s c : ℝ} (A : ProjectionAxis X D) {n : ℕ}

@[instance_reducible] def metric (hs : 0 < s) : PseudoMetricSpace X where
  dist x y := scaled s |A.t x-A.t y|
  dist_self x := by simp [scaled]
  dist_comm x y := by rw [abs_sub_comm]
  dist_triangle x y z := scaled_triangle hs (abs_nonneg _) (abs_nonneg _) (abs_sub_le ..)

theorem ordered_metric (hs : 0 < s) {x y z : X} (hl : A.before x y) (hr : A.before y z) :
    max (pdist (A.metric hs) x y) (pdist (A.metric hs) y z) ≤ pdist (A.metric hs) x z := by
  have hh (u v : X) (h : A.t u ≤ A.t v) :
      pdist (A.metric hs) u v = min 1 ((A.t v-A.t u)/s) := by
    change scaled s |A.t u-A.t v| = _
    rw [scaled,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  have h := A.before_le hl
  have h' := A.before_le hr
  rw [hh _ _ h,hh _ _ h',hh _ _ (h.trans h')]
  exact max_le (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hs.le))
    (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hs.le))

theorem zero_metric (hs : 0 < s) {x y : X} (h : A.t x = A.t y) :
    pdist (A.metric hs) x y = 0 := by
  change scaled s |A.t x-A.t y| = _
  simp [scaled,h]

theorem metric_edge (hs : 0 < s) {x y : X} (h : |A.t x-A.t y| ≤ 1) :
    pdist (A.metric hs) x y ≤ 1/s :=
  (min_le_right ..).trans (div_le_div_of_nonneg_right h hs.le)

namespace Sites

variable {A} (C : A.Sites n)

def raw (hs : 0 < s) (hc : 1 ≤ c) : RawNet X (Fin (n+1)) where
  value j x := signed s (A.t (C.atSite j)) (A.t x)
  left := A.left
  right := A.right
  norm := c
  norm_ge := hc
  lo _ _ := signed_mono hs _ (A.before_le (.inl rfl))
  hi _ _ := signed_mono hs _ (A.before_le (.inr (.inl rfl)))

def chain (hs : 0 < s) (hc : 1 ≤ c) : Chain X n D where
  raw := C.raw hs hc
  ρ := A.ρ
  site := C.atSite
  metric := A.metric hs
  unit_pos := A.hd
  first := C.first
  last := C.last
  origin := A.start
  bounds := A.limits
  steps := C.steps
  gaps := C.gaps
  ordered _ _ _ hl hr := A.ordered_metric hs (.inr (.inr hl)) (.inr (.inr hr))
  signed_left _ _ h := signed_left hs (A.ordered _ _ h)
  signed_right _ _ h := signed_right hs (A.ordered _ _ h)
  increasing _ _ _ h := signed_mono hs _ (A.ordered _ _ h)

theorem signs (hs : 0 < s) (hc : 1 ≤ c) : (C.chain hs hc).Signs := by
  constructor
  · intro y
    change signed s (A.t (C.atSite 0)) (A.t y) = scaled s |A.t A.left - A.t y|
    rw [C.first]
    exact signed_right hs (A.before_le (.inl rfl))
  · intro y
    change signed s (A.t (C.atSite (Fin.last n))) (A.t y) = -scaled s |A.t A.right - A.t y|
    rw [C.last]
    exact signed_left hs (A.before_le (.inr (.inl rfl)))
  · intro j x y
    exact signed_jump hs _ _ _

theorem jump (hs : 0 < s) (hc : 1 ≤ c) {x y : X} (h : |A.t x-A.t y| ≤ 1)
    (j : Fin (n+1)) : |(C.chain hs hc).raw.value j x-(C.chain hs hc).raw.value j y| ≤ 1/s :=
  (signed_lip hs _ _ _).trans (div_le_div_of_nonneg_right h hs.le)

theorem payable [MetricSpace Y] {G : SimpleGraph X} {F : Interpolation G Y}
    {M : Family I X} {S : Finset X} {point : ℝ → Y} {K L : ℝ}
    (hs : 0 < s) (hc : 1 ≤ c) (hp : F.Projects M S A.t point)
    (hw : F.window M L) (hl : L ≤ K)
    (hj : ∀ i ∈ M.labels, Interpolation.Joined G (M.points i)) :
    (C.chain hs hc).Payable (M.onSupport S) K :=
  fun j => (hp.oscillations hs hw hj A.left (A.t (C.atSite j))).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))

end Sites
end KiwiLean.R412.Adaptive.ProjectionAxis
