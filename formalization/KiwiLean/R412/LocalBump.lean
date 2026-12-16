import KiwiLean.R412.TaperedBumps

/-!
# R412: the two cases in local separation (L11)

A nearby suppressed point forces a large profile distance. Otherwise
the selected padded color reaches full clearance and the other point
is either outside the patch or has a different color. No comparison
of a particular lift against a small base distance is used.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Patch
open Threshold

variable {X Y I : Type*} [Fintype X] (P : Patch X Y) (A : Family I X) (z : X)
  {θ s K α u v : ℝ} {x y : X}

theorem local_separation (hθ : 0 < θ) (hk : 0 < K) (hs : 0 ≤ s)
    (hu : u ≤ 24*s*θ/25) (ht : θ ≤ α/4) (hv : u ≤ v) (hv' : 0 < v)
    (hp : P.paid A K)
    (hc : ∀ w, w ∉ P.carrier → u ≤ pdist P.previous x w)
    (hq : ∀ w, w ∉ P.region → u ≤ pdist P.profile x w)
    (hdiam : ∀ w ∈ P.inside, pdist P.profile x w < v)
    (hpad : ∀ w ∈ P.inside, pdist P.metric x w ≤ θ → P.color w = P.color x)
    (hcell : ∀ w ∈ P.inside, P.color w = P.color x → pdist P.metric x w < α)
    (hblock : ∀ w ∈ P.inside, w ∈ P.blocked → α/2 ≤ pdist P.metric w y →
      4*v ≤ pdist P.profile w y)
    (hfar : α ≤ pdist P.metric x y) :
    let f := P.value A z θ (100*K/θ) s (P.color x)
    u ≤ max (pdist P.profile x y) |f x - f y| := by
  intro f
  rcases le_or_gt u (pdist P.profile x y) with hh|hh
  · exact hh.trans (le_max_left ..)
  have he : P.raw θ (P.color x) x = θ := by
    refine wall_full fun w hw => ?_
    obtain ⟨hw,hf⟩ := mem_filter.mp hw
    by_contra! h
    rcases hf with he|he
    · exact he (hpad w hw h.le)
    have hwy : α/2 ≤ pdist P.metric w y := by linarith [pdist_tri P.metric x w y]
    have h1 := hblock w hw he hwy
    have h2 := pdist_tri P.profile w x y
    rw [pdist_sym P.profile w x] at h2
    linarith [hdiam w hw]
  have hy : f y = 0 := by
    by_cases h : y ∈ P.inside
    · have hne : P.color y ≠ P.color x := fun hy => hfar.not_gt (hcell y h hy)
      exact P.value_zero A z hθ.le hs _ (Or.inl hne)
    · exact P.zero_outside A z hθ.le hs _ _ h
  apply le_trans _ (le_max_right ..)
  rw [hy,sub_zero]
  exact (P.value_large A z hθ hk hs hp he hu hc hq).trans (le_abs_self _)

end KiwiLean.R412.Bump.Patch
