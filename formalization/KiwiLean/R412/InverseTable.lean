import KiwiLean.R412.TrackSelection
import KiwiLean.R412.RoadLayout

/-!
# R412: actual same-course inverse locality for every grid draw

Use the projected tracks only after both points are known to
belong to this course. No assumption on which chart minimizes
the final pseudometric is needed. This is precisely the form
of (11) used by the layout theorem.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}
  {N : C.Junctions} (P : R.Tracks) (U : R.Pins) {e : E}

namespace Catalogue.Junctions

include A P U

theorem inverse_of_tracks (a : D.Compatible (N.table D))
    (hδ : Coarse.delta R.b ≤ R.Δ) : Inverse D N := by
  intro e x y hx hy hj
  obtain ⟨u,hu,hu'⟩ := near_track A D P U a hx
  obtain ⟨v,hv,hv'⟩ := near_track A D P U a hy
  obtain ⟨hi,hp⟩ := display_member D hx
  obtain ⟨hi',hp'⟩ := display_member D hy
  rw [← hp,← hp'] at hj
  have hh := A.common_local D U hi hi' hj
  have hb : (1:ℝ) ≤ R.b := T.O.one
  have h₀ : 40044+10000*(R.b:ℝ)^2 ≤ R.Δ := by
    refine le_trans ?_ hδ
    unfold Coarse.delta
    have hg : (R.b:ℝ)^2 ≤ ((R.b:ℝ)+1)^4 := (pow_le_pow_left₀
      (by positivity) (show (R.b:ℝ) ≤ R.b+1 by linarith) 2).trans
      (pow_le_pow_right₀ (by linarith) (show 2 ≤ 4 by decide))
    nlinarith
  have hd : (0:ℝ) ≤ R.D := by positivity
  have hr : 10011*(R.D:ℝ) ≤ 2*R.radius := by
    rw [R.radius_eq]
    exact (by nlinarith [mul_le_mul_of_nonneg_right h₀ hd,mul_nonneg (sq_nonneg (R.b:ℝ)) hd])
  have hs := H.coarse _ _ (hu'.trans hr) e (H.incidence.covers x e hi) (P.supported _ _ hu)
  have ht := H.coarse _ _ (hv'.trans hr) e (H.incidence.covers y e hi') (P.supported _ _ hv)
  have hc := P.speed H hu hv
  have h₁ := abs_sub_le ((R.ruler e).ρ u) ((R.ruler e).ρ x) ((R.ruler e).ρ y)
  have h₂ := abs_sub_le ((R.ruler e).ρ u) ((R.ruler e).ρ y) ((R.ruler e).ρ v)
  rw [abs_sub_comm _ ((R.ruler e).ρ x)] at h₁
  unfold Coarse.allowance at hh
  have hg := gd_tri H.connected u v y
  rw [gd_sym R.graph v y] at hg
  linarith [gd_tri H.connected x u y,mul_le_mul_of_nonneg_right h₀ hd]

end Catalogue.Junctions
end KiwiLean.R412.Routing.Scheme
