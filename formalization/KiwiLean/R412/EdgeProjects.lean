import KiwiLean.R412.AtlasBall

/-!
# R412: the signed budget needs only individual edge interpolations

On a label entirely in a support use the actual projected positions;
on any other label all supported positions coincide. This constructs
the per-label projection field, with no supplied label lift.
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
  {x y z : X} {l k : L} {e : E}
  (P : R.Tracks) (H : R.LocalTests) (U : R.Pins) (K : R.Collars)
  {Y : Type*} [MetricSpace Y] {F : Interpolation R.graph Y} {t : X → ℝ} {point : ℝ → Y}

include P H U K in
theorem Tracks.projects (ht : ∀ a b, (R.ruler e).tied a b → t a = t b)
    (hpass : ∀ a ∈ R.support e, ∀ b ∈ R.support e, R.graph.Adj a b →
      ∀ q ∈ Set.Ioc (t a) (t b), point q ∈ F.arc a b) :
    F.Projects R.sheet.labels (R.support e) t point := by
  intro i _
  by_cases hs : ∀ x ∈ R.sheet.labels.points i, x ∈ R.support e
  · exact ⟨t,fun _ _ => rfl,fun x hx y hy => hpass x (hs _ hx) y (hs _ hy)⟩
  push Not at hs
  obtain ⟨z,hz,hz'⟩ := hs
  suffices hh : ∃ c : ℝ, ∀ x ∈ R.sheet.labels.points i ∩ R.support e, c = t x by
    obtain ⟨c,hc⟩ := hh
    exact ⟨fun _ => c,hc,fun _ _ _ _ _ _ h => (h.1.not_ge h.2).elim⟩
  rcases (R.sheet.labels.points i ∩ R.support e).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,fun _ hx => (notMem_empty _ (h ▸ hx)).elim⟩
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  refine ⟨t x,?_⟩
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  exact P.fixed_projection H U K t ht hx' hy' hz' (H.in_label hx hz) (H.in_label hy hz)

end KiwiLean.R412.Routing.Scheme
