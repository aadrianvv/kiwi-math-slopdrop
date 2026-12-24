import KiwiLean.R412.InteriorEdge
import KiwiLean.R412.CollarEnds
import KiwiLean.R412.ShapeSample
import KiwiLean.R412.SuppressedExit
import KiwiLean.R412.CrossTrip

/-!
# R412: the crossing formula from the two coarse collars

Determine the actual edge chosen by every maximizing assignment,
using strict interiority of the score and zero competing sides.
Only the two coarse ruler comparisons depend on the separation of
the tags. No occurrence or noise on another lift is substituted.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers Catalogue.Choice

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  {D : C.Choice T H W σ} {Y : Temporary X E}
  {x y : X} {l : L} {c : B} (U : R.Pins)

include U

theorem Panel.Realized.forced {P : R.Panel c} {p : P.Pick} {t : ℝ}
    (h : P.Realized T H W σ x p t) (ht : R.atlas.tag x = c)
    (hl : R.atlas.graph.src l = R.atlas.tag x) (hg : R.gateEnds l)
    (hr : R.remote l x) (hr' : R.remote (R.atlas.rev l) x) :
    P.S.name p.val.1 = R.plan.long l ∧
      (P.oriented T H).toBase p.val.1 t = T.baseScore W σ x (R.plan.long l) := by
  obtain ⟨e,he,hq⟩ := P.suppressed_exit T H U W σ p.val.1 ht hl hr
  have hh := T.open_baseScore H U W σ hl hg hr hr'
  rw [← he] at hh
  have hp : (P.tree T H).point P.o P.leaf (P.values T H W σ x)
      ((P.tree T H).onEdge p.val.1 t) := ⟨_,_,h⟩
  obtain ⟨ha,hb⟩ := (P.tree T H).open_exact P.root P.spans (hq false) (hq true)
    (P.open_value T H W σ x e hh) hp
  rw [ha,hb,← he]
  exact ⟨rfl,T.reverse_sample W σ (P.oriented T H) x e⟩

namespace Catalogue.Choice

theorem forced (D : C.Choice T H W σ) (K : R.Collars)
    (h : gd R.graph x y ≤ 2*R.radius) (hn : R.atlas.tag x ≠ R.atlas.tag y)
    (hp : R.atlas.path x y (.single l)) :
    C.edge (D.pick x) = R.plan.long l ∧ D.pos x = T.baseScore W σ x (R.plan.long l) := by
  obtain ⟨ha,hb⟩ := K _ _ h hn _ hp
  exact Panel.Realized.forced U (D.valid x) (D.tag x) hp.1 (H.pair_ends hn hp) ha hb

theorem Compatible.placed (A : D.Compatible Y) (K : R.Collars) : D.Placed Y := by
  refine ⟨A,fun x y h hn l hp => ?_⟩
  have hp' : R.atlas.path y x (.single (R.atlas.rev l)) :=
    ⟨(R.atlas.src_rev _).trans hp.2,(R.atlas.dst_rev _).trans hp.1⟩
  obtain ⟨hx,hx'⟩ := D.forced U K h hn hp
  obtain ⟨hy,hy'⟩ := D.forced U K (by rw [gd_sym]; exact h) hn.symm hp'
  rw [R.plan.reverse] at hy hy'
  have hu := A.member x
  have hv := A.member y
  have hu' := (A.position x).trans hx'
  have hv' := (A.position y).trans hy'
  rw [hx] at hu hu'
  rw [hy] at hv hv'
  exact ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩

end Catalogue.Choice
end KiwiLean.R412.Routing.Scheme
