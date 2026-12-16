import KiwiLean.R412.CatalogueBand
import KiwiLean.R412.NeighborBins

/-!
# R412: the simultaneous estimate for chosen assignments

Move the chart positions to a common base orientation after the
draw. This costs a factor of three but allows arbitrary reversals
and translations, and still gives exactly the relation needed to
order the ancestor tickets. Choices in a tie remain unrestricted.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Bump Perturbation Tuples SplitTree

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  (D : C.Choice T H W σ)

namespace Choice

def test (a : C.Test) (_ : Unit) (x y : X) :=
  D.active a x ∧ D.active a y ∧
  cell (C.radius a) (D.pos x) = cell (C.radius a) (D.pos y)

theorem assignment {a : C.Test} {x : X} (hx : D.active a x) :
    let Z := C.jobs T H a
    R.atlas.tag x = Z.c ∧ Z.Q.assigned Z.o Z.leaf Z.g Z.a Z.b (Z.scores W x σ) {D.t x} := by
  unfold active at hx
  let Z := C.job T H (D.pick x)
  have hh : Z.Q.assigned Z.o Z.leaf Z.g Z.a Z.b (Z.scores W x σ) {D.t x} :=
    Panel.Realized.assigned T H W σ x (D.valid x)
  have hu : R.atlas.tag x = Z.c := D.tag x
  unfold jobs
  rw [← hx]
  exact ⟨hu,hh⟩

theorem same_local {a : C.Test} {x y : X} (hx : D.active a x) (hy : D.active a y)
    (ht : cell (C.radius a) (D.t x) = cell (C.radius a) (D.t y)) :
    (C.jobs T H a).relation W (C.radius a) σ x y := by
  let Z := C.jobs T H a
  obtain ⟨h₁,h₂⟩ := D.assignment hx
  obtain ⟨h₃,h₄⟩ := D.assignment hy
  have hu := Z.Q.assigned_prediction Z.o Z.leaf Z.g Z.a Z.b Z.sep h₂
  have hv := Z.Q.assigned_prediction Z.o Z.leaf Z.g Z.a Z.b Z.sep h₄
  rw [← Set.mem_singleton_iff.mp hu,← Set.mem_singleton_iff.mp hv] at ht
  obtain ⟨sx,px,tx,ex,_⟩ := h₂
  obtain ⟨sy,py,ty,ey,_⟩ := h₄
  exact ⟨⟨h₁,sx,px,tx,ex,Set.mem_univ _⟩,⟨h₃,sy,py,ty,ey,Set.mem_univ _⟩,ht⟩

theorem test_width {a : C.Test} {x y : X} (ht : D.test a () x y) :
    D.active a y ∧ |D.t x-D.t y| ≤ C.radius a := by
  rw [← D.change ht.1 ht.2.1]
  exact ⟨ht.2.1,slot_width (zero_lt_one.trans_le (C.radius_one a)) (D.pos y)
    (D.pos x) ht.2.2 (D.pos y) rfl⟩

theorem successful [Fintype B] (h : ¬ T.crowded W (C.jobs T H) C.radius σ) :
    ¬overload (fun a => observed R.sheet.labels labelVertex T.D (C.radius a))
      D.test (3*R.threshold (Fintype.card C.Test)) () := by
  rintro ⟨a,x,hx⟩
  let w := observed R.sheet.labels labelVertex T.D (C.radius a)
  let Y := (C.jobs T H a).relation (m := gridSize (Fintype.card X)) W (C.radius a)
  have hw (u : X) : 0 ≤ w u := observed_nn _ _ _ _ _
  have hh (u : X) : bucket w Y σ u < R.threshold (Fintype.card C.Test) :=
    lt_of_not_ge (fun h₀ => h ⟨a,u,h₀⟩)
  let L : Unit → X → X → Prop := fun _ => Y σ
  have hs : 0 ≤ R.threshold (Fintype.card C.Test) :=
    (bucket_nonneg _ _ hw σ x).trans (hh x).le
  exact hx.not_gt (three_bins w L (D.test a) D.t (D.active a) hs hw hh
    (zero_lt_one.trans_le (C.radius_one a))
    (fun _ _ => D.same_local) (fun _ _ => D.test_width) x)

end Choice
end KiwiLean.R412.Routing.Scheme.Catalogue
