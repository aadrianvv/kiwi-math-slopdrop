import KiwiLean.R412.ChoiceTrip
import KiwiLean.R412.TravelCost

/-!
# R412: the one crossing formula and the temporary jump estimates

On different tags only the common channel is compared. On equal
tags the two positions are in the same finite tree. These give
trip estimates for graph edges and nonwrapping forest labels.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Choice
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  {D : C.Choice T H W σ} {Y : Temporary X E} {x y : X} {M : ℝ}

def Reads (T : R.Trial) (W : Series T.D (levels (Fintype.card X)) R.M)
    (σ : Grid X E R.b) (Y : Temporary X E) (x : X) (e : E) :=
  Y.onEdge e x ∧ Y.pos e x = T.sample W (ChannelMap.identity E) x σ e

structure Placed (D : C.Choice T H W σ) (Y : Temporary X E) : Prop
    extends D.Compatible Y where
  crossing : ∀ x y, gd R.graph x y ≤ 2*R.radius → R.atlas.tag x ≠ R.atlas.tag y →
    ∀ l, R.atlas.path x y (.single l) →
      Reads T W σ Y x (R.plan.long l) ∧ Reads T W σ Y y (R.plan.long l)

variable (A : D.Placed Y)

include A

theorem Placed.pair (h : gd R.graph x y ≤ 2*R.radius)
    (hs : ∀ (F : Type) (P : ChannelMap E F) (f : F),
      x ∈ R.support (P.name f) ∧ y ∈ R.support (P.name f) →
      |T.sample W P x σ f-T.sample W P y σ f| ≤ M) :
    ∃ r k : ℝ, Y.Trip x y r ∧ k ≤ R.b ∧ r ≤ 4*k*M := by
  by_cases ht : R.atlas.tag x = R.atlas.tag y
  · exact A.same_tag ht hs
  obtain ⟨l,hp,_⟩ := (H.near _ _ h).resolve_left ht
  obtain ⟨⟨hx,px⟩,⟨hy,py⟩⟩ := A.crossing x y h ht l hp
  have hh := hs E (ChannelMap.identity E) (R.plan.long l) ⟨H.incidence.covers x _
    (.inr ⟨l,mem_filter.mpr ⟨mem_univ _,hp.1⟩,rfl⟩),
    H.incidence.covers y _ (.inr ⟨R.atlas.rev l,mem_filter.mpr ⟨mem_univ _,
      (R.atlas.src_rev l).trans hp.2⟩,R.plan.reverse l⟩)⟩
  refine ⟨_,1,.segment (R.plan.long l) hx hy (.stay y),?_,?_⟩
  · exact_mod_cast (show 1 ≤ R.b by have := H.allowance; unfold StarPlan.allowance at this; omega)
  rw [px,py,add_zero]
  have hm := (abs_nonneg _).trans hh
  linarith

theorem Placed.edge (h : R.graph.Adj x y) :
    ∃ r, Y.Trip x y r ∧ r ≤ R.U := by
  obtain ⟨r,k,hr,hk,hu⟩ := A.pair (H.edge_near h) (M := R.amp*(2*R.T₀)+R.lip)
    (fun _ P _ => T.sample_step H W σ P h)
  exact ⟨r,hr,hu.trans (H.edge_cost hk)⟩

theorem Placed.clean {i : J×I×X}
    (hi : i ∈ R.sheet.labels.labels) (h : ¬ (T.profileChart H).wraps T.C i)
    (hx : x ∈ R.sheet.labels.points i) (hy : y ∈ R.sheet.labels.points i) :
    ∃ r, Y.Trip x y r ∧ r ≤ R.L/2 * size T.D (R.sheet.labels.points i) := by
  obtain ⟨r,k,hr,hk,hu⟩ := A.pair (H.in_label hx hy)
    (M := (2*R.amp*R.T₀*R.loss + R.lip)*size T.D (R.sheet.labels.points i))
    (fun _ P _ => T.sample_clean H W σ P hi h hx hy)
  exact ⟨r,hr,hu.trans (label_cost (R := R) hk (zero_le_one.trans (one_le_size ..)))⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Choice
