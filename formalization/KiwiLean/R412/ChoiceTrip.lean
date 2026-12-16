import KiwiLean.R412.ChartTrip
import KiwiLean.R412.PanelJump
import KiwiLean.R412.CatalogueLoad

/-!
# R412: the temporary itinerary for two positions in one panel

A choice is made on its native oriented star. The compatibility
checks merely identify the base positions and the common junctions;
they make no assumption on trip costs or paths between vertices.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {T : R.Trial} {H : R.LocalTests}
  {W : Series T.D (levels (Fintype.card X)) R.M} {σ : Grid X E R.b}
  {Y : Temporary X E} {x y : X} {M : ℝ} {c : B}

namespace Panel

abbrev oriented (P : R.Panel c) (T : R.Trial) (H : R.LocalTests) :=
  P.S.channel T R.amp (P.margins T H)

structure Located (P : R.Panel c) (T : R.Trial) (H : R.LocalTests)
    (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
    (Y : Temporary X E) (x : X) (p : P.Pick) (t : ℝ) : Prop where
  mem : Y.onEdge (P.S.name p.val.1) x
  pos : Y.pos (P.S.name p.val.1) x = (P.oriented T H).toBase p.val.1 t
  nn : 0 ≤ t
  upper : t ≤ (P.tree T H).cost p.val.1
  realized : P.Realized T H W σ x p t

theorem Located.travel {P : R.Panel c} {p q : P.Pick} {t w : ℝ}
    (hx : P.Located T H W σ Y x p t) (hy : P.Located T H W σ Y y q w)
    {j : P.V → X} (hj : (P.tree T H).JoinedAt (P.oriented T H) Y j)
    (hs : ∀ f, |P.values T H W σ x f-P.values T H W σ y f| ≤ M) :
    ∃ r, Y.Trip x y r ∧ r ≤ 4*(Fintype.card P.F:ℝ)*M := by
  refine ⟨_,hj.travel (e := p.val.1) (f := q.val.1) hx.mem hy.mem hx.pos hy.pos hx.nn hx.upper
    hy.nn hy.upper,(P.tree T H).star_jump (o := P.o) (leaf := P.leaf) ?_ ?_ hs⟩
  · exact ⟨_,_,hx.realized⟩
  exact ⟨_,_,hy.realized⟩

end Panel

namespace Catalogue.Choice

structure Compatible (D : C.Choice T H W σ) (Y : Temporary X E) : Prop where
  member : ∀ x, Y.onEdge (C.edge (D.pick x)) x
  position : ∀ x, Y.pos (C.edge (D.pick x)) x = D.pos x
  joined : ∀ c, ∃ j, ((C.panel c).tree T H).JoinedAt ((C.panel c).oriented T H) Y j

variable {D : C.Choice T H W σ} (A : D.Compatible Y)

include A

theorem Compatible.located (hx : R.atlas.tag x = c) :
    ∃ p, (C.panel c).Located T H W σ Y x p (D.t x) := by
  rw [← hx,D.tag]
  exact ⟨(D.pick x).2,A.member x,A.position x,D.nn x,D.upper x,D.valid x⟩

theorem Compatible.same_tag (ht : R.atlas.tag x = R.atlas.tag y)
    (hs : ∀ (F : Type) (P : ChannelMap E F) (f : F),
      x ∈ R.support (P.name f) ∧ y ∈ R.support (P.name f) →
      |T.sample W P x σ f-T.sample W P y σ f| ≤ M) :
    ∃ r k : ℝ, Y.Trip x y r ∧ k ≤ R.b ∧ r ≤ 4*k*M := by
  let c := R.atlas.tag y
  let P := C.panel c
  obtain ⟨p,hp⟩ := A.located ht
  obtain ⟨q,hq⟩ := A.located (x := y) rfl
  obtain ⟨j,hj⟩ := A.joined c
  have hh (f : P.F) : |P.values T H W σ x f - P.values T H W σ y f| ≤ M :=
    hs _ (P.oriented T H) f ⟨H.incidence.covers x _ (P.S.active x ht f),
      H.incidence.covers y _ (P.S.active y rfl f)⟩
  obtain ⟨r,hr,hu⟩ := hp.travel hq hj hh
  exact ⟨r,Fintype.card P.F,hr,(Nat.cast_le.mpr P.edge_count).trans H.edge_count,hu⟩

theorem Compatible.at_active {a : C.Test} (hx : D.active a x) :
    Y.onEdge (C.edge a.1) x ∧ Y.pos (C.edge a.1) x = D.pos x := by
  unfold active at hx
  rw [← hx]
  exact ⟨A.member x,A.position x⟩

end Catalogue.Choice
end KiwiLean.R412.Routing.Scheme
