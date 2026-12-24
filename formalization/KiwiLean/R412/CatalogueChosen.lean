import KiwiLean.R412.CatalogueLocate
import KiwiLean.R412.ActualTours

/-!
# R412: the selected coordinates are ready for routing

Use precisely the first acceptable name per vertex. A single
port-respecting triple exists by the junction geometry; the scan
need not choose that same triple. Soundness gives the simultaneous
tour and layout conclusions for the actually selected one.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1300000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [DecidableEq B] {C : R.Catalogue}

def name (p : C.Pick) := (C.panel p.1).nameQ p.2

namespace Junctions

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [Fintype B] [DecidableEq E] (N : C.Junctions)
    {T : R.Trial} (H : R.LocalTests) {s : R.Rounded} (hs : T.Explains s.report)
    {W : Series T.D (levels (Fintype.card X)) R.M} (hw : W.color = s.colors)
    {r : List C.Pick} (hr : ∀ a, a ∈ r)

include hs

lemma incident_iff (p : C.Pick) (x : X) (t : ℚ) :
    (name p).incident s.report.S N.flags x t ↔
    ((∃ e, N.onPort e x) → N.onPort (C.edge p) x ∧
      ((C.panel p.1).oriented T H).toBase p.2.val.1 t = R.amp*T.Bscore (C.edge p) x) := by
  have he : (name p).global s.report.S t =
      s.report.S.amp*s.report.S.score (C.edge p) x ↔
      ((C.panel p.1).oriented T H).toBase p.2.val.1 t = R.amp*T.Bscore (C.edge p) x := by
    rw [← hs.global_eq _ _ H,← hs.reads.amp,← hs.reads.score]
    exact_mod_cast Iff.rfl
  simp only [Perturbation.Exact.Name.incident,N.flags_iff]
  exact imp_congr Iff.rfl (and_congr Iff.rfl he)

include H hw hr

lemma locate_exists (ha : ∃ u, R.aux u) (x : X) :
    ∃ a t, s.locate N.flags name x r = some (a,t) := by
  obtain ⟨p,t,hg,_,_,hp,hq⟩ := N.choose_one T H W s.grid ha x
  obtain ⟨y,hy,rfl⟩ := hs.classify_complete _ _ H hw x hg hp
  exact s.locate_complete N.flags name x (hr p) ((s.candidate_iff ..).mpr
    ⟨hy,(N.incident_iff H hs p x y).mpr hq⟩)

theorem chosen (ha : ∃ u, R.aux u) :
    ∃ D : C.Choice T H W s.grid, N.Respects T H W s.grid D ∧
      ∀ x, ∃ t, s.locate N.flags name x r = some (D.pick x,t) ∧ (t:ℝ) = D.t x := by
  choose p t h using N.locate_exists H hs hw hr ha
  have hp (x : X) := (s.candidate_iff ..).mp (s.locate_sound _ _ _ (h x))
  have hg (x : X) := hs.classify_sound (C.panel (p x).1) (p x).2 H hw x (hp x).1
  let D : C.Choice T H W s.grid :=
    ⟨p,fun x => (hg x).1,fun x => t x,fun x => (hg x).2.1,fun x => (hg x).2.2.1,
      fun x => (hg x).2.2.2⟩
  exact ⟨D,fun x => (N.incident_iff H hs _ _ _).mp (hp x).2,fun x => ⟨_,h x,rfl⟩⟩

theorem chosen_ready (ht : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (ha : ∃ u, R.aux u) (h : ¬T.crowded W (C.jobs T H) C.radius s.grid) :
    ∃ D : C.Choice T H W s.grid, N.Ready D ∧
      ∀ x, ∃ t, s.locate N.flags name x r = some (D.pick x,t) ∧ (t:ℝ) = D.t x := by
  obtain ⟨D,hD,hh⟩ := N.chosen H hs hw hr ha
  have hp := (N.compatible D hD).placed U K
  exact ⟨D,⟨hD,hp,hp.tours ht h⟩,hh⟩

#print axioms chosen_ready
end Junctions
end KiwiLean.R412.Routing.Scheme.Catalogue
