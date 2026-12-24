import KiwiLean.R412.CatalogueRound
import KiwiLean.R412.RationalPositions
import KiwiLean.R412.RationalOnEdge
import KiwiLean.R412.CataloguePorts
import KiwiLean.R412.JunctionChoice

/-!
# R412: the exact real meaning of each arithmetic candidate

Pass to an accepted record of a trial, keeping both its coloring
and grid. The maximizing triple scan realizes every admissible
position exactly. In particular a geometric witness cannot hide
an irrational output coordinate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 900000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] {c : B} (P : R.Panel c) (a : P.Pick)
    {T : R.Trial} (H : R.LocalTests) {s : R.Rounded} (hs : T.Explains s.report)
    {W : Series T.D (levels (Fintype.card X)) R.M} (hw : W.color = s.colors) (x : X)

namespace Trial.Explains

include hs

omit [DecidableEq E] in
lemma global_eq (t : ℚ) :
    ((P.nameQ a).global s.report.S t:ℝ) = (P.oriented T H).toBase a.val.1 t := by
  have he : ((P.nameQ a).sign a.val.1:ℝ) = (P.oriented T H).direction a.val.1 :=
    (hs.reads.channels P a H).sign a.val.1
  change (((P.nameQ a).sign a.val.1*(t - (P.nameQ a).shift s.report.S a.val.1):ℚ):ℝ) = _
  rw [Rat.cast_mul,Rat.cast_sub,he,hs.reads.shift P a H]
  rfl

include hw

lemma reads_values (e : P.F) :
    (((P.nameQ a).channels s.report.S).scores s.report.d s.colors x s.grid e:ℝ) =
      P.values T H W s.grid x e := by
  rw [← hw]
  exact Channels.Models.scores_eq W (hs.reads.channels P a H) hs.metric _ _ _

theorem classify_sound {t : ℚ}
    (ht : (P.nameQ a).classify s.report.S s.report.d s.colors s.grid x = some t) :
    R.atlas.tag x = c ∧ 0 ≤ (t:ℝ) ∧ (t:ℝ) ≤ (P.tree T H).cost a.val.1 ∧
      P.Realized T H W s.grid x a t := by
  obtain ⟨hg,hq,rfl⟩ := (classify_iff _ _ _ _ _ _ _).mp ht
  exact ⟨decide_eq_true_iff.mp hg,(hs.reads.cuts P a H).on_edge P.o P.leaf a.val.1
    a.val.2.1 a.val.2.2 (hs.reads_values P a H hw x) hq⟩

theorem classify_complete {t : ℝ} (hg : R.atlas.tag x = c)
    (ht : P.Realized T H W s.grid x a t) :
    ∃ r : ℚ, (P.nameQ a).classify s.report.S s.report.d s.colors s.grid x = some r ∧
      (r:ℝ) = t := by
  obtain ⟨_,h⟩ := ht
  obtain ⟨hq,he⟩ := (hs.reads.cuts P a H).recovered P.o P.leaf a.val.1 a.val.2.1
    a.val.2.2 (hs.reads_values P a H hw x) h
  exact ⟨_,(classify_iff _ _ _ _ _ _ _).mpr ⟨decide_eq_true_iff.mpr hg,hq,rfl⟩,he⟩

#print axioms classify_sound
#print axioms classify_complete
end Trial.Explains
end KiwiLean.R412.Routing.Scheme
