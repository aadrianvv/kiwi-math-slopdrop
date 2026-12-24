import KiwiLean.R412.HairInterpolation
import KiwiLean.R412.NoAuxiliaryCollar

/-!
# R412: the owners of the old vertices and the new stub tips

Pick each owner before folding, by taking a genuine partial
original graph-edge interpolation. A stub tip has a preimage on
the discarded short interval itself. Its representative therefore
belongs to that short component, not to an arbitrary nearby edge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {h i : ℕ} {S : Finset E} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {R : H.Readout O p F D}

theorem Bent.vertex [Fintype E] {p' : V → Z} (C : H.Bent O S h T p')
    (A : H.Intrinsic O p) (hc : H.Whole) (v : V) :
    C.send (p v) = p' v := by
  obtain ⟨e,_,_,_⟩ := O.cover (p v)
  have : Nonempty E := ⟨e⟩
  obtain ⟨a,ha|ha⟩ := hc.incident v
  · rw [← ha,← A.start,C.agree a 0 ⟨le_rfl,A.nn a⟩]
    exact (C.clock a).tip A (.inl ⟨rfl,rfl⟩)
  rw [← ha,← A.finish,C.agree a _ ⟨A.nn a,le_rfl⟩]
  exact (C.clock a).tip A (.inr ⟨rfl,rfl⟩)

theorem Bent.attach {p' : V → Z} (C : H.Bent O S h T p') (F : Interpolation G Y)
    {t : Y} {v : Z} (hv : C.send t = v) :
    ∃ W : Attachment (C.push F) v, dist (F.send W.owner) t ≤ 1 := by
  obtain ⟨U⟩ := Attachment.exists_path F t
  refine ⟨⟨U.owner,fun s => C.send (U.path s),?_,?_,?_⟩,U.close⟩
  · simpa only [one_mul,Function.comp_def] using C.lip.comp U.speed
  · exact congrArg C.send U.start
  exact (congrArg C.send U.finish).trans hv

namespace Prepared

variable [Fintype E] (U : H.Prepared O F D h i S T z B)

include U in
theorem owner (A : H.Intrinsic O p) (hc : H.Whole) (v : V ⊕ ↥(H.deleted O.length S)) :
    ∃ W : Attachment (B.push F) (z v),
      Spread.Touches H O p F S (H.home (H.deleted O.length S) v) W.owner := by
  rcases v with v|⟨a,ha⟩
  · obtain ⟨W,hw⟩ := B.attach F (B.vertex A hc v)
    exact ⟨W,.inl hw⟩
  have he := U.intrinsic.finish a
  rw [H.stub_leaf _ ha] at he
  obtain ⟨s,hs,hs'⟩ := (B.clock a).reaches A ⟨U.intrinsic.nn a,le_rfl⟩
  obtain ⟨W,hw⟩ := B.attach F ((B.agree a _ hs).trans (hs'.trans he))
  exact ⟨W,.inr ⟨a,(mem_sdiff.mp ha).1,.inl rfl,s,hs,hw⟩⟩

end Prepared
end Diagram
end KiwiLean.R412.Routing
