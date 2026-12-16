import KiwiLean.R412.TileIntersections

/-!
# R412: the intrinsic tripartition with no metric change

All three pieces of each selected interval use the same
orientation. The original course measurements and the
interpolation survive unchanged, on the very same space.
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

variable {I U N : Type*}

namespace Diagram.Incisions

variable {S : Finset E} {O : Host Y E} {H : Diagram V E} {p : V → Y}
  (C : Incisions O.length S)

def point (p : V → Y) : Tripling.Cluster V (Long S) → Y :=
  Sum.elim p fun a => O.atPos a.1.val (if a.2 then C.snd a.1 else C.fst a.1)

theorem start (A : H.Intrinsic O p) (j : Cells S) :
    C.arcs.atPos O.atPos j 0 = C.point p ((split H S).src j) := by
  rw [Subarcs.atPos,add_zero]
  rcases j with e|⟨l,k⟩
  · exact A.start e.val
  fin_cases k
  · exact A.start l.val
  · rfl
  rfl

theorem finish (A : H.Intrinsic O p) (j : Cells S) :
    C.arcs.atPos O.atPos j (C.arcs.length j) = C.point p ((split H S).dst j) := by
  have he : C.arcs.offset j + C.arcs.length j = C.high j := by
    change C.low j + (C.high j - C.low j) = _
    rw [add_comm,sub_add_cancel]
  rw [Subarcs.atPos,he]
  rcases j with e|⟨l,k⟩
  · exact A.finish e.val
  fin_cases k
  · rfl
  · rfl
  exact A.finish l.val

theorem target [Fintype E] (A : H.Intrinsic O p) :
    ∃ T : Host Y (Cells S), T.length = C.arcs.length ∧ T.atPos = C.arcs.atPos O.atPos ∧
      (split H S).Intrinsic T (C.point p) := by
  have ha := C.arcs.aligned A Sum.inl (C.overlap H) (C.old_tip H)
  exact C.arcs.refine_host A _ (C.start A) (C.finish A) ha (C.crosses O.atPos)

theorem tile_count [Fintype E] (S : Finset E) :
    Fintype.card (Cells S) ≤ 3*Fintype.card E := by
  have ht := Fintype.card_subtype_compl (fun e => e ∈ S)
  change Fintype.card (Long S) = Fintype.card E - Fintype.card ↥S at ht
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ht]
  have hc : Fintype.card ↥S ≤ Fintype.card E := Fintype.card_subtype_le _
  omega

end Diagram.Incisions
end KiwiLean.R412.Routing
