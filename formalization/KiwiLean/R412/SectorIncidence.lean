import KiwiLean.R412.SectorScheme
import KiwiLean.R412.ProjectedTracks

/-!
# R412: incidence and coverage in the observed scheme

Every incident word coordinate, including a projected gate,
has the required source and support. Its calibrated shortest
walk covers the corresponding interval, with the original
distance bound D, including at the short cluster.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {I : Type} {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

namespace Plot

variable {T} (P : T.Plot I) [Fintype X] {l m : Rays S} {c : C}

theorem incident : P.scheme.plan.incident x e ↔ x ∈ T.core e :=
  P.ready.incident_iff

theorem member : x ∈ P.scheme.support e ↔ x ∈ T.core e := T.support_iff

variable [Fintype I] [Nonempty I]

theorem incidence : StarPlan.Incidence (S := P.scheme.sheet) P.scheme.plan :=
  ⟨P.ready.substitutes,fun _ _ h => P.member.mpr (P.incident.mp h),
    fun c l _ => P.ready.fresh l c,P.ready.one⟩

theorem situated (e : E) : StarPlan.Situated (S := P.scheme.sheet) P.scheme.plan e := by
  by_cases he : e ∈ S
  · right
    refine ⟨T.sectors.tag (H.src e),P.ready.short_iff.mpr ⟨he,.inl rfl⟩,?_⟩
    intro x hx
    exact (T.sectors.short_ends (c := T.tag x) (P.member.mp hx) he).1.symm
  left
  refine ⟨(⟨e,he⟩,false),rfl,rfl,rfl,?_⟩
  intro x hx
  exact Or.imp Eq.symm Eq.symm (show T.sectors.atNode (T.tag x) e from P.member.mp hx)

theorem gates : StarPlan.GateEnds (S := P.scheme.sheet) P.scheme.plan := P.gate_pin

theorem auxiliary : StarPlan.AuxEnds (S := P.scheme.sheet) P.scheme.plan P.scheme.aux :=
  fun e _ h => ⟨_,P.pin e h,.inl rfl⟩

def tracks : P.scheme.Tracks where
  walk := P.rail.walk
  m := P.rail.measured
  supported _ _ h := P.member.mpr (P.rail.supported h)
  cover x := by
    obtain ⟨e,hm,t,ht,hx⟩ := T.covers x
    obtain ⟨z,hz,h⟩ := P.rail.covers ht hx
    refine ⟨e,P.incident.mpr hm,z,hz,h.trans ?_⟩
    change (d:ℝ) ≤ 5*d
    linarith [T.unit]
  start c e h := by
    obtain ⟨he,hm⟩ := P.ready.short_iff.mp h
    exact ⟨T.auxiliary_port _,(T.peg _).trans (T.sectors.short_ends hm he).1⟩
  cluster _ _ hu hv h := by
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨v,rfl⟩ := hv
    exact P.ready.close u v ((T.peg u).symm.trans (h.trans (T.peg v)))

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
