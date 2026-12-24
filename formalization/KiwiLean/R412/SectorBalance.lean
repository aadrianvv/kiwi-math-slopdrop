import KiwiLean.R412.SectorPlan
import KiwiLean.R412.SectorLabels
import KiwiLean.R412.ProjectionStar

/-!
# R412: physical projection on every actual chart

The complete roster of each stay is bijective onto the physical
edges of that star. Therefore the finite cut trees supply the
projection identity for the actual lists used by the matrix.
The permitted transport along every local chart is a consequence,
not an additional hypothesis.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

variable [Fintype E]

namespace Grounded

variable {T} (P : T.Grounded) {l m : Rays S} {c : C}

theorem roster (c : C) : T.sectors.Roster c (P.plan.baseEdge c) where
  active := by
    rintro (e|l)
    · exact (P.short_iff.mp e.property).2
    exact P.right_name l.property
  one := by
    rintro (e|l) (f|m) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (P.fresh m.val c (show P.plan.long m.val ∈ P.plan.short c from
        (show e.val = P.plan.long m.val from h) ▸ e.property)).elim
    · exact (P.fresh l.val c (show P.plan.long l.val ∈ P.plan.short c from
        (show f.val = P.plan.long l.val from h.symm) ▸ f.property)).elim
    exact congrArg Sum.inr (Subtype.ext (P.one c l.property m.property h))
  all e he := by
    rcases (P.names _ _).mpr he with h|⟨l,hl,rfl⟩
    · exact ⟨.inl ⟨e,h⟩,rfl⟩
    exact ⟨.inr ⟨l,hl⟩,rfl⟩

theorem place (e : E) (x : X) : P.plan.place O T.line e x = T.view e x := by
  change O.atPos e ((T.line e).t (T.project e x)) = O.atPos e ((T.line e).t x)
  rw [P.projected_value]

theorem gate_place (l : Rays S) :
    P.plan.place O T.line (P.plan.long l) (T.atlas.gate l) = F.send (T.atlas.gate l) := by
  rw [P.place,T.gate,P.long]
  rcases l with ⟨e,b⟩
  cases b
  · exact T.view_own ⟨le_rfl,T.intrinsic.nn e.val⟩ (T.start e.val)
  exact T.view_own ⟨T.intrinsic.nn e.val,le_rfl⟩ (T.finish e.val)

def projections : P.plan.Projections O T.line F.send T.sectors.Nodes where
  tree c := (P.roster c).tree (fun _ => 0) (fun _ => le_rfl)
  vertex := T.vertex
  gate := P.gate_place
  projected c x hx := by
    have hh : P.plan.views O T.line c x = fun i => T.view (P.plan.baseEdge c i) x :=
      funext fun _ => P.place _ _
    rw [hh]
    exact T.projected (P.roster c) _ _ hx

theorem local_carries (x y : X) (o : Option (Rays S)) (hp : T.atlas.path x y (localRoute o)) :
    (P.plan.parts x y (localRoute o)).Carries O T.line (F.send x) (F.send y) :=
  P.projections.carries _ _ _ hp

end Grounded

end Terrain
end Diagram
end KiwiLean.R412.Routing
