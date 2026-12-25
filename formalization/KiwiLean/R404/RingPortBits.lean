import KiwiLean.R404.RingPortPanel
import Mathlib.Data.Fin.VecNotation
/-! # Positive edges of the actual three-contact punctured network -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy

def portBit (i : Fin 3) (v : Prop × Prop × Prop) : Prop := ![v.1,v.2.1,v.2.2] i

def portEvents (Q : Quad) (C S T : Set Site) (i : Fin 3) : Set Config :=
  {w | portBit i (netPanel Q C S T w)}

theorem port_events_mono {Q Q' : Quad} (same : Q.sites=Q'.sites) (C : Set Site)
    {S T S' T' : Set Site} (ss : S⊆S') (tt : T⊆T') (i : Fin 3) :
    portEvents Q C S T i ⊆ portEvents Q' C S' T' i := by
  have edge {P U P' U' : Set Site} (p : P⊆P') (u : U⊆U') :
      exterior Q C P U ⊆ exterior Q' C P' U' := by
    rintro w ⟨x,hx,y,hy,walk⟩
    have hsites (w : Config) : punctured Q C w ⊆ punctured Q' C w := by
      unfold punctured
      rw [same]
    exact ⟨x,p hx,y,u hy,walk.mono (hsites _)⟩
  fin_cases i
  · exact edge ss subset_rfl
  · exact edge tt subset_rfl
  exact edge ss tt

theorem port_events_meas (Q : Quad) (C S T : Set Site) (i : Fin 3) :
    MeasurableSet (portEvents Q C S T i) := by
  fin_cases i <;> exact exterior_measurable .. 

theorem portBit_ext {u v : Prop × Prop × Prop} (eq : ∀ i, portBit i u ↔ portBit i v) : u=v :=
  Prod.ext (propext (eq 0)) (Prod.ext (propext (eq 1)) (propext (eq 2)))

#print axioms port_events_mono
#print axioms port_events_meas
#print axioms portBit_ext
end KiwiLean.R404.Triangular.RimRead
