import KiwiLean.R404.RingEndpointCharge
/-! # Exact three-port network unaffected outside the same four tip faults -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

theorem EndpointCharge.mono {I : Type*} {V : Set Site} {rho : I → Site → ℝ}
    {a b : ℝ} {S S' T U : Set Site} (h : EndpointCharge V rho a b S S' T) (sub : U ⊆ T) :
    EndpointCharge V rho a b S S' U := fun x hx miss y hy vy => h x hx miss y (sub hy) vy

theorem EndpointCharge.refl {I : Type*} {V : Set Site} {rho : I → Site → ℝ}
    {a b : ℝ} {P T : Set Site} : EndpointCharge V rho a b P P T :=
  fun _ hx miss => (miss hx).elim

def netPanel (Q : Quad) (C S T : Set Site) (w : Config) : Prop × Prop × Prop :=
  (w ∈ exterior Q C S (shore C),w ∈ exterior Q C T (shore C),w ∈ exterior Q C S T)

theorem netPanel_trim_price {I : Type*} [Fintype I] (μ : Measure Config) [IsFiniteMeasure μ]
    (Q : Quad) (C S S' T T' : Set Site) (rho : I → Site → ℝ) {a b : ℝ}
    (ss : S'⊆S) (tt : T'⊆T)
    (left : EndpointCharge Q.sites rho a b S S' (shore C ∪ T))
    (right : EndpointCharge Q.sites rho a b T T' (shore C ∪ S))
    (G : Set Config) (read : (Prop × Prop × Prop) → Prop) :
    |μ.real (G ∩ {w | read (netPanel Q C S T w)}) -
      μ.real (G ∩ {w | read (netPanel Q C S' T' w)})| ≤
        ∑ i, μ.real (arm Q.sites (rho i) a b) := by
  refine (conditioned_panel_error μ (B:=⋃ i, arm Q.sites (rho i) a b) ?_).trans
    (measureReal_iUnion_fintype_le ..)
  intro w good
  have one := propext (exterior_trim_iff Q C S _ S' _ rho ss subset_rfl
    (left.mono subset_union_left) EndpointCharge.refl good)
  have two := propext (exterior_trim_iff Q C T _ T' _ rho tt subset_rfl
    (right.mono subset_union_left) EndpointCharge.refl good)
  have three := propext (exterior_trim_iff Q C S T S' T' rho ss tt
    (left.mono subset_union_right) (right.mono subset_union_right) good)
  change read (_,_,_) ↔ read (_,_,_)
  rw [one,two,three]

#print axioms netPanel_trim_price
end KiwiLean.R404.Triangular.RimRead
