import KiwiLean.R404.PivotalSquareHex
import KiwiLean.R404.RingClosedBankTiles
import KiwiLean.R404.RingWiredExterior
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.RimRead
open KiwiLean.R404.Triangular.PivotalAngle
theorem physical_tile_hex {V U W:Set Site} (D:Pointed V) (cover:V⊆U∪W)
    {a b c d:ℝ} (ab:a≤b) (bc:b≤c) (cd:c≤d) (da:d≤a+2*π):
    across U (D.arcTiles a b) (D.arcTiles c d) ∨ across W (D.arcTiles b c) (D.arcTiles d (a+2*π)):=by
  have cov:V⊆(U∩V)∪(W∩V):=fun x hx=>(cover hx).elim (fun h=>.inl ⟨h,hx⟩) (fun h=>.inr ⟨h,hx⟩)
  rcases chart_hex D cov ab bc cd da with ⟨x,y,p,t,s⟩|⟨x,y,p,t,s⟩
  · exact .inl ⟨x,⟨p.1.2,t⟩,y,⟨(Walk.target_mem p).2,s⟩,p.mono inter_subset_left⟩
  exact .inr ⟨x,⟨p.1.2,t⟩,y,⟨(Walk.target_mem p).2,s⟩,p.mono inter_subset_left⟩
#print axioms physical_tile_hex

end KiwiLean.R398.Arm.Transform.Stop.Peel

