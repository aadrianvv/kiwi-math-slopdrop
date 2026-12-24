import KiwiLean.R412.SearchMetadataChargeDisk
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Frame.Stored Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter
variable {A:Type} {s:A→ℕ}
theorem growCharge_publication (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13:A→ℕ) (hp0:VisitGrowth s p0) (hp1:VisitGrowth s p1) (hp2:VisitGrowth s p2) (hp3:VisitGrowth s p3) (hp4:VisitGrowth s p4) (hp5:VisitGrowth s p5) (hp6:VisitGrowth s p6) (hp7:VisitGrowth s p7) (hp8:VisitGrowth s p8) (hp9:VisitGrowth s p9) (hp10:VisitGrowth s p10) (hp11:VisitGrowth s p11) (hp12:VisitGrowth s p12) (hp13:VisitGrowth s p13):
    VisitGrowth s (fun x=>publishDenseBill (p0 x) (p1 x) (p2 x) (p3 x) (p4 x) (p5 x) (p6 x) (p7 x) (p8 x) (p9 x) (p10 x) (p11 x) (p12 x) (p13 x)) := by
  let c:=ChargeCircuit.c_publishDenseBill (⟨p0,hp0⟩:Growing s) (⟨p1,hp1⟩:Growing s) (⟨p2,hp2⟩:Growing s) (⟨p3,hp3⟩:Growing s) (⟨p4,hp4⟩:Growing s) (⟨p5,hp5⟩:Growing s) (⟨p6,hp6⟩:Growing s) (⟨p7,hp7⟩:Growing s) (⟨p8,hp8⟩:Growing s) (⟨p9,hp9⟩:Growing s) (⟨p10,hp10⟩:Growing s) (⟨p11,hp11⟩:Growing s) (⟨p12,hp12⟩:Growing s) (⟨p13,hp13⟩:Growing s)
  have E:c.read=(fun x=>publishDenseBill (p0 x) (p1 x) (p2 x) (p3 x) (p4 x) (p5 x) (p6 x) (p7 x) (p8 x) (p9 x) (p10 x) (p11 x) (p12 x) (p13 x)) :=
    funext <| ChargeCircuit.read_publishDenseBill (⟨p0,hp0⟩:Growing s) (⟨p1,hp1⟩:Growing s) (⟨p2,hp2⟩:Growing s) (⟨p3,hp3⟩:Growing s) (⟨p4,hp4⟩:Growing s) (⟨p5,hp5⟩:Growing s) (⟨p6,hp6⟩:Growing s) (⟨p7,hp7⟩:Growing s) (⟨p8,hp8⟩:Growing s) (⟨p9,hp9⟩:Growing s) (⟨p10,hp10⟩:Growing s) (⟨p11,hp11⟩:Growing s) (⟨p12,hp12⟩:Growing s) (⟨p13,hp13⟩:Growing s)
  exact E ▸ c.bound
#print axioms growCharge_publication
end KiwiLean.R412.BitWork
