import KiwiLean.R398.KSHexFaces

/-!
# Geometric data for a first-exit monochromatic lane

The probe starts inside the allowed edge patch and the anchors are
outside. A touching interior site at a transition to a bad edge has
already reached the required outer distance.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

structure Corridor {V : Set Site} (S : Set (Vertex V)) (anchors : Vertex V → Prop)
    (near far : Site → Prop) (good : Edge V → Prop) : Prop where
  start : ∀ v ∈ S, ∀ e, (graph V).Incident v e → good e
  nearby : ∀ v ∈ S, ∀ e, (graph V).Incident v e → ∀ i : Bool,
    face e.val.1 i ∈ V → near (face e.val.1 i)
  stop : ∀ v, anchors v → ∀ e, (graph V).Incident v e → ¬ good e
  endpt : ∀ v e f, (graph V).Incident v e → (graph V).Incident v f → ¬ good f →
    ∀ i : Bool, face e.val.1 i ∈ V → far (face e.val.1 i)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
