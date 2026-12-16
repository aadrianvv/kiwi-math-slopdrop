import KiwiLean.R412.UsedCompression
import KiwiLean.R412.UsedBisectMetric

/-! Initial mapped-image and first-cut reduction, end to end. We
insert an extra degree-two point in every used interval. This
uniform convention, rather than a special last-edge case, retains
the same arclength metric and stays far below the stated size cap. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers
namespace Diagram.Split

variable {V E Y X Z : Type*} [Fintype V] [Fintype E] {H : Diagram V E} (S : H.Split Y)

def firstCutEmbedding (U : Finset S.Gap) :
    (S.runDiagram U).bisect.IncidenceEmbedding
      ((S.cutSplit U).doubled.diagram.turn (fun _ => false)) :=
  (S.runEmbedding U).bisect.comp (S.cutSplit U).doubledIncidence

theorem firstCut_size (U : Finset S.Gap)
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h)) :
    Fintype.card ({x // S.RunEnd U x} ⊕ S.LiveRun U) +
      3 * Fintype.card (S.LiveRun U × Bool) ≤
        100*(1+Fintype.card V+Fintype.card E)^2 := by
  have hc := Fintype.card_le_of_surjective (S.endVertex U) (S.endVertex_surjective U)
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  have hr := S.runs_card_le conn
  have hp := Nat.le_self_pow (n:=2) (by decide) (1+Fintype.card V+Fintype.card E)
  omega

variable [Fintype X] [Nontrivial X] [MetricSpace Z]
    {G : SimpleGraph X} {O : Host Z S.Gap} {p : Y → Z}

theorem firstCut_from_scaled [Nonempty E]
    (A : S.diagram.Intrinsic O p) (hS : S.diagram.Whole)
    (hG : G.Connected) (send : X → Y) (hinj : Function.Injective send) (base : X)
    (jump : ∀ x y, G.Adj x y → dist (p (send x)) (p (send y))≤1)
    {D : ℝ} (D0 : 0≤D) (inv : ∀ x y, gd G x y≤D*dist (p (send x)) (p (send y))) :
    ∃ (R : S.diagram.SourceRoutes (G:=G) O.length send) (M : MetricSpace (R.Space base)),
      let _ := M
      ∃ (B : Host (R.Space base) (S.LiveRun R.edges × Bool)) (F : Interpolation G (R.Space base))
        (q : {x // S.RunEnd R.edges x} ⊕ S.LiveRun R.edges → R.Space base),
        (S.runDiagram R.edges).bisect.Intrinsic B q ∧ (S.runDiagram R.edges).bisect.Whole ∧
        (∀ x, F.send x=Sum.inl (R.useSend hG base x)) ∧
        (∀ x y, gd G x y≤D*dist (F.send x) (F.send y)) ∧
        Nonempty ((S.runDiagram R.edges).bisect.IncidenceEmbedding
          ((S.cutSplit R.edges).doubled.diagram.turn (fun _ => false))) ∧
        2 ≤ Fintype.card (S.LiveRun R.edges × Bool) ∧
        Fintype.card ({x // S.RunEnd R.edges x} ⊕ S.LiveRun R.edges) +
          3 * Fintype.card (S.LiveRun R.edges × Bool) ≤
            100*(1+Fintype.card V+Fintype.card E)^2 := by
  obtain ⟨R,M,T,F,p₀,I,hWhole,hne,send_eq,inv',_⟩ :=
    S.compressed_from_scaled A hS hG send hinj base jump D0 inv
  let _ := M
  obtain ⟨B,hB⟩ := I.bisect
  have card : 2 ≤ Fintype.card (S.LiveRun R.edges × Bool) := by
    have hc : 0 < Fintype.card (S.LiveRun R.edges) := Fintype.card_pos_iff.mpr hne
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have conn (g : S.Gap) (hg : g∈R.edges) (k : S.Gap) (hk : k∈R.edges) :
      S.diagram.Linked R.edges (S.diagram.src g) (S.diagram.src k) :=
    (R.edge_sources hG base hg).symm.trans (R.edge_sources hG base hk)
  exact ⟨R,M,B,F,_,hB,hWhole.bisect,send_eq,inv',⟨S.firstCutEmbedding R.edges⟩,card,
    S.firstCut_size R.edges conn⟩

#print axioms firstCutEmbedding
#print axioms firstCut_from_scaled

end Diagram.Split
end KiwiLean.R412.Routing

