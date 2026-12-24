import KiwiLean.R412.UsedRunMetric

/-! Initial mapped-image reduction for R412. Starting with an
actual (arbitrarily fine) weighted subdivision and the scaled
vertex map, exact shortest target routes generate a connected
used union. Consecutive used gaps are compressed without changing
its intrinsic metric. The finite diagram embeds in a coarsened
split of the same original host with the explicit manuscript cap.

The result here gives a nonempty compressed diagram; the harmless
one-edge first cut is a separate refinement. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers
namespace Diagram.Split

variable {V E Y X Z : Type*} [Fintype V] [Fintype E] [Fintype X] [Nontrivial X] [MetricSpace Z]
    {H : Diagram V E} (S : H.Split Y) {G : SimpleGraph X} {O : Host Z S.Gap} {p : Y → Z}
    {send : X → Y}

theorem compressed_interpolation (R : S.diagram.SourceRoutes (G:=G) O.length send)
    (A : S.diagram.Intrinsic O p) (hG : G.Connected) (hinj : Function.Injective send) (base : X)
    {D : ℝ} (D0 : 0≤D) (inv : ∀ x y, gd G x y≤D*dist (p (send x)) (p (send y))) :
    ∃ M : MetricSpace (R.Space base),
      let _ := M
      ∃ (B : Host (R.Space base) (S.LiveRun R.edges)) (F : Interpolation G (R.Space base))
        (q : {x // S.RunEnd R.edges x} → R.Space base),
        (S.runDiagram R.edges).Intrinsic B q ∧ (S.runDiagram R.edges).Whole ∧
        Nonempty (S.LiveRun R.edges) ∧
        (∀ x, F.send x=Sum.inl (R.useSend hG base x)) ∧
        (∀ x y, gd G x y≤D*dist (F.send x) (F.send y)) ∧
        Fintype.card {x // S.RunEnd R.edges x} + 3*Fintype.card (S.LiveRun R.edges) ≤
          100*(1+Fintype.card V+Fintype.card E)^2 := by
  obtain ⟨M,T,F,intr,send_eq,inv'⟩ := R.used_interpolation A hG hinj base D0 inv
  let _ := M
  let emb := R.inclusion hG base
  obtain ⟨B,hB,hWhole,_,_⟩ := run_intrinsic emb.vertex emb.src emb.dst intr
  have conn (g : S.Gap) (hg : g∈R.edges) (k : S.Gap) (hk : k∈R.edges) :
      S.diagram.Linked R.edges (S.diagram.src g) (S.diagram.src k) :=
    (R.edge_sources hG base hg).symm.trans (R.edge_sources hG base hk)
  obtain ⟨e⟩ := R.edges_nonempty hG hinj
  exact ⟨M,B,F,_,hB,hWhole,⟨S.runOf e⟩,send_eq,inv',S.run_size R.edges conn⟩

/-- This witness uses only an actual scaled host input. The output
incidence embedding is the definition `S.runEmbedding R.edges` into
`(S.cutSplit R.edges).diagram`, so its orientation is all false. -/
theorem compressed_from_scaled [Nonempty E]
    (A : S.diagram.Intrinsic O p) (hS : S.diagram.Whole)
    (hG : G.Connected) (send : X → Y) (hinj : Function.Injective send) (base : X)
    (jump : ∀ x y, G.Adj x y → dist (p (send x)) (p (send y))≤1)
    {D : ℝ} (D0 : 0≤D) (inv : ∀ x y, gd G x y≤D*dist (p (send x)) (p (send y))) :
    ∃ (R : S.diagram.SourceRoutes (G:=G) O.length send) (M : MetricSpace (R.Space base)),
      let _ := M
      ∃ (B : Host (R.Space base) (S.LiveRun R.edges)) (F : Interpolation G (R.Space base))
        (q : {x // S.RunEnd R.edges x} → R.Space base),
        (S.runDiagram R.edges).Intrinsic B q ∧ (S.runDiagram R.edges).Whole ∧
        Nonempty (S.LiveRun R.edges) ∧
        (∀ x, F.send x=Sum.inl (R.useSend hG base x)) ∧
        (∀ x y, gd G x y≤D*dist (F.send x) (F.send y)) ∧
        Fintype.card {x // S.RunEnd R.edges x} + 3*Fintype.card (S.LiveRun R.edges) ≤
          100*(1+Fintype.card V+Fintype.card E)^2 := by
  let : Nonempty S.Gap := ⟨S.gapAt (Classical.choice ‹Nonempty E›) 0 (Nat.zero_le _)⟩
  let R := SourceRoutes.of_intrinsic A hS send jump
  obtain ⟨M,T,F,q,hB⟩ := S.compressed_interpolation R A hG hinj base D0 inv
  exact ⟨R,M,T,F,q,hB⟩

#print axioms compressed_interpolation
#print axioms compressed_from_scaled

end Diagram.Split
end KiwiLean.R412.Routing

