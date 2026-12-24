import KiwiLean.R404.TriangularShortcutActualSplice
import KiwiLean.R404.TriangularShortcutPhysicalSegmentCount

/-! R404 SHORTCUTS §3: the literal event with many wide intervals
controls exactly the packing number used for shortcut termination. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404.Triangular

theorem mem_manyPhysicalWideIntervals_of_packing {ω : Config} {R W a : ℝ} {n : ℕ} {x y : Site}
    (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W)
    (hn : n ≤ euclideanPathPacking R a p) :
    ω ∈ manyPhysicalWideIntervals R W a n := by
  let P := p.support.map (scaledEquilateral R)
  obtain ⟨Q,hCard,hQ⟩ := shortcutPackingCount_spec (shortcutListPoint P) P.length a
  let T := {j : Packet // j ∈ Q}
  have hTc : Fintype.card T = Q.card := Fintype.card_coe Q
  have hn' : n ≤ Fintype.card T := hTc.symm ▸ hCard.symm ▸ hn
  let pick (i : Fin n) : T := (Fintype.equivFin T).symm (Fin.castLE hn' i)
  let pick' (i : Fin n) := (pick i).val
  have hI : Function.Injective pick' := by
    intro i j h
    have H := (Fintype.equivFin T).symm.injective (Subtype.ext h : pick i = pick j)
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card T) => z.val) H)
  refine ⟨x,y,p,hPath,hOpen,fun i => (pick' i).1,fun i => (pick' i).2,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := hQ.1 (pick' i) (pick i).property
    have h₂' : (pick' i).2 ≤ p.length := by simpa only [P,List.length_map,p.length_support,Nat.lt_succ_iff] using h₂
    have h₁' : (pick' i).1 ≤ p.length := h₁.le.trans h₂'
    exact ⟨h₁.le,h₂',by
      rwa [p.shortcutListPoint_map_support _ h₁',p.shortcutListPoint_map_support _ h₂'] at h₃⟩
  · intro i j hij
    exact hQ.2 (pick' i) (pick i).property (pick' j) (pick j).property (fun h => hij (hI h))

theorem euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals
    {ω : Config} {R W a : ℝ} {n : ℕ} {x y : Site}
    (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W)
    (hNo : ω ∉ manyPhysicalWideIntervals R W a n) :
    euclideanPathPacking R a p < n :=
  lt_of_not_ge fun hn => hNo (mem_manyPhysicalWideIntervals_of_packing p hPath hOpen hn)

#print axioms euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals

end KiwiLean.R404.Triangular
