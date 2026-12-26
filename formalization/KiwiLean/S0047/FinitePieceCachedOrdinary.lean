import KiwiLean.S0047.FinitePieceCached

/-! A certified sparse character table also suffices for the ordinary
square. Only classes with nonzero source character need a target value. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

def cachedOrdinary (n : ℕ) (X : Multiset ℕ → ℤ) (v c : List ℕ) : ℤ :=
  let z := rowCutType c
  let x := X z
  if x=0 then 0 else (classSize n z : ℤ) * x^2 * scanShort v c

theorem cached_ordinary {n : ℕ} {u v : List ℕ} {X : Multiset ℕ → ℤ} {a : ℤ}
    (valid : SourceTable n u X) (wide : u.length ≤ readRow u 0)
    (terms : ((quickPartitionRows n n).map (cachedOrdinary n X v)).sum = a)
    (pos : 0 < a) : 0 < ((quickPartitionRows n n).map (ordinaryTerm n u v)).sum := by
  apply lt_of_lt_of_eq pos
  refine terms.symm.trans (congrArg List.sum (List.map_congr_left ?_))
  intro c hc
  have mem : rowCutType c ∈ quickClassCatalogue n :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hc,rfl⟩)
  rw [quickPartitionRows_eq] at hc
  have eq := quickFullRows_cut n c ((mem_partitionRows _ _ _).mp hc)
  simp only [ordinaryTerm,cachedOrdinary,scanShort,not_lt.mpr wide,ite_false,scan_endpoint_eq,
    valid _ mem,eq]

#print axioms cached_ordinary
end
end KiwiLean.S0047.FiniteCore.Pieces
