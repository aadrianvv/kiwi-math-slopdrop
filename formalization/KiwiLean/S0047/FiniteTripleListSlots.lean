import KiwiLean.S0047.FiniteTripleMiddle

/-! List-based allocation certificates for three adjacent bands. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


def listSlots (ds b r : List ℕ) : Bool :=
  decide (b.length ≤ r.length) &&
  ((r.zip (pad r b)).all fun p => decide (p.2 ≤ p.1)) &&
  (List.range (ds.length+1)).all fun t => decide (exactCutBound ds t ≤
      ((r.zip (pad r b)).map fun p => min (p.1-p.2) t).sum)

theorem list_slots_sound {ds b r : List ℕ} (H : listSlots ds b r = true) : Slots ds b r := by
  simp only [listSlots,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  obtain ⟨⟨le,fit⟩,pass⟩ := H
  have E : (pad r b).length = r.length := by simp [pad];omega
  have Z : r.zip (pad r b) = List.ofFn (fun j => (r.get j,bottom r b j)) := by
    apply List.ext_getElem
    · simp [E]
    intro j hj hj'
    rw [List.getElem_zip,List.getElem_ofFn]
    have hjp : j < (pad r b).length := by simp only [List.length_zip] at hj;omega
    exact Prod.ext rfl (getElem!_pos (pad r b) j hjp).symm
  rw [Z] at fit pass
  refine ⟨le,fun j => fit _ (List.mem_ofFn.mpr ⟨j,rfl⟩),?_⟩
  intro t ht
  specialize pass t ht
  rw [List.map_ofFn,List.sum_ofFn] at pass
  exact pass

#print axioms list_slots_sound

end
end KiwiLean.S0047.FiniteCore.TripleCap
