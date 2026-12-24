import KiwiLean.S0047.CriticalHookYoungCorners
import KiwiLean.S0047.CriticalHookDifferential

/-! No multiple-isolated-box factorization hypothesis is necessary. A deleted
isolated box can always be restored to the actual retained staircase subdiagram;
repeatedly restore boxes until none is isolated. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

theorem incoming_at {m r:ℕ} (q:Level m (r+1)) {x:Cell} (h:x∈isolatedCells m q.val) :
    ∃p:Level m r,Link p q := by
  obtain ⟨corner,restore⟩:=(isolated_iff_corner_restorable q.val x).mp (mem_isolatedCells.mp h)
  let a : YoungGraph.Addable q.val := ⟨x,restore⟩
  let z:=YoungGraph.added a
  have inside:x∈(staircase m).cells := (mem_sdiff.mp (mem_isolatedCells.mp h).1).1
  have le:z≤staircase m := by
    intro w hw
    change w∈insert x q.val.cells at hw
    rcases mem_insert.mp hw with e|wq
    · exact e ▸ inside
    · exact q.property.1 wq
  have del:deleted m z=(deleted m q.val).erase x := by
    ext w
    change w∈(staircase m).cells\insert x q.val.cells ↔ w∈((staircase m).cells\q.val.cells).erase x
    by_cases e:w=x <;> simp [e]
  have area:(deleted m z).card=r := by
    rw [del]
    have eq:=Finset.card_erase_add_one (mem_isolatedCells.mp h).1
    have hg:=q.property.2
    omega
  let p:Level m r:=⟨z,le,area⟩
  refine ⟨p,x,mem_inter.mpr ⟨corner,mem_insert_self _ _⟩,?_⟩
  change q.val.cells=(insert x q.val.cells).erase x
  exact (erase_insert restore.1).symm

theorem isolated_factor_from_edges {m:ℕ} {V:Type*} (X:YoungDiagram→V) (U:V→V)
    (localErase:∀r,r+1<m→∀p:Level m r,∀q:Level m (r+1),Link p q→X q.val=U (X p.val)) :
    ∀r,r<m→∀q:Level m r,∃y,X q.val=raised U (isolatedCells m q.val).card y := by
  intro r
  induction r with
  | zero=>
    intro hr q
    have sub:isolatedCells m q.val⊆deleted m q.val := fun _ hz=>(mem_isolatedCells.mp hz).1
    have z: (isolatedCells m q.val).card=0 := by
      have:=Finset.card_le_card sub;have:=q.property.2;omega
    exact ⟨X q.val,by simp [z,raised]⟩
  | succ r ih=>
    intro hr q
    by_cases nx:(isolatedCells m q.val).Nonempty
    · obtain ⟨x,h⟩:=nx
      obtain ⟨p,E⟩:=incoming_at q h
      obtain ⟨y,hy⟩:=ih (by omega) p
      refine ⟨y,?_⟩
      rw [isolated_count_link E,raised,localErase r hr p q E,hy]
    · have eq:isolatedCells m q.val=∅:=not_nonempty_iff_eq_empty.mp nx
      exact ⟨X q.val,by simp [eq,raised]⟩

#print axioms incoming_at
#print axioms isolated_factor_from_edges
end
end KiwiLean.S0047.CriticalHook
