import KiwiLean.S0047.CriticalHookYoungDiamond

/-! A same-diagram common cover is an addable box, and a common predecessor is
a removable box. This constructs both bijections on actual downward closed
Young diagrams without formal character assumptions. -/
namespace KiwiLean.S0047.CriticalHook.YoungGraph
open Finset
noncomputable section
open scoped Classical
abbrev Cell := ℕ × ℕ
def Addable (p:YoungDiagram) := {x:Cell // x∉p ∧ ∀y:Cell,y≤x→y≠x→y∈p}
def Removable (p:YoungDiagram) := {x:Cell // x∈p ∧ ∀y:Cell,y∈p→x≤y→y=x}

lemma diagram_ext_cells {p q:YoungDiagram} (e:p.cells=q.cells) : p=q :=
  SetLike.ext fun i=>by change i∈p.cells ↔ i∈q.cells;rw [e]

def added {p:YoungDiagram} (x:Addable p) : YoungDiagram where
  cells:=insert x.val p.cells
  isLowerSet:=by
    intro a b le hb
    rcases mem_insert.mp hb with eq|hit
    · by_cases eq':b=x.val
      · exact mem_insert.mpr (Or.inl eq')
      · exact mem_insert.mpr (Or.inr (x.property.2 b (eq ▸ le) eq'))
    · exact mem_insert_of_mem (p.isLowerSet le hit)

def removed {p:YoungDiagram} (x:Removable p) : YoungDiagram where
  cells:=p.cells.erase x.val
  isLowerSet:=by
    intro a b le hb
    obtain ⟨nb,hit⟩:=mem_erase.mp hb
    refine mem_erase.mpr ⟨?_,p.isLowerSet le hit⟩
    intro ep; subst b
    exact nb (x.property.2 a hit le)

def addAbove {p:YoungDiagram} (x:Addable p) : Above p p := by
  have B : p≤added x:=fun _ h=>mem_insert_of_mem h
  exact ⟨added x,B,B,Finset.card_insert_of_notMem x.property.1⟩

def remBelow {p:YoungDiagram} (x:Removable p) : Below p p := by
  have B:removed x≤p:=fun _ h=>mem_of_mem_erase h
  exact ⟨removed x,B,B,Finset.card_erase_add_one x.property.1⟩

lemma one_more {s t:Finset Cell} (le:s⊆t) (sz:t.card=s.card+1) : ∃x:Cell,x∉s ∧ t=insert x s := by
  have eq:(t\s).card=1 := by rw [card_sdiff_of_subset le,sz];omega
  obtain ⟨x,hx⟩:=card_eq_one.mp eq
  have memx:x∈t\s:=hx ▸ mem_singleton_self x
  refine ⟨x,(mem_sdiff.mp memx).2,?_⟩
  ext j
  constructor
  · intro jh
    by_cases k:j∈s
    · exact mem_insert_of_mem k
    · have h:j∈t\s:= mem_sdiff.mpr ⟨jh,k⟩
      rw [hx,mem_singleton] at h;exact mem_insert.mpr (Or.inl h)
  · intro h
    rcases mem_insert.mp h with e|k
    · exact e ▸ (mem_sdiff.mp memx).1
    · exact le k

def addedEquiv (p:YoungDiagram) : Addable p ≃ Above p p := Equiv.ofBijective addAbove (by
  constructor
  · intro x y he
    have e:=congrArg (fun z:Above p p=>z.val.cells) he
    change insert x.val p.cells=insert y.val p.cells at e
    have hit:x.val∈insert y.val p.cells:=e ▸ mem_insert_self _ _
    exact Subtype.ext ((mem_insert.mp hit).resolve_right x.property.1)
  · intro w
    obtain ⟨x,off,e⟩:=one_more w.property.1 w.property.2.2
    have wx:x∈w.val.cells:=by rw [e];exact mem_insert_self _ _
    let a:Addable p:=⟨x,off,by
      intro y h neq
      have hy:y∈w.val.cells := w.val.isLowerSet h wx
      rw [e,mem_insert] at hy;exact hy.resolve_left neq⟩
    exact ⟨a,Subtype.ext (diagram_ext_cells e.symm)⟩)

def removedEquiv (p:YoungDiagram) : Removable p ≃ Below p p := Equiv.ofBijective remBelow (by
  constructor
  · intro x y he
    have e:=congrArg (fun z:Below p p=>z.val.cells) he
    change p.cells.erase x.val=p.cells.erase y.val at e
    apply Subtype.ext
    by_contra ne
    have hit:x.val∈p.cells.erase y.val:=mem_erase.mpr ⟨ne,x.property.1⟩
    rw [←e] at hit;exact (notMem_erase _ _) hit
  · intro w
    obtain ⟨x,off,e⟩:=one_more w.property.1 w.property.2.2.symm
    have px:x∈p.cells:=by rw [e];exact mem_insert_self _ _
    let a:Removable p:=⟨x,px,by
      intro y hy le
      change y∈p.cells at hy
      rw [e,mem_insert] at hy
      exact hy.resolve_right fun h=>off (w.val.isLowerSet le h)⟩
    refine ⟨a,Subtype.ext (diagram_ext_cells ?_)⟩
    change p.cells.erase x=w.val.cells
    rw [e,erase_insert off])

#print axioms addedEquiv
#print axioms removedEquiv
end
end KiwiLean.S0047.CriticalHook.YoungGraph
