import KiwiLean.R412.SearchTapeLayerColors
import KiwiLean.R412.SearchTapeStageMemory
import KiwiLean.R412.SearchTapePatchWire

/-! No set or partition membership oracle is passed to the layer.
A carrier comes from a saved tower lookup, a region from the accepted
outer colouring, and the bump name from the accepted inner colouring. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact
variable {X I:Type} {M N m:ℕ}

def hasName (eq:X→X→Bool×ℕ) (u:X×ℕ) (v:X) :=
  let t:=eq u.1 v;(t.1,u.2+t.2+3)

def physicalPatch (s:TapeStage X M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (item:Option (Cell X M)→Option (Cell X M)→Bool×ℕ) (h:ℕ)
    (colors:List (Option (Cell X M)×SplitRows X M))
    (blocked:X→Bool×ℕ) (path:Cell X M→X→X→Fraction×ℕ) (profile:X→X→Fraction×ℕ)
    (i:Slot X (Cell X M) M) : PatchPorts X where
  eq:=eq
  carrier:=fun x=>hasName eq (s.tree.col tag h i.1.1 x) i.1.2
  region:=fun x=>hasName eq (colourAt colors s.tree.root item tag none i.2.1 x) i.2.2.1
  blocked:=blocked
  colour:=colourAt colors s.tree.root item tag (some i.1) i.2.2.2.1
  metric:=path i.1
  old:=pageRead eq s.costs
  profile:=profile

theorem physicalPatch_reads [Fintype X] [DecidableEq X] (Q:Kit X I M N m) (hm:0<M) (s:TapeStage X M)
    (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (item:Option (Cell X M)→Option (Cell X M)→Bool×ℕ) (h:ℕ)
    (colors:List (Option (Cell X M)×SplitRows X M))
    (blocked:X→Bool×ℕ) (path:Cell X M→X→X→Fraction×ℕ) (profile:X→X→Fraction×ℕ)
    (B:∀x,(blocked x).1=true ↔ x∈Q.blocked h)
    (P:∀t x y,(path t x y).1.valid ∧ (path t x y).1.read=Q.path (s.tree.mean hm eq tag) h t x y)
    (F:∀x y,(profile x y).1.valid ∧ (profile x y).1.read=Q.profile h x y)
    (old:∀x y,(pageRead eq s.costs x y).1.valid) (i:Slot X (Cell X M) M) :
    (physicalPatch s eq tag item h colors blocked path profile i).Reads
      ((Q.atLevel (s.mean hm eq tag) h).patch (wireColours colors s.tree.root item tag)
        i.1 i.2.1 i.2.2.1 i.2.2.2.1) := by
  refine ⟨E,?_,?_,B,fun _=>rfl,P i.1,fun x y=>⟨old x y,rfl⟩,F⟩
  · intro x
    change (eq (s.tree.col tag h i.1.1 x).1 i.1.2).1=true ↔
      x∈Finset.univ.filter (fun y=>(s.tree.mean hm eq tag).color h i.1.1 y=i.1.2)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,E];rfl
  intro x
  change (eq (colourAt colors s.tree.root item tag none i.2.1 x).1 i.2.2.1).1=true ↔
    x∈Finset.univ.filter (fun y=>(wireColours colors s.tree.root item tag).outer i.2.1 y=i.2.2.1)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,E];rfl

#print axioms physicalPatch_reads
end KiwiLean.R412.BitWork
