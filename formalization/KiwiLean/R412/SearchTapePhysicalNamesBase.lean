import KiwiLean.R412.SearchPrintedLPGate

/-! Read back every row occurrence before the adaptive solver is started. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {ι : Type} {m : ℕ}

def linesView (l:List RawLine) :=l.map (fun v=>(v.rhs.read,v.cells.map Fraction.read))
def namedView (P:System ι m) (o:List ι):=o.map (fun i=>(P.rhs i,(List.finRange m).map (P.row i)))
def occSystem (P:System ι m) (o:List ι) {r:ℕ} (e:r=o.length) : System (Fin r) m :=
  ⟨fun i=>P.row (o.get (i.cast e)),fun i=>P.rhs (o.get (i.cast e))⟩

theorem physical_names (P:System ι m) (o:List ι) (rows:List RawLine)
    (H:linesView rows=namedView P o) : 
    ∃e:rows.length=o.length,HoldsLineDeck rows (occSystem P o e) := by
  have E:rows.length=o.length:=by simpa only [linesView,namedView,List.length_map] using congrArg List.length H
  refine ⟨E,?_⟩
  intro i
  have A:=congrArg (fun l:List (ℚ×List ℚ)=>l[i.val]?) H
  have J:i.val<o.length:=E ▸ i.isLt
  simp only [linesView,namedView,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem J,Option.map_some,Option.some.injEq,Prod.mk.injEq] at A
  exact A

theorem occ_region (P:System ι m) (o:List ι) {r:ℕ} (e:r=o.length) (all:∀i,i∈o) :
    SameRegion P (occSystem P o e) :=by
  refine ⟨fun x=>⟨fun h j=>h (o.get (j.cast e)),?_⟩⟩
  intro h i;obtain ⟨j,hj⟩:=List.mem_iff_get.mp (all i)
  rw [←hj];exact h (j.cast e.symm)

#print axioms physical_names
#print axioms occ_region
end KiwiLean.R412.BitWork
