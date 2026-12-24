import KiwiLean.R412.SearchPanelScripts
import KiwiLean.R412.SearchStock
import KiwiLean.R412.SearchRawAtlas

/-! Simultaneous ordered local panel scripts are host-only structure.
Even enumerating a decodable script for each full graph/clue record adds
only a fixed-host factor, not an input-dependent exponential. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Stretch.Cone.Run Perturbation Perturbation.Exact Spread
variable {X : Type} {h : ℕ} [Fintype X] [DecidableEq X]

namespace Shape
variable (b : Shape h)
def scriptCap := Fintype.card b.Palette*Fintype.card b.Cells*(Fintype.card b.Cells+1)^2
abbrev Script := PanelForms.Script b.Palette b.Cells (Fintype.card b.Nodes) (Fintype.card b.Cells)
  (Fintype.card b.Cells+1) b.scriptCap
def scripts : List b.Script := PanelForms.scripts ..
theorem in_scripts (a : b.Script) : a ∈ b.scripts := mem_toList.mpr (mem_univ _)

end Shape

abbrev Input (h : ℕ) (X : Type) [Fintype X] := Σ q : Guess h X, q.2.1.Script

def pages (rows : List (Guess h X)) : List (Input h X) :=
  rows.flatMap (fun q => q.2.1.scripts.map (fun p => Sigma.mk q p))

def scriptBound (h : ℕ) := (univ : Finset (Shape h)).sup (fun b => b.scripts.length)

omit [DecidableEq X] in
theorem pages_complete (rows : List (Guess h X)) (q : Guess h X) (hq : q ∈ rows) (p : q.2.1.Script) :
    ⟨q,p⟩ ∈ pages rows := List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p,q.2.1.in_scripts _,rfl⟩⟩

omit [DecidableEq X] in
theorem pages_bound (rows : List (Guess h X)) : (pages rows).length ≤ rows.length * scriptBound h := by
  induction rows with
  | nil => simp [pages]
  | cons q qs ih =>
    change (q.2.1.scripts.map _ ++ pages qs).length ≤ _
    simp only [List.length_append,List.length_map,List.length_cons]
    have hd := Nat.add_le_add (Finset.le_sup (f := fun b : Shape h => b.scripts.length) (mem_univ q.2.1)) ih
    exact hd.trans_eq ((Nat.add_comm ..).trans (Nat.succ_mul qs.length (scriptBound h)).symm)

omit [DecidableEq X] in
theorem stock_and_scripts (o : X) (xs : List X) (hl : ∀ x,x ∈ xs) (hn : xs.length=Fintype.card X) :
    let ts := pages ((Executable.stock h).serial o xs)
    (∀ i : Input h X,i ∈ ts) ∧ ts.length ≤ ((Fintype.card X+2)^(degree h))*scriptBound h := by
  intro ts
  exact ⟨fun i => pages_complete _ _ ((Executable.stock h).complete o xs hl i.1) i.2,
    (pages_bound _).trans (Nat.mul_le_mul_right _ (Executable.serial_polynomial h o xs hn))⟩

#print axioms stock_and_scripts
end KiwiLean.R412.Routing.Diagram.Search
