import KiwiLean.R412.SearchTapeLexSweep
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m:ℕ}
attribute [local irreducible] minWord ExactLP.minimize unitWord
theorem selectWords_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (c : TapeRow m) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (co : c.ok) :
    (selectWords ps s c).1.ok ∧ (selectWords ps s c).1.point=ExactLP.select P (ps.map Prod.fst) s c.point := by
  let v:=minWord ps [] c s
  have em : fitBank ([] : List (Inequality m)) := by simp [fitBank]
  obtain ⟨V,vr⟩:=minWord_read P ps [] c s base ok em co
  have one : fitBank [⟨v.1,c⟩] := by simp only [fitBank,List.mem_singleton]; rintro x rfl; exact ⟨V,co⟩
  obtain ⟨_,O,A⟩:=sweepWords_state P ps _ s base ok one (List.finRange m)
  have val:v.1.read=ExactLP.minimize P (ps.map Prod.fst) s [] c.point:=vr
  have lock:([⟨v.1,c⟩]:List (Inequality m)).map entered=[(c.point,ExactLP.minimize P (ps.map Prod.fst) s [] c.point)]:=
    congrArg (fun y:ℚ=>[(c.point,y)]) val
  constructor
  · intro j; unfold selectWords; rw [fetch_tabulate]; exact pickWord_ok _ _ O
  funext j; unfold selectWords TapeRow.point; rw [fetch_tabulate]
  exact (A j).trans (congrArg (fun l=>ExactLP.sweep P (ps.map Prod.fst) s (List.finRange m) l j) lock)

#print axioms selectWords_read
end KiwiLean.R412.BitWork
