import KiwiLean.S0047.FiniteClassListEnergy
import KiwiLean.S0047.SmallHookLift
namespace KiwiLean.S0047.TwelveFour
open Finset
noncomputable section
def term (t:List ℕ) (p:Bool) (v:List ℕ):ℤ :=
  let u:=rowCutType v
  (classSize 12 u : ℤ)*twiceSignedRow p (fun w=>fastSmallChar 2 [6,4,2] (quickFullRows 12 w)) u * fastSmallChar 2 t (quickFullRows 12 u)
theorem ordered (t:List ℕ) (p:Bool) : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] t p =
    ((quickPartitionRows 12 12).map (term t p)).sum :=by
  unfold quickRowNumerator correlation
  rw [List.sum_toFinset _ (quickCut_nodup 12),List.map_map];rfl
end
end KiwiLean.S0047.TwelveFour
