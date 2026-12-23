import KiwiLean.R412.SearchMetadataVerifierKeys
import KiwiLean.R412.SearchMetadataOrdinalForms
/-! Charged finite tabulation, followed by charged ordinal address
fetches. Neither the callbacks nor the table scan are deemed free.
The domain size can be drawn from a paid length register. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
variable {B:Type}
def tabDense (d k:ℕ) (f:Fin d→B×ℕ):DenseField d B×ℕ := by
  let r:=physicalRange d;let v:=writeRows k f r.1
  have E:v.1.length=d:=by rw [show v.1=r.1.map (fun x=>(f x).1) from writeRows_val ..,
                                List.length_map,show r.1=List.finRange d from physicalRange_val _,List.length_finRange]
  exact (⟨v.1,E⟩,r.2*(k+1)+v.2+k+5)
def tabBill (d k c:ℕ):=8*(d+1)^2*(k+1)+writeCost k d c+k+5
theorem tabDense_read (d k:ℕ) (f:Fin d→B×ℕ) (u:ℕ) (i:Fin d):
    ((tabDense d k f).1.atId u i).1=(f i).1 := by
  rw [DenseField.atId_val]
  have V:(tabDense d k f).1.data=(List.finRange d).map (fun i=>(f i).1):=by
    change (writeRows k f (physicalRange d).1).1=_
    rw [writeRows_val,physicalRange_val]
  simp [V]
theorem tabDense_fee (d k:ℕ) (f:Fin d→B×ℕ) (c:ℕ) (C:∀i,(f i).2≤c):
    (tabDense d k f).2≤tabBill d k c := by
  have W:=writeRows_fee k f (physicalRange d).1 c (fun i _=>C i)
  rw [physicalRange_val,List.length_finRange] at W
  change (physicalRange d).2*(k+1)+(writeRows k f (physicalRange d).1).2+k+5≤_
  rw [physicalRange_val]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (physicalRange_cost d)) W) k) 5
#print axioms tabDense_read
#print axioms tabDense_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
