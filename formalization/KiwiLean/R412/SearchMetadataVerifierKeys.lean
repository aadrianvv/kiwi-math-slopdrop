import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchMetadataDrawing
/-! Dense, total, charged ordinal fields for the fixed verifier.
The certified lengths eliminate empty-carrier defaults; the actual machine
reads natural positions in a list and never queries equality on the host. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
open scoped Classical
noncomputable section
variable {A B:Type}
def fixedKeys (A:Type) [Fintype A]:FinBook A:=
  ⟨Finset.univ.toList,Finset.nodup_toList _,fun _=>Finset.mem_toList.mpr (Finset.mem_univ _)⟩
theorem fixedKeys_size (A:Type) [Fintype A]:(fixedKeys A).data.length=Fintype.card A := by
  simp only [fixedKeys,Finset.length_toList,Finset.card_univ]
structure DenseField (d:ℕ) (B:Type) where
  data:List B
  size:data.length=d
def freezeField (keys:FinBook A) (f:A→B):DenseField keys.data.length B :=
  ⟨keys.data.map f,List.length_map ..⟩
def DenseField.atId {d:ℕ} (a:DenseField d B) (k:ℕ) (i:Fin d):B×ℕ := by
  let v:=ordinalRead a.data i.val
  have H:i.val<a.data.length:=a.size.symm ▸ i.isLt
  have E:v.1=some (a.data[i.val]):=by simp only [v,ordinalRead_val,List.getElem?_eq_getElem H]
  exact (v.1.get (by rw [E];rfl),v.2*(k+1)+k+3)
theorem DenseField.atId_val {d:ℕ} (a:DenseField d B) (k:ℕ) (i:Fin d):
    (a.atId k i).1=a.data[i.val]'(a.size.symm ▸ i.isLt) := by
  have H:i.val<a.data.length:=a.size.symm ▸ i.isLt
  have E:(ordinalRead a.data i.val).1=some (a.data[i.val]):=by simp only [ordinalRead_val,List.getElem?_eq_getElem H]
  exact Option.some.inj ((Option.some_get _).trans E)
theorem DenseField.atId_fee {d:ℕ} (a:DenseField d B) (k:ℕ) (i:Fin d):
    (a.atId k i).2≤(3*d+2)*(k+1)+k+3 := by
  have L: (ordinalRead a.data i.val).2≤3*d+2:=(ordinalRead_cost _ _).trans (by have u:=i.isLt;omega)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ L) k) 3
theorem freezeField_exact (keys:FinBook A) (f:A→B) (k:ℕ) (i:keys.Id):
    ((freezeField keys f).atId k i).1=f (keys.equiv i) := by
  rw [DenseField.atId_val]
  change (keys.data.map f)[i.val]=f (keys.data.get i)
  rw [List.getElem_map];rfl
#print axioms DenseField.atId_fee
#print axioms freezeField_exact
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
