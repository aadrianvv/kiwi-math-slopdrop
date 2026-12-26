import KiwiLean.R007.DurfeeEquiv
import KiwiLean.R007.DurfeeArea
import KiwiLean.R007.ThinArrays
/-! An actual integer partition of n, with arbitrary repeated parts, is
equivalent to a Durfee side together with two integer arrays of exact total weight n. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
abbrev ArrayPair (d:ℕ) := (Fin d→ℕ) × (Fin d→ℕ)
def sideArrays (d:ℕ) : {μ:YoungDiagram // side μ=d} ≃ ArrayPair d :=
  (fixedSideEquiv d).trans (Equiv.prodCongr (thinArrayEquiv d) (thinArrayEquiv d))
def sizeOfArrays (d:ℕ)(v:ArrayPair d):ℕ:=d^2+arrayMass v.1+arrayMass v.2
@[simp] theorem size_arrays_inv (d:ℕ)(v:ArrayPair d):
    ((sideArrays d).symm v).val.card=sizeOfArrays d v := by
  change (glue d (arrayShape v.1) (arrayShape v.2)).card=_
  rw [glue_card,arrayShape_card,arrayShape_card]; rfl
@[simp] theorem size_arrays_forward (d:ℕ)(u:{μ:YoungDiagram // side μ=d}):
    sizeOfArrays d (sideArrays d u)=u.val.card:=by
  rw [←size_arrays_inv,Equiv.symm_apply_apply]
abbrev SidePartition (n d:ℕ):= {p:Nat.Partition n // side (ofPartition p)=d}
def partitionSection (n d:ℕ): SidePartition n d ≃ {u:{μ:YoungDiagram // side μ=d} // u.val.card=n} where
  toFun p:=⟨⟨ofPartition p.val,p.property⟩,card_ofPartition _⟩
  invFun u:=⟨u.val.val.toPartition u.property,by simpa only [ofPartition_toPartition] using u.val.property⟩
  left_inv p:=Subtype.ext (toPartition_ofPartition (p:=p.val))
  right_inv u:=Subtype.ext (Subtype.ext (ofPartition_toPartition u.property))
def sizedSideArrays (n d:ℕ) : SidePartition n d ≃ {v:ArrayPair d // sizeOfArrays d v=n} :=
  (partitionSection n d).trans ((sideArrays d).subtypeEquiv (p:=fun u=>u.val.card=n)
    (q:=fun v=>sizeOfArrays d v=n) (fun u=>by rw [size_arrays_forward]))
def partitionArrays (n:ℕ) : Nat.Partition n ≃ Σ d, {v:ArrayPair d // sizeOfArrays d v=n} :=
  (Equiv.sigmaFiberEquiv (fun p:Nat.Partition n=>side (ofPartition p))).symm.trans
    (Equiv.sigmaCongrRight (sizedSideArrays n))
#print axioms sizedSideArrays
#print axioms partitionArrays
end KiwiLean.R007
