import KiwiLean.R033.RawPrefixObservables
/-! Read any site, including one in a terminal partial cell, directly
from its own (and only its own) dyadic marked block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem single_site_read (F:FBM (1/2))(y:DyadicWorld F)(j:ℕ):
   let v:=dyadSiteEquiv.symm j
   rawRowObs F v.1 (y v.1) v.2.val=ordinaryPhysicalStream F y j:=by
  let v:=dyadSiteEquiv.symm j
  have E:dyadSiteEquiv v=j:=dyadSiteEquiv.apply_symm_apply _
  have B:ordinaryPhysicalStream F y (dyadSiteEquiv v)=dyadRawProjection F v.1 y v.2:=
    flattenDyads_site _ _ _
  rw [E] at B
  rw [B]
  change (if h:v.2.val<2^v.1*2 then interleavePair _ ((y v.1).2.1.1,(y v.1).2.2.1) ⟨v.2.val,h⟩ else 0)=_
  rw [dite_eq_left v.2.isLt]
  rfl
#print axioms single_site_read
end KiwiLean.R033
