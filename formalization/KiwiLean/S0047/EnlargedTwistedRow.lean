import KiwiLean.S0047.EnlargedTwistedDetection
import OAI.RepresentationTheory.Saxl.StaircaseTensor

/-! Evaluation of an actual sign-intertwiner at a transpose row word is a
nonzero scalar times the *original* polytabloid dot product. The alternating
line is identified in the genuine tabloid module, not postulated. -/
namespace KiwiLean.S0047.BottomDetect
noncomputable section
open OAI.Saxl Finset
variable {n:ℕ} {μ:YoungDiagram}

def plank (a s:Tableau n μ) : Specht a := ⟨polytabloid s,polytabloid_mem_all a s⟩

lemma alt_rank_one (a s:Tableau n μ) (x:Specht a) :
    columnAlt s x.val=dotProduct x.val (polytabloid s) • polytabloid s :=by
  have hx:x.val∈spechtSub s:=by rw [←spechtSub_tableau_independent a s];exact x.property
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (columnAlt_tabloid s (spechtSub_le_tabloidSub s hx))
  have ee:=congrFun hc (rowWord s)
  rw [Pi.smul_apply,polytabloid_rowWord,smul_eq_mul,mul_one,columnAlt_coefficient] at ee
  rw [←hc,←ee]

/-- The nonzero scalar can be chosen independently of the input vector. -/
theorem twisted_row_dot (a s t:Tableau n μ) (J:(spechtRep a).Equiv (signTwist (spechtRep a)))
    (fixed:∀g:columnGroup s,rowWord t ∘ g.val=rowWord t) :
    ∃ c:ℂ,c≠0 ∧ ∀x:Specht a,(J x).val (rowWord t)=c*dotProduct x.val (polytabloid s) :=by
  classical
  let :=Fintype.ofFinite (columnGroup s)
  let L : Module.Dual ℂ (Specht a) := ((LinearMap.proj (rowWord t)).comp (spechtSub a).toSubmodule.subtype).comp J.toLinearEquiv.toLinearMap
  have alt (g:columnGroup s) (x:Specht a):L (spechtRep a g.val x)=signC g.val*L x:=by
    have H:=LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g.val) x
    change J (spechtRep a g.val x)=signC g.val • spechtRep a g.val (J x) at H
    change (J (spechtRep a g.val x)).val (rowWord t)=_
    rw [H]
    change signC g.val * (J x).val (rowWord t ∘ g.val)=_
    rw [fixed]
    rfl
  let N:ℂ:=Fintype.card (columnGroup s)
  have N0:N≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have main (x:Specht a): N*L x=dotProduct x.val (polytabloid s) * L (plank a s) :=by
    let V : Specht a:=∑g:columnGroup s,signC g.val • spechtRep a g.val x
    have val:V.val=columnAlt s x.val:=by
      change (∑g:columnGroup s,signC g.val • spechtRep a g.val x:Specht a).val=_
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower, columnAlt,LinearMap.sum_apply,LinearMap.smul_apply]
      rfl
    have E:V=dotProduct x.val (polytabloid s) • plank a s:=Subtype.ext (val.trans (alt_rank_one a s x))
    calc
      _ = L V:=by simp only [V,map_sum,map_smul,alt,smul_eq_mul,←mul_assoc,signC_mul_self,one_mul,sum_const,card_univ,nsmul_eq_mul,N]
      _ = _:=by rw [E,map_smul,smul_eq_mul]
  have V1:L (J.symm (plank a t))=1:=by
    change (J (J.symm (plank a t))).val (rowWord t)=1
    rw [J.apply_symm_apply];exact polytabloid_rowWord t
  have nz:L (plank a s)≠0:=by
    intro h;have M:=main (J.symm (plank a t));rw [V1,mul_one,h,mul_zero] at M;exact N0 M
  refine ⟨L (plank a s)/N,div_ne_zero nz N0,fun x=>?_⟩
  change L x=_
  field_simp [N0]
  linear_combination main x

#print axioms twisted_row_dot
end
end KiwiLean.S0047.BottomDetect
