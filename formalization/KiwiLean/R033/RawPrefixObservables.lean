import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.PrefixCutGeometry
/-! Read any finite prefix as a Borel observation of precisely its first
dyadic blocks. This includes arbitrary non-dyadic prefix size and a final
partially sampled row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem cover_mono:Monotone prefixCover:=by
  intro a b ab
  by_contra! h
  exact (not_lt.mpr ((ab.trans (prefixCover_large b)))) (prefixCover_min h)

theorem site_index_lt {s k:ℕ}(h:s<firstDyadSite k):(dyadSiteEquiv.symm s).1<k:=by
  let v:=dyadSiteEquiv.symm s
  have E:firstDyadSite v.1+v.2.val=s:=dyadSiteEquiv.apply_symm_apply _
  by_contra! H
  have t:=firstDyad_strict.monotone H
  change firstDyadSite k≤firstDyadSite v.1 at t
  omega

def firstRowsTest (m H:ℕ)(hm:m≤H):Fin m→{j:Fin (prefixCover H)//¬prefixCover m≤j.val}:=
  fun j=>
    let v:=dyadSiteEquiv.symm j.val
    have h:v.1<prefixCover m:=site_index_lt (j.isLt.trans_le (prefixCover_large m))
    ⟨⟨v.1,h.trans_le (cover_mono hm)⟩,not_le.mpr h⟩

def rowSiteRead {m H:ℕ}(hm:m≤H)
  (z:{j:Fin (prefixCover H)//¬prefixCover m≤j.val}→ℕ→ℝ)(j:Fin m):ℝ:=
  z (firstRowsTest m H hm j) (dyadSiteEquiv.symm j.val).2.val

theorem rowSiteRead_meas {m H:ℕ}(hm:m≤H):Measurable (rowSiteRead hm):=
  Measurable.of_eval (fun j=>(measurable_pi_apply (dyadSiteEquiv.symm j.val).2.val).comp (measurable_pi_apply (firstRowsTest m H hm j)))

def rawRowObs (F:FBM (1/2))(i:ℕ)(w:SignBlock F (2^i))(j:ℕ):ℝ:=
  if h:j<(2^i)*2 then interleavePair _ (w.2.1.1,w.2.2.1) ⟨j,h⟩ else 0

theorem rawRowObs_meas (F:FBM (1/2))(i:ℕ):Measurable (rawRowObs F i):=by
  apply Measurable.of_eval
  intro j
  by_cases h:j<(2^i)*2
  · simp only [rawRowObs,dite_eq_left h]
    have m:Measurable (fun w:SignBlock F (2^i)=>(w.2.1.1,w.2.2.1)):=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
       (measurable_fst.comp (measurable_snd.comp measurable_snd))
    exact (measurable_pi_apply (⟨j,h⟩:Fin ((2^i)*2))).comp (((interleave_iid_law _ (Measure.dirac 0)).measurable).comp m)
  · simp only [rawRowObs,dite_eq_right h];exact measurable_const

theorem rowSiteRead_actual (F:FBM (1/2)){m H:ℕ}(hm:m≤H)(z:DyadicWorld F):
   rowSiteRead hm (fun i=>rawRowObs F i.val.val (z i.val.val))=
    fun j:Fin m=>ordinaryPhysicalStream F z j.val:=by
  funext j
  let v:=dyadSiteEquiv.symm j.val
  have E:dyadSiteEquiv v=j.val:=dyadSiteEquiv.apply_symm_apply _
  have B:ordinaryPhysicalStream F z (dyadSiteEquiv v)=dyadRawProjection F v.1 z v.2:=
    flattenDyads_site _ _ _
  rw [E] at B
  rw [B]
  change (if h:v.2.val<2^v.1*2 then interleavePair _ ((z v.1).2.1.1,(z v.1).2.2.1) ⟨v.2.val,h⟩ else 0)=_
  rw [dite_eq_left v.2.isLt]
  rfl
#print axioms rowSiteRead_actual
end KiwiLean.R033
