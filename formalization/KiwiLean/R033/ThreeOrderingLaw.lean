import KiwiLean.R033.DyadSequenceLaw
/-! Full finite original vector generated from two independently coupled
ends and an independent middle. The sites of the second ordering are
literally reversed; the middle may have 1 or 3 atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Finset
open scoped ENNReal

def endSite (n H:ℕ)(j:Fin (n+1)):Fin 3×ℕ:=
  if j.val<H then (0,j.val) else if n-j.val<H then (1,n-j.val) else (2,j.val)

theorem endSite_inj (n H:ℕ):Function.Injective (endSite n H):=by
  let recover:=fun v:Fin 3×ℕ=>if v.1=1 then n-v.2 else v.2
  have inv(i:Fin (n+1)):recover (endSite n H i)=i.val:=by
    have hi:=i.isLt
    unfold endSite
    split_ifs <;> simp [recover]
    omega
  intro i j h
  exact Fin.ext ((inv i).symm.trans ((congrArg recover h).trans (inv j)))

def wholeEndRead {X:Type*}(P:X→ℕ→ℝ)(n H:ℕ)(z:Fin 3→X)(i:Fin (n+1)):ℝ:=
  P (z (endSite n H i).1) (endSite n H i).2

theorem whole_end_iid {X:Type*}[MeasurableSpace X](W:Measure X)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](P:X→ℕ→ℝ)
    (raw:MeasurePreserving P W (Measure.infinitePi (fun _:ℕ=>ν)))(n H:ℕ):
    MeasurePreserving (wholeEndRead P n H) (Measure.pi (fun _:Fin 3=>W))
      (Measure.pi (fun _:Fin (n+1)=>ν)):=by
  let ρ:=Measure.infinitePi (fun _:ℕ=>ν)
  let μ:=Measure.infinitePi (fun _:Fin 3×ℕ=>ν)
  let p:=fun (z:Fin 3→X)(i:Fin 3)=>P (z i)
  have mp:MeasurePreserving p (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin 3=>ρ)):=
    measurePreserving_pi (fun _:Fin 3=>W) (fun _:Fin 3=>ρ) (fun _=>raw)
  let e:=MeasurableEquiv.curry (Fin 3) ℕ ℝ
  have me:MeasurePreserving e.symm (Measure.pi (fun _:Fin 3=>ρ)) μ:=by
    constructor
    · exact e.symm.measurable
    · simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry_symm (fun (_:Fin 3) (_:ℕ)=>ν)
  let f:=fun (z:Fin 3×ℕ→ℝ)(i:Fin (n+1))=>z (endSite n H i)
  have mv:Measurable f:=Measurable.of_eval (fun j=>measurable_pi_apply _)
  have nd:iIndepFun (fun (j:Fin 3×ℕ)(ω:Fin 3×ℕ→ℝ)=>ω j) μ:=
    iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  have joint:= (nd.precomp (g:=endSite n H) (endSite_inj n H)).hasLaw_pi
    (fun i=>(measurePreserving_eval_infinitePi (fun _:Fin 3×ℕ=>ν) (endSite n H i)).hasLaw)
  have MF:MeasurePreserving f μ (Measure.pi (fun _:Fin (n+1)=>ν)):=⟨mv,joint.map_eq⟩
  exact MF.comp (me.comp mp)
#print axioms whole_end_iid
end KiwiLean.R033