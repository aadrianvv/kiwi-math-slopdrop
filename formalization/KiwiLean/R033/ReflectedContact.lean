import KiwiLean.R033.PackedKacContact

/-! Anti-contact for negative signs by reflecting the entire iid law.
The coefficient law itself need not be symmetric. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem reflected_law_nonconstant (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1):
    ∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν.map (fun x=> -x)] fun _=>c):=by
  intro c e
  have me:Measurable (fun x:ℝ=> -x):=measurable_id.neg
  have H:∀ᵐ x ∂ν,-x=c:=(ae_map_iff me.aemeasurable (p:=fun x=>x=c) (measurableSet_singleton c)).mp e
  apply unit_centered_nonconstant ν H0 H2 (-c)
  filter_upwards [H] with x hx;linarith

theorem reflected_contact_ordinary {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](X:Y→ℕ→ℝ)
    (raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (I:Set ℝ)(hI:IsCompact I){d r s:ℝ}(d0:0<d)(dr:d≤r)(r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r)(s0:0≤s)(s1:s<1)(c:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^c*W.real ((fun (y:Y)(j:Fin n)=> -X y j.val) ⁻¹' kacNear n I (s^n))) atTop (𝓝 0):=by
  let ρ:=ν.map (fun x:ℝ=> -x)
  have M:Measurable (fun x:ℝ=> -x):=measurable_id.neg
  let _ :IsProbabilityMeasure ρ:=⟨by dsimp only [ρ];rw [Measure.map_apply M MeasurableSet.univ];simp⟩
  let Z:=fun (y:Y)(i:ℕ)=> -X y i
  have ev(i:ℕ):MeasurePreserving (fun y=>X y i) W ν:=
    (measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i).comp raw
  have ind:iIndepFun (fun (i:ℕ)(y:Y)=>X y i) W:=by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i=>(ev i).measurable)).2
    rw [show (fun y i=>X y i)=X by rfl,raw.map_eq]
    congr 1;funext i;exact (ev i).map_eq.symm
  have zind:iIndepFun (fun (i:ℕ)(y:Y)=>Z y i) W:=ind.comp (fun _ x=> -x) (fun _=>M)
  have zlaw(i:ℕ):MeasurePreserving (fun y=>Z y i) W ρ:=(show MeasurePreserving (fun x:ℝ=> -x) ν ρ from ⟨M,rfl⟩).comp (ev i)
  have zr:MeasurePreserving Z W (Measure.infinitePi (fun _:ℕ=>ρ)):=by
    refine ⟨Measurable.of_eval fun i=>(zlaw i).measurable,?_⟩
    rw [show Z=(fun y i=>Z y i) by rfl,zind.map_fun_eq_infinitePi_map (fun i=>(zlaw i).measurable)]
    congr 1;funext i;exact (zlaw i).map_eq
  exact packed_kac_contact_decay W ρ Z zr (reflected_law_nonconstant ν H0 H2) I hI d0 dr r1 rng s0 s1 c

#print axioms reflected_contact_ordinary
end KiwiLean.R033
