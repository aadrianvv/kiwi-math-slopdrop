import KiwiLean.R033.SiteObservation
/-! An actual individual coefficient under the simultaneous rare signs keeps
uniformly bounded first absolute moment. This is uniform in its index and
the terminal cut, even if the coefficient law has atoms and heavy tails.
It is an estimate on the ORIGINAL coefficient, not on its Gaussian proxy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem point_coefficient_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀h:ℕ,2≤h→∀j:ℕ,j<h→∀S:Set ℝ,S.Nonempty→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a b:ℝ→ℝ,Continuous a→Continuous b→(∀t∈S,0≤a t)→(∀t∈S,0≤b t)→
    let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
    (∫z in A,|ordinaryPhysicalStream F z j| ∂W)/W.real A≤C:=by
  obtain ⟨D,d0,price⟩:=site_observation_posterior F
  refine ⟨sqrt D,Real.sqrt_pos.mpr d0,?_⟩
  intro W wp ν vp L H raw indep noise h wh j jh S ne band a b ca cb na nb
  have mem:MemLp (fun x:ℝ=>|x|) 2 ν:=by simpa only [Real.norm_eq_abs] using L.norm
  have B:=price W ν raw indep noise (fun x:ℝ=>|x|) continuous_abs.measurable abs_nonneg mem h wh j jh S ne band a b ca cb na nb
  simp only [sq_abs,H,one_mul] at B
  exact Real.le_sqrt_of_sq_le B
#print axioms point_coefficient_posterior
end KiwiLean.R033
