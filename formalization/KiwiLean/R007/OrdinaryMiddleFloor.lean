import KiwiLean.R007.ActualCoupledMiddle
import Mathlib.MeasureTheory.Measure.Prod
/-! Remove the abstract dominated marginal in the actual whole-sheet
experiment. Any outside law of auxiliary data independent *before* retaining
remains on the space, and the conclusion is a lower bound for the ordinary
(unretained) physical middle, not another Gaussian conditional estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal

theorem retained_fst_event {Ω X:Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P:Measure Ω)[IsFiniteMeasure P](V:Measure X)[IsProbabilityMeasure V]
    (A:Set Ω)(ma:MeasurableSet A)(F:Set Ω):
    ((P.restrict A).prod V).real (Prod.fst ⁻¹' F)=P.real (A∩F):=by
  change (((P.restrict A).prod V) (Prod.fst ⁻¹' F)).toReal=(P (A∩F)).toReal
  rw [show (Prod.fst ⁻¹' F:Set (Ω×X))=F×ˢuniv by ext; simp,Measure.prod_prod,
      Measure.restrict_apply' ma,measure_univ,mul_one,inter_comm F A]

theorem ordinary_middle_floor {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{X:Type}[MeasurableSpace X](V:Measure X)[IsProbabilityMeasure V]
      (U:ℝ→Ω→ℝ)(Y:ℝ→Ω×X→ℝ)(b:ℝ→ℝ){T q E D W:ℝ}{j:ℕ},
      1≤T→0<q→q<1→0<E→0≤D→(D+E)*q^j≤1/2→
      (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
      (∀t∈Icc 0 T,J (interior T t)=ᵐ[P] U t)→Continuous b→
      (∀t∈Icc 0 T,0≤b t ∧ b t≤D*q^⌊endDepth T t⌋₊)→
      let A:={w|∀t∈Icc 0 T,U t w≤b t}
      MeasurableSet A→
      let Q:=(P.restrict A).prod V
      Q.real (deepWitness T j (fun t z=>E*q^⌊endDepth T t⌋₊<abs (Y t z-U t z.1)))≤W*P.real A →
      (1-(C*(D+E)*q^j/(1-q)+W))*P.real A≤
        (P.prod V).real (deepWitness T j (fun t z=>0<Y t z))ᶜ:=by
  obtain ⟨C,c0,S⟩:=actual_coupled_middle law
  refine ⟨C,c0,?_⟩;intro X _ V _ U Y b T q E D W j T1 q0 q1 Ep D0 small m cont rep mb bound A ma Q tail
  let B:=deepWitness T j (fun t z=>0<Y t z)
  have Dm(F:Set Ω):Q.real (Prod.fst ⁻¹' F)≤1*P.real (A∩F):=by
    simp only [one_mul];exact (retained_fst_event P V A ma F).le
  have Bp:=S Q Prod.fst U Y b T1 q0 q1 Ep D0 zero_le_one small m cont rep mb bound Dm tail
  change Q.real B≤_ at Bp
  rw [one_mul] at Bp
  have zu:Q.real univ=P.real A:=by
    simpa only [preimage_univ,inter_univ] using retained_fst_event P V A ma univ
  have weak:Q.real Bᶜ≤(P.prod V).real Bᶜ:=by
    change (((P.restrict A).prod V) Bᶜ).toReal≤_
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ENNReal.toReal_mono (measure_ne_top (P.prod V) _) (Measure.restrict_le_self _)
  have cap:Q.real univ≤Q.real B+Q.real Bᶜ:=by simpa only [union_compl_self] using measureReal_union_le (μ:=Q) B Bᶜ
  rw [zu] at cap
  linarith only [Bp,cap,weak]

#print axioms ordinary_middle_floor
end KiwiLean.R007.Gaussian
