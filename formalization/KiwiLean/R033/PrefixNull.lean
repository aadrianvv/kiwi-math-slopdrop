import KiwiLean.R033.PrefixResampling
/-! Stationary prefix refresh transfers ordinary conditional null sets,
even when the admissible mass depends on the suffix and has no uniform
lower bound. It suffices that the admissible mass is a.s. positive. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal MeasureTheory
theorem prefix_section_null {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P:Measure (X×Y))(γ:Measure X) [IsFiniteMeasure P] [IsProbabilityMeasure γ]
    {A S:Set (X×Y)} (ma:MeasurableSet A)(ms:MeasurableSet S)
    (inv:(prefixUpdateKernel γ A) ∘ₘ P=P)
    (positive:∀ᵐ z ∂P,γ {u|(u,z.2)∈A}≠0)
    (null:∀ᵐ z ∂P,γ {u|(u,z.2)∈S}=0):P S=0:=by
  let Q:=P.prod γ
  let a:=prefixCandidate ⁻¹' A
  let J:=a∩prefixCandidate ⁻¹' S
  let T:=a∩Prod.fst ⁻¹' S
  have mj:MeasurableSet J:=(prefixCandidate_meas ma).inter (prefixCandidate_meas ms)
  have old:Q.real J=Q.real T:=prefix_accept_balance P γ ma ms inv
  have nj:Q J=0:=by
    change P.prod γ J=0
    rw [Measure.prod_apply mj]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [null] with z h
    exact measure_mono_null (fun _ hx=>hx.2) h
  have nt:Q T=0:=(measureReal_eq_zero_iff).1 (old.symm.trans ((measureReal_eq_zero_iff).2 nj))
  have no:∀ᵐ p ∂Q,p∉T:=measure_eq_zero_iff_ae_notMem.mp nt
  have nu:=Measure.ae_ae_of_ae_prod no
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [nu,positive] with z hn hp
  intro hz
  change z∈S at hz
  apply hp
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hn] with u hu
  exact fun h=>hu ⟨h,hz⟩
#print axioms prefix_section_null
end KiwiLean.R033
