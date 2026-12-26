import KiwiLean.R007.EndCapRawLaw
/-! Exact joint law for arbitrary raw endpoint marks and every monitored
central coordinate, even when the mark depends on the horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
def capTest {ι κ:Type} (T r:ℝ) (t k:ι→ℝ):Set (((κ⊕Bool)→ℝ)×(ι→ℝ)) :=
  {z|∀i,capPredict T r (t i) z.1+z.2 i≤k i}
theorem measurable_cap_test {ι κ:Type} [Countable ι] (T r:ℝ) (t k:ι→ℝ):
    MeasurableSet (@capTest ι κ T r t k):=by
  simp only [capTest,ofPred_forall];apply MeasurableSet.iInter;intro i
  apply measurableSet_le _ measurable_const
  unfold capPredict;fun_prop

theorem marked_cap_test_law {Ω ι κ:Type} [MeasurableSpace Ω] [Countable ι] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T r:ℝ} (hr:0≤r) (t k:ι→ℝ) (u:κ→Driving) (ht:∀ i,t i∈Icc r (T-r))
    (hu:∀i,sheetSupported (capSupport T r) (u i)) {S:Set ((κ⊕Bool)→ℝ)} (ms:MeasurableSet S) :
    let L:=sheetRead J (capArgs T r u);let R:=sheetRead J (fun i=>packetLoad r (T-r) (t i))
    P ((L ⁻¹' S) ∩ {w|∀i,J (interior T (t i)) w≤k i}) =
      ((P.map L).prod (P.map R)) ((Prod.fst ⁻¹' S) ∩ capTest T r t k) := by
  intro L R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  rw [←cap_joint_law law T r t u hu]
  change _=((P.map (fun w=>(L w,R w))) _)
  rw [Measure.map_apply (ml.prodMk mr) ((measurable_fst ms).inter (measurable_cap_test T r t k))]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun i=>cap_coordinates_ae J u hr (ht i).1 (ht i).2)] with w h
  apply propext
  change (L w∈S ∧ ∀i,J (interior T (t i)) w≤k i) ↔
         (L w∈S ∧ ∀i,capPredict T r (t i) (L w)+R w i≤k i)
  exact and_congr_right fun _=>forall_congr' fun i=>by rw [show capPredict T r (t i) (L w)+R w i=J (interior T (t i)) w from h i]
#print axioms marked_cap_test_law
end KiwiLean.R007.Gaussian
