import KiwiLean.R404.Dec23GPSFoldedClocks

/-! All sites and *all signed near-critical times* on the same coupling.
After observing the complete critical field, the residual folded marks
are a fresh independent spatial uniform field. Along a positive-time
window they supply independent first activations on all candidate sites,
including dummy attempts on sites already open; the negative-time
process uses the same clocks with the reverse inequality. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

def splitField (m : Marks) : Config × Marks := (configuration half m,fun i => folded (m i))

theorem physical_split_field : MeasurePreserving splitField markLaw ((siteLaw half).prod markLaw) := by
  let V := (volume : Measure Bias)
  let double := Measure.infinitePi (fun _ : Site => V.prod V)
  let joint := Measure.infinitePi (fun _ : Site => (bern half).prod V)
  let unzip (w : Site → Bool × Bias) : Config × Marks := (fun i => (w i).1,fun i => (w i).2)
  have un : Measurable unzip := (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
    (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
  have Z : MeasurePreserving (fun w : Marks × Marks => fun i => (w.1 i,w.2 i)) (markLaw.prod markLaw) double :=
    GPSLayers.zip (fun _ : Site => V) (fun _ : Site => V)
  let recolor := Prod.map (threshold half) (@id Bias)
  have row : MeasurePreserving recolor (V.prod V) ((bern half).prod V) :=
    (measurePreserving_threshold half).prod (MeasurePreserving.id V)
  have F : MeasurePreserving (fun w : Site → Bias × Bias => fun i => recolor (w i)) double joint := by
    refine ⟨Measurable.of_eval (fun i => row.measurable.comp (measurable_pi_apply i)),?_⟩
    change (Measure.infinitePi _).map (fun w : Site → Bias × Bias => fun i => recolor (w i)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => row.measurable),row.map_eq]
  have U : MeasurePreserving unzip joint ((siteLaw half).prod markLaw) := by
    refine ⟨un,?_⟩
    rw [← (F.comp Z).map_eq,Measure.map_map un (F.comp Z).measurable]
    exact ((measurePreserving_configuration half).prod (MeasurePreserving.id markLaw)).map_eq
  have P : MeasurePreserving (fun m : Marks => fun i => foldedPair (m i)) markLaw joint := by
    refine ⟨Measurable.of_eval (fun i => folded_pair_preserving.measurable.comp (measurable_pi_apply i)),?_⟩
    unfold markLaw
    rw [Measure.infinitePi_map_pi _ (fun _ => folded_pair_preserving.measurable),folded_pair_preserving.map_eq]
  exact U.comp P

def signedStep (r : ℝ) (hr : 0≤r) (w : Config × Marks) (t : ℝ) (i : Site) : Bool :=
  if neg : t<0 then w.1 i && decide (activatedBias r (-t) hr (by linarith) ≤ w.2 i)
  else w.1 i || threshold (activatedBias r t hr (le_of_not_gt neg)) (w.2 i)

theorem process_from_split (r : ℝ) (hr : 0≤r) (m : Marks) (t : ℝ) :
    process r hr m t = signedStep r hr (splitField m) t := by
  funext i
  by_cases neg : t<0
  · have expLE := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr neg.le)
    simp only [signedStep,dite_eq_left neg,splitField,process,configuration,threshold]
    change decide ((m i).val ≤ rawBias r t) = _
    rw [rawBias,ite_eq_left neg]
    change decide ((m i).val ≤ Real.exp (r*t)/2) =
      (decide ((m i).val≤1/2) && decide (1-Real.exp (-(r*(-t))) ≤ |2*(m i).val-1|))
    rw [mul_neg,neg_neg]
    by_cases h : (m i).val≤1/2
    · simp only [h,decide_true,Bool.true_and]
      rw [abs_of_nonpos (by linarith only [h])]
      congr 1; apply propext; constructor <;> intro H <;> linarith
    · simp only [h,decide_false,Bool.false_and]
      exact decide_eq_false (by linarith)
  · have expLE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (not_lt.mp neg)))
    simp only [signedStep,dite_eq_right neg,splitField,process,configuration,threshold]
    change decide ((m i).val ≤ rawBias r t) = _
    rw [rawBias,ite_eq_right neg]
    change decide ((m i).val ≤ 1-Real.exp (-(r*t))/2) =
      (decide ((m i).val≤1/2) || decide (|2*(m i).val-1| ≤ 1-Real.exp (-(r*t))))
    by_cases h : (m i).val≤1/2
    · simp only [h,decide_true,Bool.true_or]
      exact decide_eq_true (by linarith)
    · simp only [h,decide_false,Bool.false_or]
      rw [abs_of_nonneg (by linarith only [h])]
      congr 1; apply propext; constructor <;> intro H <;> linarith

#print axioms physical_split_field
#print axioms process_from_split
end KiwiLean.R404.Triangular.GPSMarks
