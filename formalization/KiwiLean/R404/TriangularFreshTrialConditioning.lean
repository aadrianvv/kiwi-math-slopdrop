import KiwiLean.R404.TriangularFreshTrialProbability
import KiwiLean.R404.ReservoirTrials

/-! R404: actual fresh trial cylinders under an exterior-only
representative condition are independent and keep their original
one-strip probabilities. The elementary Chernoff estimate then
applies without a conditional independence premise. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

section Fresh

variable {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1)
    (D : ι → Set Site) (hD : Pairwise (Disjoint on D))

def exteriorTrialRecord (T : Set (maskBlock D (none : Option ι) → Bool)) : Set Config :=
  (infiniteSiteDissection (maskEquiv D hD)) ⁻¹' (T ×ˢ univ)

def freshTrialEvent (E : (i : ι) → Set (D i → Bool)) (i : ι) : Set Config :=
  readColors (D i) ⁻¹' E i

theorem measurePreserving_cond_freshBlocks
    {T : Set (maskBlock D (none : Option ι) → Bool)} (hT : MeasurableSet T)
    (hpos : siteLaw p (exteriorTrialRecord D hD T) ≠ 0) :
    MeasurePreserving (fun ω => (infiniteSiteDissection (maskEquiv D hD) ω).2)
      (siteLaw p)[|exteriorTrialRecord D hD T]
      (Measure.pi fun i => colorsOnLaw (D i) p) := by
  let ν := fun _ : Site => bernoulliMeasure true false p
  let μe := Measure.infinitePi
    (fun _ : maskBlock D (none : Option ι) => bernoulliMeasure true false p)
  let μi := fun i : ι => Measure.infinitePi
    (fun _ : maskBlock D (some i) => bernoulliMeasure true false p)
  have hmp : MeasurePreserving (infiniteSiteDissection (maskEquiv D hD)) (siteLaw p)
      (μe.prod (Measure.pi μi)) := measurePreserving_infiniteSiteDissection ν (maskEquiv D hD)
  have he : siteLaw p (exteriorTrialRecord D hD T) = μe T := by
    rw [exteriorTrialRecord, ← Measure.map_apply hmp.measurable (hT.prod MeasurableSet.univ),
      hmp.map_eq,Measure.prod_prod,measure_univ,mul_one]
  exact infiniteSite_hidden_product_law ν (maskEquiv D hD) hT (he ▸ hpos)

theorem conditional_freshTrial_measureReal
    {T : Set (maskBlock D (none : Option ι) → Bool)} (hT : MeasurableSet T)
    (hpos : siteLaw p (exteriorTrialRecord D hD T) ≠ 0)
    (E : (i : ι) → Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i)) (i : ι) :
    ((siteLaw p)[|exteriorTrialRecord D hD T]).real (freshTrialEvent D E i) =
      (colorsOnLaw (D i) p).real (E i) := by
  let μi := fun i : ι => Measure.infinitePi (fun _ : D i => bernoulliMeasure true false p)
  have h := (measurePreserving_eval μi i).comp (measurePreserving_cond_freshBlocks p D hD hT hpos)
  change MeasurePreserving (readColors (D i)) (siteLaw p)[|exteriorTrialRecord D hD T]
    (colorsOnLaw (D i) p) at h
  rw [freshTrialEvent, ← map_measureReal_apply h.measurable (hE i),h.map_eq]

theorem conditional_freshTrial_independent
    {T : Set (maskBlock D (none : Option ι) → Bool)} (hT : MeasurableSet T)
    (hpos : siteLaw p (exteriorTrialRecord D hD T) ≠ 0)
    (E : (i : ι) → Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i)) :
    iIndepSet (freshTrialEvent D E) (siteLaw p)[|exteriorTrialRecord D hD T] := by
  have hΦ := measurePreserving_cond_freshBlocks p D hD hT hpos
  let X (i : ι) := (E i).indicator (fun _ => (1 : ℕ))
  have hm (i) : Measurable (X i) := measurable_const.indicator (hE i)
  let _ : IsProbabilityMeasure (siteLaw p)[|exteriorTrialRecord D hD T] :=
    cond_isProbabilityMeasure hpos
  let μi := fun i : ι => Measure.infinitePi (fun _ : D i => bernoulliMeasure true false p)
  change MeasurePreserving _ _ (Measure.pi μi) at hΦ
  have hi := iIndepFun_pullback hΦ (fun i => (hm i).comp (measurable_pi_apply i))
    (iIndepFun_pi (fun i => (hm i).aemeasurable))
  have he (i : ι) : (fun ω => X i ((infiniteSiteDissection (maskEquiv D hD) ω).2 i)) ⁻¹'
      ({1} : Set ℕ) = freshTrialEvent D E i := by
    ext ω
    change X i (readColors (D i) ω) = 1 ↔ readColors (D i) ω ∈ E i
    by_cases h : readColors (D i) ω ∈ E i <;> simp [X,h]
  apply (iIndepSet_iff_meas_biInter
    (fun i => (hE i).preimage (Measurable.of_eval fun x => measurable_pi_apply x.val))).mpr
  intro F
  change (siteLaw p)[|exteriorTrialRecord D hD T] (⋂ i ∈ F, freshTrialEvent D E i) =
    ∏ i ∈ F, (siteLaw p)[|exteriorTrialRecord D hD T] (freshTrialEvent D E i)
  simpa only [Function.comp_def,he] using hi.measure_inter_preimage_eq_mul F (sets := fun _ => {1})
    (fun _ _ => measurableSet_singleton (1 : ℕ))

/-- Lower-tail estimate for actual upper-strip Bernoulli test events,
weighted by the outside-reading representative. -/
theorem conditional_freshTrial_lower_tail
    {T : Set (maskBlock D (none : Option ι) → Bool)} (hT : MeasurableSet T)
    (E : (i : ι) → Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i))
    {c : ℝ} (hc : ∀ i, c ≤ (colorsOnLaw (D i) p).real (E i)) :
    (siteLaw p).real
      (exteriorTrialRecord D hD T ∩ {ω | trialCount (freshTrialEvent D E) ω ≤ (c/2)*(Fintype.card ι)})
      ≤ (siteLaw p).real (exteriorTrialRecord D hD T) *
        Real.exp (-(attachmentRate*c*(Fintype.card ι))) := by
  have hrecord : MeasurableSet (exteriorTrialRecord D hD T) :=
    (hT.prod MeasurableSet.univ).preimage
      (measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p)
        (maskEquiv D hD)).measurable
  apply conditional_trial_lower_tail hrecord
    (fun i => (hE i).preimage (Measurable.of_eval fun x => measurable_pi_apply x.val))
    (conditional_freshTrial_independent p D hD hT · E hE) ?_ subset_rfl
  intro i hpos
  change c ≤ ((siteLaw p)[|exteriorTrialRecord D hD T]).real (freshTrialEvent D E i)
  rw [conditional_freshTrial_measureReal p D hD hT hpos E hE i]
  exact hc i

end Fresh

#print axioms conditional_freshTrial_measureReal
#print axioms conditional_freshTrial_lower_tail

end KiwiLean.R404.Triangular
