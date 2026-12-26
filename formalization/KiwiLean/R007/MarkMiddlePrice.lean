import KiwiLean.R007.MarkedTrace
import KiwiLean.R007.MarkedFuture
import KiwiLean.R007.MarkCoordinates
/-! A genuinely two-sided endpoint-mark identity. All dependence across the middle goes through its two actual endpoint states. Neither the sampled middle event nor the two marks must be monotone, positive-mass, independent, or cylindrical in a fixed finite set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  [Add S] [MeasurableAdd₂ S] {Z : ℝ → Ω → S}

private theorem left_middle_price {ι : Type} [Countable ι] (hm : MarkovState Z P)
    (hs : StationaryState Z P) (hZ : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P)
    {t : ℝ} (ht : 0≤t) (r : ι → ℝ) (hr : ∀ i, 0≤r i) {C : Set (ι → S)} (hc : MeasurableSet C)
    {A : Set (Prior S)} (ha : MeasurableSet A) {v : S → ℝ≥0∞} (hv : Measurable v) :
    let L := prior Z 0 ⁻¹' A
    let M := (fun w i => Z (r i) w) ⁻¹' C
    (∫⁻ w in L ∩ M, v (Z t w) ∂P) =
      ∫⁻ w in M, pastPrice P μ Z 0 A (Z 0 w) * v (Z t w) ∂P := by
  let q : Option ι → ℝ := Option.elim' t r
  let R : (Option ι → S) → ι → S := fun y i => y (some i)
  let U := R ⁻¹' C
  let F : (Option ι → S) → ℝ≥0∞ := U.indicator (fun y => v (y none))
  have qpos (j : Option ι) : 0≤q j := by cases j with | none => exact ht | some i => exact hr i
  have uMeas : MeasurableSet U := (Measurable.of_eval (fun _ => measurable_pi_apply _)) hc
  have mF : Measurable F := (hv.comp (measurable_pi_apply none)).indicator uMeas
  let M := (fun w i => Z (r i) w) ⁻¹' C
  have mM : MeasurableSet M := (Measurable.of_eval (fun i => hZ (r i))) hc
  have E := marked_past_price hm hs hZ hl (s:=0) ha (q:=q) qpos mF
  simp only [zero_add] at E
  have eq (w : Ω) : F (fun i => Z (q i) w) = M.indicator (fun x => v (Z t x)) w := by
    by_cases hw : w∈M
    · have h' : (fun i => Z (q i) w) ∈ U := hw
      exact (indicator_of_mem h' _).trans (indicator_of_mem hw (fun x => v (Z t x))).symm
    · have h' : (fun i => Z (q i) w) ∉ U := hw
      exact (indicator_of_notMem h' _).trans (indicator_of_notMem hw (fun x => v (Z t x))).symm
  simp_rw [eq] at E
  rw [setLIntegral_indicator mM,inter_comm M] at E
  refine E.trans ?_
  rw [←lintegral_indicator mM]
  apply lintegral_congr
  intro w
  by_cases hw : w∈M <;> simp [hw]

private theorem right_mark_inter {ι : Type} [Countable ι] (hm : MarkovState Z P)
    (hs : StationaryState Z P) (hZ : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P)
    {s : ℝ} {Y : Set (Prior S)} (hY : MeasurableSet Y)
    (q : ι → ℝ) (hq : ∀ i, 0≤q i) {B : Set (ι → S)} (hB : MeasurableSet B) :
    P ((prior Z s ⁻¹' Y) ∩ afterMark Z q s B) =
      ∫⁻ w in prior Z s ⁻¹' Y, ENNReal.ofReal (density P (Z 0) μ (afterMark Z q 0 B) (Z s w)) ∂P := by
  let X := prior Z s ⁻¹' Y
  let W := Y.indicator (fun _ => (1:ℝ≥0∞))
  let v := fun x => ENNReal.ofReal (density P (Z 0) μ (afterMark Z q 0 B) x)
  have Xmeas : MeasurableSet X := (prior_meas hZ s) hY
  have val (w : Ω) : W (prior Z s w) = X.indicator (fun _ => (1:ℝ≥0∞)) w := by
    by_cases hw : prior Z s w∈Y
    · exact (indicator_of_mem hw _).trans (indicator_of_mem (show w∈X from hw) (fun _ => (1:ℝ≥0∞))).symm
    · exact (indicator_of_notMem hw _).trans (indicator_of_notMem (show w∉X from hw) (fun _ => (1:ℝ≥0∞))).symm
  have E := marked_future_price hm hs hZ hl q hq hB s (W:=W) (measurable_const.indicator hY)
  simp_rw [val] at E
  rw [lintegral_indicator_const Xmeas,one_mul,Measure.restrict_apply Xmeas] at E
  refine E.trans ?_
  rw [←lintegral_indicator Xmeas]
  apply lintegral_congr
  intro w
  by_cases hw : w∈X <;> simp [hw]

theorem two_mark_middle {ι κ : Type} [Countable ι] [Countable κ] (hm : MarkovState Z P)
    (hs : StationaryState Z P) (hZ : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P)
    {t : ℝ} (ht : 0≤t) {A : Set (Prior S)} (ha : MeasurableSet A)
    (r : ι → ℝ) (hr : ∀ i, r i∈Icc 0 t) {C : Set (ι → S)} (hc : MeasurableSet C)
    (q : κ → ℝ) (hq : ∀ j, 0≤q j) {B : Set (κ → S)} (hb : MeasurableSet B) :
    let L := prior Z 0 ⁻¹' A
    let M := (fun w i => Z (r i) w) ⁻¹' C
    let R := afterMark Z q t B
    let v := fun x => ENNReal.ofReal (density P (Z 0) μ (afterMark Z q 0 B) x)
    P ((L ∩ M) ∩ R) = ∫⁻ w in M, pastPrice P μ Z 0 A (Z 0 w) * v (Z t w) ∂P := by
  let Y := (earlierPrior t ht ⁻¹' A) ∩ (cutCoordinates r (fun i => (hr i).2) ⁻¹' C)
  have mY : MeasurableSet Y := ((measurable_earlierPrior t ht) ha).inter
    ((measurable_cutCoordinates r (fun i => (hr i).2)) hc)
  have cut : prior Z t ⁻¹' Y = (prior Z 0 ⁻¹' A) ∩ ((fun w i => Z (r i) w) ⁻¹' C) := by
    ext w
    change (earlierPrior t ht (prior Z t w)∈A ∧ cutCoordinates r _ (prior Z t w)∈C) ↔ _
    rw [earlierPrior_at,cutCoordinates_at]
    rfl
  have E := right_mark_inter hm hs hZ hl (s:=t) mY q hq hb
  rw [cut] at E
  exact E.trans (left_middle_price hm hs hZ hl ht r (fun i => (hr i).1) hc ha density_meas.ennreal_ofReal)
#print axioms two_mark_middle
end KiwiLean.R007.Gaussian
