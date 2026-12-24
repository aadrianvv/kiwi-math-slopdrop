import KiwiLean.R404.Dec23GPSIndependentPhysicalClocks

/-! Adding one independent dummy mark field produces *independent uncolored
driving clocks for both signs* without changing the original physical
process at a single site or time. The physical clock is routed to the
direction selected by the initial color; only dummy updates are rerouted. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

abbrev ClockPair := Marks × Marks
def clockPairLaw := markLaw.prod markLaw
instance : IsProbabilityMeasure clockPairLaw := inferInstanceAs (IsProbabilityMeasure (markLaw.prod markLaw))

def orientClocks (w : Config) (m : ClockPair) : ClockPair :=
  (fun i => if w i then m.2 i else m.1 i, fun i => if w i then m.1 i else m.2 i)

theorem measurable_orient : Measurable (Function.uncurry orientClocks) := by
  let μ : ∀ i : Site, MeasurableSet {p : Config × ClockPair | p.1 i = true} :=
    fun i => (measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_fst)
  exact (Measurable.of_eval (fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).ite
    (μ i) ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))).prodMk
    (Measurable.of_eval (fun i => ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).ite
      (μ i) ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

theorem orient_preserves (w : Config) : MeasurePreserving (orientClocks w) clockPairLaw clockPairLaw := by
  let V := (volume : Measure Bias)
  let double := Measure.infinitePi (fun _ : Site => V.prod V)
  let zip (m : ClockPair) := fun i => (m.1 i,m.2 i)
  let unzip (m : Site → Bias × Bias) : ClockPair := (fun i => (m i).1,fun i => (m i).2)
  have Z : MeasurePreserving zip clockPairLaw double := GPSLayers.zip (fun _ : Site => V) (fun _ : Site => V)
  have mu : Measurable unzip := (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
    (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
  have U : MeasurePreserving unzip double clockPairLaw := by
    refine ⟨mu,?_⟩
    rw [← Z.map_eq,Measure.map_map mu Z.measurable]
    exact (MeasurePreserving.id clockPairLaw).map_eq
  let swap (i : Site) (b : Bias × Bias) := if w i then b.swap else b
  have K (i : Site) : MeasurePreserving (swap i) (V.prod V) (V.prod V) := by
    cases e : w i <;> simp only [swap,e,Bool.false_eq_true,ite_false,ite_true]
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have A : MeasurePreserving (fun m : Site → Bias × Bias => fun i => swap i (m i)) double double := by
    refine ⟨Measurable.of_eval (fun i => (K i).measurable.comp (measurable_pi_apply i)),?_⟩
    unfold double
    rw [Measure.infinitePi_map_pi _ (fun i => (K i).measurable)]
    simp_rw [(K _).map_eq]
  refine ⟨measurable_orient.comp (measurable_const.prodMk measurable_id),?_⟩
  have E : orientClocks w = unzip ∘ (fun m : Site → Bias × Bias => fun i => swap i (m i)) ∘ zip := by
    funext p
    apply Prod.ext <;> funext i <;> cases e : w i <;> simp [orientClocks,unzip,zip,swap,e]
  rw [E]
  exact ((U.comp A).comp Z).map_eq

def twoData (m : ClockPair) : Config × ClockPair :=
  ((splitField m.1).1,orientClocks (splitField m.1).1 ((splitField m.1).2,m.2))

theorem physical_two_clocks : MeasurePreserving twoData clockPairLaw ((siteLaw half).prod clockPairLaw) := by
  have pre := physical_split_field.prod (MeasurePreserving.id markLaw)
  have assoc := measurePreserving_prodAssoc (siteLaw half) markLaw markLaw
  have order := (MeasurePreserving.id (siteLaw half)).skew_product measurable_orient
    (Filter.Eventually.of_forall (fun w => (orient_preserves w).map_eq))
  exact order.comp (assoc.comp pre)

def twoStep (r : ℝ) (hr : 0≤r) (data : Config × ClockPair) (t : ℝ) (i : Site) : Bool :=
  if neg : t<0 then data.1 i && decide (activatedBias r (-t) hr (by linarith) ≤ data.2.2 i)
  else data.1 i || threshold (activatedBias r t hr (le_of_not_gt neg)) (data.2.1 i)

theorem original_two_clock_process (r : ℝ) (hr : 0≤r) (m : ClockPair) (t : ℝ) :
    process r hr m.1 t = twoStep r hr (twoData m) t := by
  rw [process_from_split]
  funext i
  cases e : (splitField m.1).1 i <;> by_cases neg : t<0 <;> simp [signedStep,twoStep,twoData,orientClocks,neg,e]

#print axioms physical_two_clocks
#print axioms original_two_clock_process
end KiwiLean.R404.Triangular.GPSMarks
