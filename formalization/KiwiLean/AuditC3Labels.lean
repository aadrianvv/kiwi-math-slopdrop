module

public import KiwiLean.AuditC3Core
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace KiwiLean.AuditC3
open MeasureTheory Set
open scoped unitInterval

/-- Exactly the labels with lower value than the distinguished label. -/
noncomputable def lowerFlags {V : Type*} (x : I) (y : V → I) : V → Bool :=
  fun i => decide (y i < x)

private def bitCell (x : I) (b : Bool) : Set I := if b then Iio x else Ici x

private theorem bitCell_measurable (x : I) (b : Bool) : MeasurableSet (bitCell x b) := by
  cases b <;> simp [bitCell]

private theorem bitCell_volume (x : I) (b : Bool) :
    volume.real (bitCell x b) = if b then (x:ℝ) else 1-x := by
  cases b <;> simp [bitCell, Measure.real, ENNReal.toReal_ofReal, x.2.1, sub_nonneg.mpr x.2.2]

private theorem flagCell_eq {V : Type*} (x : I) (b : V → Bool) :
    {y | lowerFlags x y = b} = univ.pi (fun i => bitCell x (b i)) := by
  ext y
  simp only [mem_ofPred_eq, mem_univ_pi]
  rw [funext_iff]
  apply forall_congr'
  intro i
  cases h : b i <;> simp [lowerFlags, bitCell, not_lt]

/-- The probability of every comparison vector, under actual independent uniform labels. -/
theorem lowerFlags_cell_volume {V : Type*} [Fintype V] (x : I) (b : V → Bool) :
    volume.real {y : V → I | lowerFlags x y = b} =
      ∏ i, (if b i then (x:ℝ) else 1-x) := by
  rw [flagCell_eq]
  change (Measure.pi (fun _ : V => (volume : Measure I)) _).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => bitCell_volume x (b i))

/-- Probability of an arbitrary Boolean test on the threshold comparisons. -/
theorem lowerFlags_event_volume {V : Type*} [Fintype V] [DecidableEq V] (x : I)
    (E : (V → Bool) → Prop) [DecidablePred E] :
    volume.real {y : V → I | E (lowerFlags x y)} =
      ∑ b : V → Bool, if E b then ∏ i, (if b i then (x:ℝ) else 1-x) else 0 := by
  classical
  let A (b : V → Bool) : Set (V → I) := if E b then {y | lowerFlags x y = b} else ∅
  have hA : ∀ b, MeasurableSet (A b) := by
    intro b
    by_cases h : E b
    · simp only [A, ite_eq_left h, flagCell_eq]
      exact MeasurableSet.univ_pi fun i => bitCell_measurable x (b i)
    · simp [A,h]
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro y ha hb
    by_cases ea : E a <;> by_cases eb : E b <;> simp_all [A]
  have he : {y : V → I | E (lowerFlags x y)} = ⋃ b, A b := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨lowerFlags x y, by simp [A,h]⟩
    · rintro ⟨b,hb⟩
      by_cases h : E b
      · have hy : lowerFlags x y = b := by simpa [A,h] using hb
        simpa [hy] using h
      · simp [A,h] at hb
  rw [he, measureReal_iUnion_fintype hd hA]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E b <;> simp [A,h,lowerFlags_cell_volume]

theorem measurable_lowerFlags {V : Type*} [Fintype V] :
    Measurable (fun p : I × (V → I) => lowerFlags p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : MeasurableSet {p : I × (V → I) | p.2 i < p.1} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
  convert (measurable_const.piecewise h measurable_const :
    Measurable (Set.piecewise {p : I × (V → I) | p.2 i < p.1}
      (fun _ => true) (fun _ => false))) using 1
  funext p
  by_cases hp : p.2 i < p.1 <;> simp [lowerFlags, Set.piecewise,hp]

/-- Fubini's formula for the actual iid uniform comparison event at any vertex. -/
theorem iid_comparison_probability {n : ℕ} (i : Fin (n+1))
    (E : (Fin n → Bool) → Prop) [DecidablePred E] :
    volume.real {y : Fin (n+1) → I | E (lowerFlags (y i) (y ∘ i.succAbove))} =
      ∫ x in (0:ℝ)..1, ∑ b : Fin n → Bool,
        if E b then ∏ j, (if b j then x else 1-x) else 0 := by
  classical
  let A : Set (I × (Fin n → I)) := {p | E (lowerFlags p.1 p.2)}
  have hA : MeasurableSet A :=
    measurable_lowerFlags (Set.toFinite {b | E b}).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => I) i
  have hpres := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => I) i
  change volume.real (e ⁻¹' A) = _
  rw [Measure.real, hpres.measure_preimage hA.nullMeasurableSet]
  change volume.real A = _
  rw [← integral_indicator_one hA, Measure.volume_eq_prod]
  have hi : Integrable (A.indicator (1 : (I × (Fin n → I)) → ℝ)) (volume.prod volume) := (integrable_const (1:ℝ)).indicator hA
  rw [integral_prod _ hi]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  have hf : MeasurableSet {y : Fin n → I | E (lowerFlags x y)} :=
    (measurable_const.prodMk measurable_id) hA
  rw [← lowerFlags_event_volume x E, ← integral_indicator_one hf]
  rfl

/-- Refreshing one coordinate with a new independent uniform label preserves the joint law. -/
theorem refresh_preserves {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    MeasurePreserving (fun p : I × (V → I) => Function.update p.2 v p.1) volume volume := by
  classical
  let f := fun p : I × (V → I) => Function.update p.2 v p.1
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i = v
    · subst i
      simpa [f] using (measurable_fst : Measurable (Prod.fst : I × (V → I) → I))
    · simpa [f,h,Function.comp_def] using (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : I × (V → I) → _))
  refine ⟨hf, (Measure.pi_eq (μ := fun _ : V => (volume : Measure I)) fun s hs => ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  let t := Finset.univ.erase v
  have he : f ⁻¹' univ.pi s = s v ×ˢ ((t:Set V).pi s) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_pi, Finset.mem_coe,
      t, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      exact ⟨by simpa [f] using h v, fun i hi => by simpa [f,hi] using h i⟩
    · rintro ⟨hv,ho⟩ i
      by_cases hi : i = v
      · simpa [f,hi] using hv
      · simpa [f,hi] using ho i hi
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  change volume (s v) * (Measure.pi (fun _ : V => (volume : Measure I))) ((t:Set V).pi s) = _
  rw [Measure.pi_pi_finset, mul_comm]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ v)

/-- Independent uniform labels on a finite graph almost surely give a strict ordering. -/
theorem iid_labels_injective {V : Type*} [Fintype V] :
    ∀ᵐ y : V → I, Function.Injective y := by
  classical
  have h (v w : V) : ∀ᵐ y : V → I, y v = y w → v = w := by
    by_cases he : v = w
    · simp [he]
    have hne : MeasurableSet {y : V → I | y w ≠ y v} :=
      (measurableSet_eq_fun (measurable_pi_apply w) (measurable_pi_apply v)).compl
    have hp := refresh_preserves v
    have hn : ∀ᵐ y : V → I, y w ≠ y v := by
      rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable hne]
      simp only [Function.update_of_ne (Ne.symm he), Function.update_self]
      rw [Measure.volume_eq_prod]
      apply (Measure.ae_prod_iff_ae_ae _).2
      · apply Filter.Eventually.of_forall
        intro x
        exact (measurePreserving_eval (fun _ : V => (volume : Measure I)) w).quasiMeasurePreserving.ae
          (volume.ae_ne x)
      · exact (measurableSet_eq_fun (f := fun p : I × (V → I) => p.2 w) (g := fun p => p.1) (by fun_prop) measurable_fst).compl
    filter_upwards [hn] with y hy
    exact fun h => (hy h.symm).elim
  exact ae_all_iff.mpr fun v => ae_all_iff.mpr (h v)

#print axioms iid_labels_injective
#print axioms iid_comparison_probability
#print axioms refresh_preserves
end KiwiLean.AuditC3
