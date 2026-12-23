import KiwiLean.R404.Dec23GPSLimitFromCutoffs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Compact metric states are determined weakly by finite crossing-pattern
probabilities whenever finitely many readouts control their metric uniformly.
Readouts only have to be measurable, not continuous or boundary-null at a
putative weak limit. No limiting measure is supplied. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.GPSCutoff

theorem finite_law_of_atoms {ι Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [BorelSpace Y]
    (l : Filter ι) [NeBot l] (p : ι → ProbabilityMeasure Y)
    (atoms : ∀ b : Y, ∃ t : ℝ, Tendsto (fun n => (p n : Measure Y).real {b}) l (𝓝 t)) :
    ∃ v, Tendsto p l (𝓝 v) := by
  obtain ⟨v,hv⟩ := exists_clusterPt_of_compactSpace (map p l)
  have : NeBot (𝓝 v ⊓ map p l) := hv
  refine ⟨v,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun f => ?_)⟩
  choose t lim using atoms
  let g (ν : ProbabilityMeasure Y) := ∫ x, f x ∂(ν : Measure Y)
  let c := ∑ x, t x * f x
  have H (n : ι) : g (p n) = ∑ x, (p n : Measure Y).real {x} * f x :=
    integral_fintype (f.integrable (μ:=(p n : Measure Y)))
  have L : Tendsto (g ∘ p) l (𝓝 c) := by
    exact (tendsto_finsetSum _ (fun x _ => (lim x).mul_const (f x))).congr (fun n => (H n).symm)
  have L' : Tendsto g (map p l) (𝓝 c) := tendsto_map'_iff.mpr L
  have C : Continuous g := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have eq : c = g v := tendsto_nhds_unique (L'.mono_left (inf_le_right (a:=𝓝 v)))
    ((C.tendsto v).mono_left inf_le_left)
  rw [eq] at L
  exact L

variable {X ι Q : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X] [Nonempty X]

def readCode (read : Q → X → Bool) (S : Finset Q) (x : X) (z : S) := read z.val x
def PatternLimits (l : Filter ι) (p : ι → ProbabilityMeasure X) (read : Q → X → Bool) : Prop :=
  ∀ (S : Finset Q) (b : S → Bool), ∃ t : ℝ, Tendsto
    (fun n => (p n:Measure X).real {x | readCode read S x = b}) l (𝓝 t)

/-- Pick one actual state per occupied finite-pattern cell. It defines
a genuine deterministic coupling of the measured mesh state with a
finite-valued approximation (not merely a distributional bound). -/
theorem weak_law_of_finite_patterns (l : Filter ι) [NeBot l] (p : ι → ProbabilityMeasure X)
    (read : Q → X → Bool) (mread : ∀ q, Measurable (read q))
    (controls : ∀ ε > (0:ℝ), ∃ S : Finset Q, ∀ x y, readCode read S x = readCode read S y → dist x y < ε)
    (input : PatternLimits l p read) : ∃ v, Tendsto p l (𝓝 v) := by
  classical
  apply exists_weak_limit_of_coupled_cutoffs
  intro δ hδ
  obtain ⟨S,control⟩ := controls δ hδ
  let bits := readCode read S
  have mb : Measurable bits := Measurable.of_eval (fun z => mread z.val)
  let pick (b : S → Bool) := if h : ∃ x : X, bits x = b then h.choose else Classical.arbitrary X
  have mp : Measurable pick := measurable_of_countable _
  have cp : Continuous pick := continuous_of_discreteTopology
  have bp (x : X) : bits (pick (bits x)) = bits x := by
    have H : ∃ y : X, bits y = bits x := ⟨x,rfl⟩
    exact (show bits (if h : ∃ y, bits y = bits x then h.choose else Classical.arbitrary X) = bits x by
      rw [dite_eq_left H]; exact H.choose_spec)
  let P (n : ι) := (p n).map bits
  have Pconv : ∃ limit, Tendsto P l (𝓝 limit) := by
    apply finite_law_of_atoms
    intro b
    obtain ⟨t,lim⟩ := input S b
    refine ⟨t,lim.congr (fun n => ?_)⟩
    change (p n : Measure X).real {x | bits x = b} = (P n : Measure (S → Bool)).real {b}
    rw [measureReal_def,measureReal_def,ProbabilityMeasure.map_apply' _ mb.aemeasurable (measurableSet_singleton _)]
    rfl
  obtain ⟨limit,weak⟩ := Pconv
  let q (n : ι) := (P n).map pick
  refine ⟨q,limit.map pick,(ProbabilityMeasure.continuous_map cp).continuousAt.tendsto.comp weak,Eventually.of_forall (fun n => ?_)⟩
  let both (x : X) := (x,pick (bits x))
  have meas : Measurable both := measurable_id.prodMk (mp.comp mb)
  refine ⟨(p n).map both,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst meas]
    exact Measure.map_id
  · change (((p n : Measure X).map both).map Prod.snd) = (((p n : Measure X).map bits).map pick)
    rw [Measure.map_map measurable_snd meas,Measure.map_map mp mb]
    rfl
  · rw [ProbabilityMeasure.map_apply' _ meas.aemeasurable (isOpen_lt continuous_const continuous_dist).measurableSet]
    have empty : both ⁻¹' {xy : X × X | δ < dist xy.1 xy.2} = ∅ := by
      ext x
      exact iff_false_intro (not_lt_of_ge (control x (pick (bits x)) (bp x).symm).le)
    simp [empty]

#print axioms weak_law_of_finite_patterns
end KiwiLean.R404.GPSCutoff
