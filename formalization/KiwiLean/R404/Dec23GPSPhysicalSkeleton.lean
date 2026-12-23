import KiwiLean.R404.Dec23GPSMonotoneChains
import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine unconditional subsequential process compactness for the
physical near-critical model, for any mesh radii and nonnegative rates.
The path extension is canonical from a compact set of monotone rational
skeletons. No uniqueness of subsequential laws is asserted. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

abbrev Chains := GPSHereditary.Chain (GPSQuad.Robust (X:=Plane))

instance chainsSecondCountable : SecondCountableTopology Chains := by
  let : SecondCountableTopology State := (GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
  exact Topology.IsInducing.secondCountableTopology (f:=fun a : Chains => (a.val : ℚ → State)) Topology.IsInducing.subtypeVal
instance chainsMetrizable : MetrizableSpace Chains := by
  let : T2Space State := inferInstanceAs (T2Space (GPSQuad.CanonicalState Plane))
  let : T2Space Chains := Topology.IsEmbedding.subtypeVal.t2Space
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable Chains
instance chainsBorel : BorelSpace Chains := inferInstanceAs (BorelSpace {c : ℚ → State // GPSHereditary.IsChain c})

theorem encode_included {R : ℝ} (pos : 0 < R) {a b : Config} (h : ∀ i, a i=true → b i=true) :
    GPSHereditary.Included (encode R pos a) (encode R pos b) := by
  intro q hq
  obtain ⟨K,kc,kn,sub,left,right⟩ := (encode_exact R pos a q).mp hq
  refine (encode_exact R pos b q).mpr ⟨K,kc,kn,fun u hu => ?_,left,right⟩
  obtain ⟨rect,col⟩ := sub hu
  obtain ⟨i,op,ki⟩ := mem_iUnion₂.mp col
  exact ⟨rect,mem_iUnion₂.mpr ⟨i,h i op,ki⟩⟩

def skeleton (R : ℝ) (pos : 0<R) (r : ℝ) (hr : 0≤r) (m : GPSMarks.Marks) : Chains :=
  ⟨fun q => encode R pos (GPSMarks.process r hr m (q:ℝ)),fun _ _ h => encode_included pos
      (GPSMarks.process_monotone hr m (by exact_mod_cast h))⟩

theorem measurable_skeleton (R : ℝ) (pos : 0<R) (r : ℝ) (hr : 0≤r) : Measurable (skeleton R pos r hr) :=
  (Measurable.of_eval (fun q : ℚ => (continuous_encode R pos).measurable.comp
    (GPSMarks.measurePreserving_configuration (GPSMarks.biasAt r hr q)).measurable)).subtype_mk

def skeletonLaw (R : ℝ) (pos : 0<R) (r : ℝ) (hr : 0≤r) : ProbabilityMeasure Chains :=
  ProbabilityMeasure.map (⟨GPSMarks.markLaw,inferInstance⟩ : ProbabilityMeasure GPSMarks.Marks) (skeleton R pos r hr)

theorem rational_above (t : ℝ) : ∃ q : ℕ → ℚ,
    Tendsto (fun n => (q n:ℝ)) atTop (𝓝 t) ∧ ∀ n, t<(q n:ℝ) := by
  have H (n : ℕ) : ∃ q : ℚ, t < (q:ℝ) ∧ (q:ℝ) < t+1/((n:ℝ)+1) := exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q low high using H
  refine ⟨q,?_,low⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => t+1/((n:ℝ)+1)) atTop (𝓝 t) by
      simpa using (tendsto_const_nhds (x:=t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun n => (low n).le) (fun n => (high n).le)

def canonicalPath (c : Chains) : GPSMarks.Path State := ⟨GPSHereditary.after c,GPSHereditary.after_isCadlag c⟩
theorem measurable_after (t : ℝ) : Measurable (fun c : Chains => GPSHereditary.after c t) := by
  obtain ⟨q,lim,above⟩ := rational_above t
  apply measurable_of_tendsto_metrizable (f:=fun n (c : Chains) => c.val (q n))
    (fun n => (measurable_pi_apply _).comp measurable_subtype_coe)
  exact tendsto_pi_nhds.mpr (fun c => GPSHereditary.rational_right_limit c lim (Eventually.of_forall above))

theorem measurable_canonicalPath : Measurable canonicalPath := (Measurable.of_eval measurable_after).subtype_mk

/-- Exact recovery, not an ae modification: every microscopic path already
has its canonical right-continuous value at every real time. -/
theorem skeleton_recovery (R : ℝ) (pos : 0<R) (r : ℝ) (hr : 0≤r) (m : GPSMarks.Marks) (t : ℝ) :
    (canonicalPath (skeleton R pos r hr m)).val t = encode R pos (GPSMarks.process r hr m t) := by
  obtain ⟨q,inf,gt⟩ := rational_above t
  have rt := GPSHereditary.rational_right_limit (skeleton R pos r hr m) inf (Eventually.of_forall gt)
  have disc := (GPSMarks.encoded_isCadlag (continuous_encode R pos) r hr m).1 t
  exact tendsto_nhds_unique rt (disc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨inf,Eventually.of_forall gt⟩))

theorem mesh_subsequential_skeleton (R r : ℕ → ℝ) (pos : ∀ n, 0<R n) (hr : ∀ n, 0≤r n) :
    ∃ (limit : ProbabilityMeasure Chains) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun n => skeletonLaw (R (k n)) (pos _) (r (k n)) (hr _)) atTop (𝓝 limit) := by
  let L n := skeletonLaw (R n) (pos n) (r n) (hr n)
  obtain ⟨limit,_,k,mono,con⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (L n))
  exact ⟨limit,k,mono,con⟩

#print axioms measurable_canonicalPath
#print axioms skeleton_recovery
#print axioms mesh_subsequential_skeleton
end KiwiLean.R404.Triangular.GPSPlane
