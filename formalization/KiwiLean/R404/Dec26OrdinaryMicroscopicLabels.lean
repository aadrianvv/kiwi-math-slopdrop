import KiwiLean.R404.Dec26OrdinaryMicroscopicQuad
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Any honest ordinary state containing the Cartesian microquad queries
has a Borel left inverse on the exact triangular mesh. In particular a
coupling supplied in terms of (ordinary crossed quads, oriented loops)
lifts to the original bits without introducing extra randomness. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set MeasureTheory GPSQuad
open scoped ENNReal Topology Classical
variable {S L Ω : Type*} [MeasurableSpace S] [MeasurableSpace L] [MeasurableSpace Ω]

def readLabels {R : ℝ} (rp : 0 < R) (ask : S → Quad Plane → Prop) (s : S) : Config :=
  fun i => if ask s (microscopicQuad rp i) then true else false

theorem readLabels_meas {R : ℝ} (rp : 0 < R) (ask : S → Quad Plane → Prop)
    (ma : ∀ q, MeasurableSet {s | ask s q}) : Measurable (readLabels rp ask) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (ma _) measurable_const measurable_const

omit [MeasurableSpace S] in
theorem readLabels_recovers {R : ℝ} (rp : 0 < R) (e : Config → S)
    (ask : S → Quad Plane → Prop) (literal : ∀ w q, ask (e w) q ↔ q ∈ (encode R rp w).crossed)
    (w : Config) : readLabels rp ask (e w) = w := by
  funext i
  simp only [readLabels,literal,microscopic_iff]
  cases w i <;> simp

theorem coupled_labels_of_state_loops [MeasurableEq L] (μ : Measure Ω) (π : Measure Config)
    {R : ℝ} (rp : 0 < R) (e : Config → S) (me : Measurable e)
    (ask : S → Quad Plane → Prop) (ma : ∀ q, MeasurableSet {s | ask s q})
    (literal : ∀ w q, ask (e w) q ↔ q ∈ (encode R rp w).crossed)
    (loops : Config → L) (ml : Measurable loops) (U : Ω → S × L)
    (joint : MeasurePreserving U μ (π.map (fun x => (e x,loops x)))) :
    MeasurePreserving (fun z => readLabels rp ask (U z).1) μ π ∧
      ∀ᵐ z ∂μ, loops (readLabels rp ask (U z).1) = (U z).2 := by
  let f (z : S × L) := readLabels rp ask z.1
  have mf : Measurable f := (readLabels_meas rp ask ma).comp measurable_fst
  have both : Measurable (fun x => (e x,loops x)) := me.prodMk ml
  have inv : f ∘ (fun x => (e x,loops x)) = id := funext (readLabels_recovers rp e ask literal)
  constructor
  · refine MeasurePreserving.comp (g := f) ?_ joint
    refine ⟨mf,?_⟩
    rw [Measure.map_map mf both,inv,Measure.map_id]
  · apply joint.quasiMeasurePreserving.ae (p := fun s : S × L => loops (f s) = s.2)
    apply (ae_map_iff both.aemeasurable (measurableSet_eq_fun (ml.comp mf) measurable_snd)).mpr
    exact Filter.Eventually.of_forall (fun x => congrArg loops (readLabels_recovers rp e ask literal x))

#print axioms readLabels_recovers
#print axioms coupled_labels_of_state_loops
end KiwiLean.R404.Triangular.GPSPlane
end


