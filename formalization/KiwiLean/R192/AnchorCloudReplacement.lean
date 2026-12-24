module

public import KiwiLean.R192.MixedBoundFromAnchors
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# R192 §2: from a random uncolored cloud to the fixed-anchor step

For almost every uncolored cloud, use the deterministic countable
replacement under the actual independent Bernoulli product. The
mixed responses are measurable and almost surely in [0,1], so
ordinary Fubini removes the conditioning. A supplied matrix law
then transports the inequality to the desired S,T sample at that
anchor. No identification of the Poisson laws is made here.
-/

namespace KiwiLean.R192.AnchorCloudReplacement

open MeasureTheory Matrix Set
open R192.ResolventMonotonicity R192.PositiveAnchorChange R192.CountableCloudSeries
open R192.CountableCloudReplacement R192.MixedBoundFromAnchors
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator unitInterval

noncomputable section
variable {n : ℕ}

/-- This readout uses all colors, including the padded entries,
which may have zero matrix weight. -/
def cloudColor {Ξ ι : Type*} (V : Ξ → ι → Mat n) (z : Ξ × (ι → Prop)) : Mat n :=
  coloredProp (V z.1) z.2

theorem measurable_cloudColor {Ξ ι : Type*} [MeasurableSpace Ξ] [Countable ι]
    {V : Ξ → ι → Mat n} (measV : ∀ j, Measurable (fun ω => V ω j)) :
    Measurable (cloudColor V) :=
  measurable_coloredProp (fun j => (measV j).comp measurable_fst) measurable_snd

theorem colored_cloud_mem_interval {Ξ ι : Type*} {V : Ξ → ι → Mat n} (z : Ξ × (ι → Prop))
    (nonneg : ∀ j, 0 ≤ V z.1 j) (normalized : HasSum (V z.1) (1 : Mat n)) :
    cloudColor V z ∈ Icc (0 : Mat n) 1 :=
  colored_mem_interval nonneg normalized (fun j => toBit (z.2 j))

/-- Integrate the conditional inequality over the uncolored
cloud. Normalization need only hold almost surely. -/
theorem replacement_product {Ξ ι : Type*} [MeasurableSpace Ξ] [Countable ι]
    (e : ℕ ≃ ι) (P : Measure Ξ) [IsFiniteMeasure P] (p : I) (V : Ξ → ι → Mat n)
    (measV : ∀ j, Measurable (fun ω => V ω j))
    (normal : ∀ᵐ ω ∂P, (∀ j, 0 ≤ V ω j) ∧ HasSum (V ω) (1 : Mat n))
    (k : Fin n) (active : Finset (Fin n)) (q : Fin n → ℝ) (positive : ∀ j ∈ active, 0 < q j) :
    (p : ℝ) * (∫ z, response k active q 1 (cloudColor V z) ∂P.prod (propColorLaw ι p)) ≤
      ∫ z, response k active q (cloudColor V z) (cloudColor V z) ∂P.prod (propColorLaw ι p) := by
  let ν := propColorLaw ι p
  let B := cloudColor V
  let L z := response k active q 1 (B z)
  let R z := response k active q (B z) (B z)
  have mB : Measurable B := measurable_cloudColor measV
  have mL : Measurable L :=
    measurable_response (k := k) (active := active) (r := q) measurable_const mB
  have mR : Measurable R :=
    measurable_response (k := k) (active := active) (r := q) mB mB
  have normProduct : ∀ᵐ z : Ξ × (ι → Prop) ∂P.prod ν,
      (∀ j, 0 ≤ V z.1 j) ∧ HasSum (V z.1) (1 : Mat n) :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae normal
  have unitB : ∀ᵐ z ∂P.prod ν, B z ∈ Icc (0 : Mat n) 1 :=
    normProduct.mono (fun z h => colored_cloud_mem_interval z h.1 h.2)
  have identity : (1 : Mat n) ∈ Icc (0 : Mat n) 1 :=
    ⟨(Matrix.PosDef.one : (1 : Mat n).PosDef).posSemidef.nonneg, le_rfl⟩
  have iL : Integrable L (P.prod ν) :=
    Integrable.of_mem_Icc 0 1 mL.aemeasurable
      (unitB.mono (fun _z h => response_mem_unit (k := k) positive identity h))
  have iR : Integrable R (P.prod ν) :=
    Integrable.of_mem_Icc 0 1 mR.aemeasurable
      (unitB.mono (fun _z h => response_mem_unit (k := k) positive h h))
  have localInequality : ∀ᵐ ω ∂P, (p : ℝ) * (∫ η, L (ω, η) ∂ν) ≤ ∫ η, R (ω, η) ∂ν :=
    normal.mono (fun ω h => replacement_prop e p (V ω) h.1 h.2 k active q positive)
  change (p : ℝ) * (∫ z, L z ∂P.prod ν) ≤ ∫ z, R z ∂P.prod ν
  rw [integral_prod L iL, integral_prod R iR, ← integral_const_mul]
  exact integral_mono_ae (iL.integral_prod_left.const_mul (p : ℝ)) iR.integral_prod_left localInequality

/-- A specified equality of matrix laws is the sole extra input
to transport the product-space inequality. Independence across
different anchors is neither needed nor expressed. -/
theorem replacement_of_colored_map {Ω Ξ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [Countable ι] (e : ℕ ≃ ι) (μ : Measure Ω) (X : Ω → Mat n)
    (measX : Measurable X) (P : Measure Ξ) [IsFiniteMeasure P] (p : I)
    (V : Ξ → ι → Mat n) (measV : ∀ j, Measurable (fun ω => V ω j))
    (normal : ∀ᵐ ω ∂P, (∀ j, 0 ≤ V ω j) ∧ HasSum (V ω) (1 : Mat n))
    (law : μ.map X = (P.prod (propColorLaw ι p)).map (cloudColor V))
    (k : Fin n) (active : Finset (Fin n)) (q : Fin n → ℝ) (positive : ∀ j ∈ active, 0 < q j) :
    (p : ℝ) * (∫ ω, response k active q 1 (X ω) ∂μ) ≤
      ∫ ω, response k active q (X ω) (X ω) ∂μ := by
  have measB : Measurable (cloudColor V) := measurable_cloudColor measV
  have identify (f : Mat n → ℝ) (mf : Measurable f) :
      (∫ ω, f (X ω) ∂μ) = ∫ z, f (cloudColor V z) ∂P.prod (propColorLaw ι p) := by
    calc
      _ = ∫ x, f x ∂μ.map X := (integral_map measX.aemeasurable mf.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(P.prod (propColorLaw ι p)).map (cloudColor V) := by rw [law]
      _ = _ := integral_map measB.aemeasurable mf.aestronglyMeasurable
  let L x := response k active q 1 x
  let R x := response k active q x x
  have mL : Measurable L :=
    measurable_response (k := k) (active := active) (r := q) measurable_const measurable_id
  have mR : Measurable R :=
    measurable_response (k := k) (active := active) (r := q) measurable_id measurable_id
  change (p : ℝ) * (∫ ω, L (X ω) ∂μ) ≤ ∫ ω, R (X ω) ∂μ
  rw [identify L mL, identify R mR]
  exact replacement_product e P p V measV normal k active q positive

/-- The exact external input supplied by a pooled-cloud law at
one anchor. Its PSD normalization is a property of the uncolored
matrix summands, not a premise about individual colors. -/
structure AnchorCloudWitness {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (α : ℝ) (S T : Ω → Mat n) (μ : Measure Ω) (a : ℝ) where
  uncoloredLaw : Measure Ξ
  finite : IsFiniteMeasure uncoloredLaw
  probability : I
  probability_eq : (probability : ℝ) = splitProbability α a
  atoms : Ξ → ι → Mat n
  measurable_atoms : ∀ j, Measurable (fun ω => atoms ω j)
  normalized : ∀ᵐ ω ∂uncoloredLaw, (∀ j, 0 ≤ atoms ω j) ∧ HasSum (atoms ω) (1 : Mat n)
  anchor_map : μ.map (fun ω => anchorMatrix (S ω) (T ω) a) =
    (uncoloredLaw.prod (propColorLaw ι probability)).map (cloudColor atoms)

/-- Each anchor may have a different pooled law. All these inputs
are compared to the same original pair S,T under μ. -/
theorem anchorReplacement_of_clouds {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Countable ι] (e : ℕ ≃ ι) {μ : Measure Ω} {S T : Ω → Mat n}
    (mS : Measurable S) (mT : Measurable T) {α : ℝ}
    (witness : ∀ a : ℝ, 0 < a →
      Nonempty (AnchorCloudWitness (Ξ := Ξ) (ι := ι) α S T μ a)) :
    AnchorReplacement α S T μ := by
  intro a ha k active q positive
  obtain ⟨W⟩ := witness a ha
  let _ : IsFiniteMeasure W.uncoloredLaw := W.finite
  rw [← W.probability_eq]
  exact replacement_of_colored_map e μ _ (measurable_anchor mS mT a)
    W.uncoloredLaw W.probability W.atoms W.measurable_atoms W.normalized W.anchor_map
    k active q positive

end
end KiwiLean.R192.AnchorCloudReplacement
