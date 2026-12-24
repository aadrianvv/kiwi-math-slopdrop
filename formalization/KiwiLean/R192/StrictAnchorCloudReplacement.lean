module

public import KiwiLean.R192.StrictCountableReplacement
public import KiwiLean.R192.AnchorCloudReplacement

@[expose] public section

/-!
# R192 §2: strict replacement on a positive-probability set of clouds

Normalize almost surely, and assume a witnessed pair on a set
with positive uncolored probability. Fubini integrates a
nonnegative conditional gap that is positive on this set.
Transport to S,T uses only the specified one-anchor matrix law.
A measurable choice of the pair is unnecessary: the measurable
quantity being integrated is the original conditional gap.
-/

namespace KiwiLean.R192.StrictAnchorCloudReplacement

open MeasureTheory ProbabilityTheory Matrix Set Classical
open R192.ResolventMonotonicity R192.PositiveAnchorChange R192.MixedBoundFromAnchors
open R192.CountableCloudReplacement R192.StrictCountableReplacement R192.AnchorCloudReplacement
open scoped MatrixOrder Matrix.Norms.L2Operator unitInterval

noncomputable section
variable {n : ℕ}

private theorem integral_strict_of_event {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {left right : Ξ → ℝ} (iL : Integrable left P) (iR : Integrable right P)
    (leAE : left ≤ᵐ[P] right) {event : Set Ξ} (mass : 0 < P event)
    (ltOn : ∀ᵐ z ∂P, z ∈ event → left z < right z) :
    (∫ z, left z ∂P) < ∫ z, right z ∂P := by
  have bound : P event ≤ P (Function.support (right - left)) :=
    measure_mono_ae (ltOn.mono (fun z hz he => (sub_pos.mpr (hz he)).ne'))
  have nonneg : 0 ≤ᵐ[P] right - left := leAE.mono (fun _ hz => sub_nonneg.mpr hz)
  have integralPositive := (integral_pos_iff_support_of_nonneg_ae nonneg (iR.sub iL)).2
    (mass.trans_le bound)
  change 0 < ∫ z, right z - left z ∂P at integralPositive
  rw [integral_sub iR iL] at integralPositive
  exact sub_pos.mp integralPositive

/-- A positive uncolored probability of a witnessed pair suffices;
no measurable pair selector is a premise. -/
theorem strict_replacement_product {Ξ ι : Type*} [MeasurableSpace Ξ] [Countable ι]
    (e : ℕ ≃ ι) (P : Measure Ξ) [IsFiniteMeasure P]
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (V : Ξ → ι → Mat n)
    (measV : ∀ j, Measurable (fun ω => V ω j))
    (normal : ∀ᵐ ω ∂P, (∀ j, 0 ≤ V ω j) ∧ HasSum (V ω) (1 : Mat n))
    (pairEvent : 0 < P {ω | HasWitness (V ω)}) {k l : Fin n} (kl : k ≠ l)
    {a : ℝ} (ha : 0 < a) (aNe : a ≠ 1) :
    (p : ℝ) * (∫ z, response k {l} (fun _ => a) 1 (cloudColor V z) ∂P.prod (propColorLaw ι p)) <
      ∫ z, response k {l} (fun _ => a) (cloudColor V z) (cloudColor V z)
        ∂P.prod (propColorLaw ι p) := by
  let ν := propColorLaw ι p
  let Q := P.prod ν
  let B := cloudColor V
  let L z := response k {l} (fun _ => a) 1 (B z)
  let R z := response k {l} (fun _ => a) (B z) (B z)
  let left ω := (p : ℝ) * (∫ η, L (ω,η) ∂ν)
  let right ω := ∫ η, R (ω,η) ∂ν
  have apos (j : Fin n) (_ : j ∈ ({l} : Finset (Fin n))) :
      0 < (fun _ : Fin n => a) j := ha
  have mB : Measurable B := measurable_cloudColor measV
  have mL : Measurable L :=
    measurable_response (k := k) (active := {l}) (r := fun _ => a) measurable_const mB
  have mR : Measurable R :=
    measurable_response (k := k) (active := {l}) (r := fun _ => a) mB mB
  have normProduct : ∀ᵐ z : Ξ × (ι → Prop) ∂Q,
      (∀ j, 0 ≤ V z.1 j) ∧ HasSum (V z.1) (1 : Mat n) :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae normal
  have unitB : ∀ᵐ z ∂Q, B z ∈ Icc (0 : Mat n) 1 :=
    normProduct.mono (fun z h => colored_cloud_mem_interval z h.1 h.2)
  have identity : (1 : Mat n) ∈ Icc (0 : Mat n) 1 :=
    ⟨(Matrix.PosDef.one : (1 : Mat n).PosDef).posSemidef.nonneg, le_rfl⟩
  have iL : Integrable L Q := Integrable.of_mem_Icc 0 1 mL.aemeasurable
    (unitB.mono (fun _ h => response_mem_unit (k := k) apos identity h))
  have iR : Integrable R Q := Integrable.of_mem_Icc 0 1 mR.aemeasurable
    (unitB.mono (fun _ h => response_mem_unit (k := k) apos h h))
  have ordinary : left ≤ᵐ[P] right := normal.mono (fun ω h =>
    replacement_prop e p (V ω) h.1 h.2 k {l} (fun _ => a) apos)
  have strictEvent : ∀ᵐ ω ∂P, ω ∈ {x | HasWitness (V x)} → left ω < right ω :=
    normal.mono (fun ω h pair => strict_replacement_prop p p0 p1 (V ω) h.1 h.2 pair kl ha aNe)
  have compare := integral_strict_of_event (iL.integral_prod_left.const_mul (p : ℝ))
    iR.integral_prod_left ordinary pairEvent strictEvent
  change (p : ℝ) * (∫ z, L z ∂P.prod ν) < ∫ z, R z ∂P.prod ν
  rw [integral_prod L iL, integral_prod R iR, ← integral_const_mul]
  exact compare

/-- Transport the strict inequality using the actual
one-anchor equality of matrix distributions. -/
theorem strict_replacement_of_colored_map {Ω Ξ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [Countable ι] (e : ℕ ≃ ι) (μ : Measure Ω) (X : Ω → Mat n)
    (measX : Measurable X) (P : Measure Ξ) [IsFiniteMeasure P] (p : I)
    (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) (V : Ξ → ι → Mat n)
    (measV : ∀ j, Measurable (fun ω => V ω j))
    (normal : ∀ᵐ ω ∂P, (∀ j, 0 ≤ V ω j) ∧ HasSum (V ω) (1 : Mat n))
    (pairEvent : 0 < P {ω | HasWitness (V ω)})
    (law : μ.map X = (P.prod (propColorLaw ι p)).map (cloudColor V))
    {k l : Fin n} (kl : k ≠ l) {a : ℝ} (ha : 0 < a) (aNe : a ≠ 1) :
    (p : ℝ) * (∫ ω, response k {l} (fun _ => a) 1 (X ω) ∂μ) <
      ∫ ω, response k {l} (fun _ => a) (X ω) (X ω) ∂μ := by
  have measB : Measurable (cloudColor V) := measurable_cloudColor measV
  have identify (f : Mat n → ℝ) (mf : Measurable f) :
      (∫ ω, f (X ω) ∂μ) = ∫ z, f (cloudColor V z) ∂P.prod (propColorLaw ι p) := by
    calc
      _ = ∫ x, f x ∂μ.map X := (integral_map measX.aemeasurable mf.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(P.prod (propColorLaw ι p)).map (cloudColor V) := by rw [law]
      _ = _ := integral_map measB.aemeasurable mf.aestronglyMeasurable
  let L x := response k {l} (fun _ => a) 1 x
  let R x := response k {l} (fun _ => a) x x
  have mL : Measurable L :=
    measurable_response (k := k) (active := {l}) (r := fun _ => a) measurable_const measurable_id
  have mR : Measurable R :=
    measurable_response (k := k) (active := {l}) (r := fun _ => a) measurable_id measurable_id
  change (p : ℝ) * (∫ ω, L (X ω) ∂μ) < ∫ ω, R (X ω) ∂μ
  rw [identify L mL, identify R mR]
  exact strict_replacement_product e P p p0 p1 V measV normal pairEvent kl ha aNe

/-- Uses the ordinary per-anchor cloud witness and only the extra
positive probability of a qualifying geometric pair. -/
theorem strict_at_anchor_of_cloud {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Countable ι] (e : ℕ ≃ ι) {μ : Measure Ω} {S T : Ω → Mat n}
    (mS : Measurable S) (mT : Measurable T) {α r : ℝ} (hr : 0 < r)
    (W : AnchorCloudWitness (Ξ := Ξ) (ι := ι) α S T μ r)
    (pairEvent : 0 < W.uncoloredLaw {ω | HasWitness (W.atoms ω)})
    {k l : Fin n} (kl : k ≠ l) {a : ℝ} (ha : 0 < a) (aNe : a ≠ 1) :
    splitProbability α r * (∫ ω, response k {l} (fun _ => a) 1 (anchorMatrix (S ω) (T ω) r) ∂μ) <
      ∫ ω, response k {l} (fun _ => a) (anchorMatrix (S ω) (T ω) r) (anchorMatrix (S ω) (T ω) r) ∂μ := by
  let _ : IsFiniteMeasure W.uncoloredLaw := W.finite
  have posPow : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have pos : 0 < (W.probability : ℝ) := by
    rw [W.probability_eq, splitProbability]
    exact inv_pos.mpr (add_pos zero_lt_one posPow)
  have lt : (W.probability : ℝ) < 1 := by
    rw [W.probability_eq, splitProbability, inv_lt_one_iff₀]
    exact Or.inr (lt_add_of_pos_right 1 posPow)
  rw [← W.probability_eq]
  exact strict_replacement_of_colored_map e μ _ (measurable_anchor mS mT r) W.uncoloredLaw
    W.probability pos lt W.atoms W.measurable_atoms W.normalized pairEvent W.anchor_map kl ha aNe

end
end KiwiLean.R192.StrictAnchorCloudReplacement
