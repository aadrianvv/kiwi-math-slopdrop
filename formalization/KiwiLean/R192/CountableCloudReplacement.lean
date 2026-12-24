module

public import KiwiLean.R192.CountableCloudSeries
public import KiwiLean.R192.MixedDiscriminantIntegral
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# R192 §2: countable one-slot replacement for a fixed uncolored cloud

For a deterministic PSD cloud totaling I, use exactly the finite
replacement theorem on each PSD-completed prefix. Restriction of
the genuine infinite Bernoulli product is the finite product used
there. The compensated prefixes tend to the actual colored
series. Both mixed-discriminant responses stay in [0,1], so
dominated convergence passes the finite inequality to the limit.

The final version is for Prop-valued labels on any enumerated
index set, including the padded double-index cloud. This uses no
Poisson thinning, anchor-law comparison, or strictness premise.
-/

namespace KiwiLean.R192.CountableCloudReplacement

open Matrix Filter Set MeasureTheory ProbabilityTheory
open R192.MixedDiscriminantPositivity R192.MixedDiscriminantNormalized
open R192.MixedDiscriminantIntegral R192.MixedBernoulliStep
open R192.ResolventMonotonicity R192.MatrixBernoulliReweight
open R192.FiniteCloudReplacement R192.CountableCloudSeries R192.BernoulliCube
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators Topology unitInterval

noncomputable section
set_option maxHeartbeats 350000
variable {n : ℕ}

def boolColorLaw (ι : Type*) (p : I) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι => bernoulliMeasure true false p)

def propColorLaw (ι : Type*) (p : I) : Measure (ι → Prop) :=
  Measure.infinitePi (fun _ : ι => bernoulliMeasure True False p)

instance (ι : Type*) (p : I) : IsProbabilityMeasure (boolColorLaw ι p) := by
  unfold boolColorLaw
  infer_instance

instance (ι : Type*) (p : I) : IsProbabilityMeasure (propColorLaw ι p) := by
  unfold propColorLaw
  infer_instance

/-- The actual manuscript response with W in the anchor slot. -/
def response (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (W X : Slot n) : ℝ :=
  mixed (testSlots k W active r X)

/-- Every occupied slot lies in [0,I], and the all-identity
array has normalized discriminant exactly one. -/
theorem response_mem_unit {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (hr : ∀ j ∈ active, 0 < r j) {W X : Slot n}
    (hW : W ∈ Icc (0 : Slot n) 1) (hX : X ∈ Icc (0 : Slot n) 1) :
    response k active r W X ∈ Icc (0 : ℝ) 1 := by
  have identity : (1 : Slot n).PosSemidef := (Matrix.PosDef.one : (1 : Slot n).PosDef).posSemidef
  have slots (j : Fin n) : testSlots k W active r X j ∈ Icc (0 : Slot n) 1 := by
    by_cases hj : j = k
    · simpa only [testSlots, ite_eq_left hj] using hW
    · by_cases ha : j ∈ active
      · simpa only [testSlots, ite_eq_right hj, ite_eq_left ha, mem_Icc] using
          reweight_mem_interval (hr j ha) hX.1 hX.2
      · simpa only [testSlots, ite_eq_right hj, ite_eq_right ha, mem_Icc] using
          And.intro identity.nonneg (le_refl (1 : Slot n))
  refine ⟨mixed_nonneg _ (fun j => (slots j).1.posSemidef), ?_⟩
  have upper := mixed_monotone_slots (testSlots k W active r X) (fun _ => 1)
    (fun j => (slots j).1.posSemidef) (fun _ => identity)
    (fun j => Matrix.le_iff.mp (slots j).2)
  simpa only [response, mixed_const, Matrix.det_one] using upper

/-- The denominator of a positive reweighting never vanishes
at a PSD contraction, so adjugate / determinant is continuous
there, even at a singular endpoint X=0 or X=I. -/
theorem continuousAt_reweight {r : ℝ} (hr : 0 < r) {X : Slot n}
    (hX : X ∈ Icc (0 : Slot n) 1) : ContinuousAt (reweight r) X := by
  change ContinuousAt (fun Y : Slot n => reweight r Y) X
  by_cases h : r = 1
  · simp only [reweight, ite_eq_left h]
    change ContinuousAt (id : Slot n → Slot n) X
    exact continuousAt_id
  have cden : Continuous (denominator r : Slot n → Slot n) := by
    change Continuous (fun Y : Slot n => r • (1 : Slot n) + (1-r) • Y)
    have scalarId : Continuous (fun Y : Slot n => (1-r) • Y) :=
      (continuous_id : Continuous (id : Slot n → Slot n)).const_smul (1-r)
    have fixed : Continuous (fun _ : Slot n => r • (1 : Slot n)) := continuous_const
    exact fixed.add scalarId
  have nonzero : (denominator r X).det ≠ 0 :=
    (denominator_positive hr hX.1 hX.2).det_pos.ne'
  have cinv : ContinuousAt (fun Y : Slot n => (denominator r Y)⁻¹) X := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (cden.matrix_det.continuousAt.inv₀ nonzero).smul cden.matrix_adjugate.continuousAt
  simp only [reweight, ite_eq_right h]
  have diff : ContinuousAt (fun Y : Slot n => (1 : Slot n) - r • (denominator r Y)⁻¹) X :=
    (continuousAt_const : ContinuousAt (fun _ : Slot n => (1 : Slot n)) X).sub (cinv.const_smul r)
  exact diff.const_smul (1-r)⁻¹

theorem continuousAt_response {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (hr : ∀ j ∈ active, 0 < r j) {W X : Slot n} (hX : X ∈ Icc (0 : Slot n) 1) :
    ContinuousAt (fun q : Slot n × Slot n => response k active r q.1 q.2) (W, X) := by
  have cSlots : ContinuousAt
      (fun q : Slot n × Slot n => testSlots k q.1 active r q.2) (W, X) := by
    apply continuousAt_pi.mpr
    intro j
    by_cases hj : j = k
    · simpa only [testSlots, ite_eq_left hj] using
        (continuous_fst.continuousAt : ContinuousAt (Prod.fst : Slot n × Slot n → Slot n) (W,X))
    · by_cases ha : j ∈ active
      · simpa only [testSlots, ite_eq_right hj, ite_eq_left ha, Function.comp_def] using
          (continuousAt_reweight (hr j ha) hX).comp
            (continuous_snd.continuousAt : ContinuousAt (Prod.snd : Slot n × Slot n → Slot n) (W,X))
      · simp only [testSlots, ite_eq_right hj, ite_eq_right ha]
        exact continuousAt_const
  exact ((mixedContinuous n).cont.continuousAt.comp cSlots :
    ContinuousAt (fun q : Slot n × Slot n => response k active r q.1 q.2) (W,X))

/-- Global measurability uses the real inverse of the determinant
and the polynomial adjugate, not continuity at singular values. -/
theorem measurable_reweight_fixed (r : ℝ) : Measurable (reweight r : Slot n → Slot n) := by
  change Measurable (fun X : Slot n => reweight r X)
  by_cases h : r = 1
  · simp only [reweight, ite_eq_left h]
    change Measurable (id : Slot n → Slot n)
    exact measurable_id
  have md : Measurable (denominator r : Slot n → Slot n) := by
    change Measurable (fun X : Slot n => r • (1 : Slot n) + (1-r) • X)
    have scalarId : Measurable (fun X : Slot n => (1-r) • X) :=
      (measurable_id : Measurable (id : Slot n → Slot n)).const_smul (1-r)
    have fixed : Measurable (fun _ : Slot n => r • (1 : Slot n)) := measurable_const
    exact fixed.add scalarId
  have mi : Measurable (fun X : Slot n => (denominator r X)⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hdet : Measurable (fun X : Slot n => (denominator r X).det) :=
      continuous_id.matrix_det.measurable.comp md
    have hadj : Measurable (fun X : Slot n => (denominator r X).adjugate) :=
      continuous_id.matrix_adjugate.measurable.comp md
    exact hdet.inv.smul hadj
  simp only [reweight, ite_eq_right h]
  have diff : Measurable (fun X : Slot n => (1 : Slot n) - r • (denominator r X)⁻¹) :=
    (measurable_const : Measurable (fun _ : Slot n => (1 : Slot n))).sub (mi.const_smul r)
  exact diff.const_smul (1-r)⁻¹

/-- Joint measurability of the response in the anchor-slot
input and the shared matrix in all other active slots. -/
theorem measurable_response {Ω : Type*} [MeasurableSpace Ω]
    {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    {W X : Ω → Slot n} (mW : Measurable W) (mX : Measurable X) :
    Measurable (fun x => response k active r (W x) (X x)) := by
  have mS : Measurable (fun x => testSlots k (W x) active r (X x)) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = k
    · simpa only [testSlots, ite_eq_left hj] using mW
    · by_cases ha : j ∈ active
      · simpa only [testSlots, ite_eq_right hj, ite_eq_left ha, Function.comp_def] using
          (measurable_reweight_fixed (n := n) (r j)).comp mX
      · simp only [testSlots, ite_eq_right hj, ite_eq_right ha]
        exact measurable_const
  exact (mixedContinuous n).cont.measurable.comp mS

theorem integrable_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ} (hr : ∀ j ∈ active, 0 < r j)
    {W X : Ω → Slot n} (mW : Measurable W) (mX : Measurable X)
    (hW : ∀ ω, W ω ∈ Icc (0 : Slot n) 1) (hX : ∀ ω, X ω ∈ Icc (0 : Slot n) 1) :
    Integrable (fun ω => response k active r (W ω) (X ω)) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_response (k := k) (active := active) (r := r) mW mX).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have bounds := response_mem_unit (k := k) hr (hW ω) (hX ω)
      exact (Real.norm_of_nonneg bounds.1).trans_le bounds.2)

private theorem integral_cube {ι : Type*} [Fintype ι] [DecidableEq ι] (p : I)
    (F : (ι → Bool) → ℝ) (hF : ∀ η, F η ∈ Icc (0 : ℝ) 1) :
    (∫ η, F η ∂Measure.pi (fun _ : ι => bernoulliMeasure true false p)) =
      expectation (p : ℝ) F := by
  have hInt : Integrable F (Measure.pi (fun _ : ι => bernoulliMeasure true false p)) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_finite F).aestronglyMeasurable
      (ae_of_all _ fun η => (Real.norm_of_nonneg (hF η).1).trans_le (hF η).2)
  rw [integral_fintype hInt, expectation]
  apply Finset.sum_congr rfl
  intro η _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul, labelWeight]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (bernoulliMeasure true false p).real {η j} = _
  cases hb : η j <;> rw [bernoulliMeasure_real_apply p (measurableSet_singleton _)] <;>
    simp [bitWeight]

private theorem integral_restrict_cube {ι : Type*} [DecidableEq ι] (p : I)
    (s : Finset ι) (F : (↥s → Bool) → ℝ) (hF : ∀ η, F η ∈ Icc (0 : ℝ) 1) :
    (∫ η, F (s.restrict η) ∂boolColorLaw ι p) = expectation (p : ℝ) F := by
  rw [boolColorLaw, integral_restrict_infinitePi _ (measurable_of_finite F).aestronglyMeasurable]
  exact integral_cube p F hF

private theorem dct_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ} (hr : ∀ j ∈ active, 0 < r j)
    {W X : ℕ → Ω → Slot n} {Wlimit Xlimit : Ω → Slot n}
    (mW : ∀ m, Measurable (W m)) (mX : ∀ m, Measurable (X m))
    (bW : ∀ m ω, W m ω ∈ Icc (0 : Slot n) 1) (bX : ∀ m ω, X m ω ∈ Icc (0 : Slot n) 1)
    (lW : ∀ ω, Tendsto (fun m => W m ω) atTop (𝓝 (Wlimit ω)))
    (lX : ∀ ω, Tendsto (fun m => X m ω) atTop (𝓝 (Xlimit ω)))
    (bXlimit : ∀ ω, Xlimit ω ∈ Icc (0 : Slot n) 1) :
    Tendsto (fun m => ∫ ω, response k active r (W m ω) (X m ω) ∂μ) atTop
      (𝓝 (∫ ω, response k active r (Wlimit ω) (Xlimit ω) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun m => (measurable_response (k := k) (active := active) (r := r) (mW m) (mX m)).aestronglyMeasurable
  · exact integrable_const 1
  · intro m
    exact ae_of_all _ (fun ω => by
      have bounds := response_mem_unit (k := k) hr (bW m ω) (bX m ω)
      exact (Real.norm_of_nonneg bounds.1).trans_le bounds.2)
  · apply ae_of_all μ
    intro ω
    have pair : Tendsto (fun m => (W m ω, X m ω)) atTop (𝓝 (Wlimit ω, Xlimit ω)) :=
      (lW ω).prodMk_nhds (lX ω)
    have c : ContinuousAt (fun q : Slot n × Slot n => response k active r q.1 q.2)
        (Wlimit ω, Xlimit ω) := continuousAt_response (k := k) (W := Wlimit ω) hr (bXlimit ω)
    have combined := Filter.Tendsto.comp
      (f := fun m : ℕ => (W m ω, X m ω))
      (g := fun q : Slot n × Slot n => response k active r q.1 q.2) c.tendsto pair
    simpa only [Function.comp_def] using combined

/-- A deterministic normalized PSD series satisfies the exact
one-anchor non-strict replacement under independent Boolean
labels. The same colored series is used in all other slots. -/
theorem replacement_bool (p : I) (V : ℕ → Slot n)
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n))
    (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (hr : ∀ j ∈ active, 0 < r j) :
    (p : ℝ) * (∫ η, response k active r 1 (colored V η) ∂boolColorLaw ℕ p) ≤
      ∫ η, response k active r (colored V η) (colored V η) ∂boolColorLaw ℕ p := by
  let μ := boolColorLaw ℕ p
  let X (m : ℕ) (η : ℕ → Bool) := completedColor V η m
  let Y (η : ℕ → Bool) := colored V η
  have identity : (1 : Slot n) ∈ Icc (0 : Slot n) 1 :=
    ⟨(Matrix.PosDef.one : (1 : Slot n).PosDef).posSemidef.nonneg, le_rfl⟩
  have mX (m : ℕ) : Measurable (X m) :=
    (measurable_of_finite (selected (completedCloud V m))).comp
      (Finset.measurable_restrict (Finset.range (m+1)))
  have bX (m : ℕ) (η : ℕ → Bool) : X m η ∈ Icc (0 : Slot n) 1 :=
    completedColor_mem_interval hV total η m
  have bY (η : ℕ → Bool) : Y η ∈ Icc (0 : Slot n) 1 := colored_mem_interval hV total η
  have lX (η : ℕ → Bool) : Tendsto (fun m => X m η) atTop (𝓝 (Y η)) :=
    completedColor_tendsto hV total η
  have left := dct_response (μ := μ) (k := k) hr
    (W := fun _ _ => 1) (Wlimit := fun _ => 1) (fun _ => measurable_const) mX
    (fun _ _ => identity) bX (fun _ => tendsto_const_nhds) lX bY
  have right := dct_response (μ := μ) (k := k) hr mX mX bX bX lX lX bY
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul left) right (fun m => ?_)
  let U := completedCloud V m
  let Z := selected U
  have unitZ (η) : Z η ∈ Icc (0 : Slot n) 1 :=
    selected_mem_interval U (completedCloud_nonneg hV total m) (completedCloud_total V m) η
  have finite := finite_cloud_replacement p.2.1 p.2.2 U
    (completedCloud_nonneg hV total m) (completedCloud_total V m) k active r hr
  change (p : ℝ) * expectation (p : ℝ) (fun η => response k active r 1 (Z η)) ≤
    expectation (p : ℝ) (fun η => response k active r (Z η) (Z η)) at finite
  rw [← integral_restrict_cube p (Finset.range (m+1)) _
      (fun η => response_mem_unit (k := k) hr identity (unitZ η)),
    ← integral_restrict_cube p (Finset.range (m+1)) _
      (fun η => response_mem_unit (k := k) hr (unitZ η) (unitZ η))] at finite
  exact finite

/-- Read a label used in the actual Prop-valued Poisson product
as the Boolean label used by the finite-cube proof. -/
def toBit (b : Prop) : Bool := by
  classical
  exact if b then true else false

def coloredProp {ι : Type*} (V : ι → Slot n) (η : ι → Prop) : Slot n :=
  colored V (fun j => toBit (η j))

open Classical in
theorem coloredProp_eq_tsum {ι : Type*} (V : ι → Slot n) (η : ι → Prop) :
    coloredProp V η = ∑' j, if η j then V j else 0 := by
  unfold coloredProp colored
  apply tsum_congr
  intro j
  by_cases h : η j <;> simp [toBit, h, R192.BernoulliReplacement.indicator]

theorem measurable_coloredProp {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {V : Ω → ι → Slot n} {η : Ω → ι → Prop}
    (hV : ∀ j, Measurable (fun ω => V ω j)) (hη : Measurable η) :
    Measurable (fun ω => coloredProp (V ω) (η ω)) :=
  measurable_colored hV (Measurable.of_eval (fun j =>
    (measurable_of_countable toBit).comp ((measurable_pi_apply j).comp hη)))

/-- The exact fixed-cloud bridge to the Prop-valued countable
Bernoulli field. The enumeration only chooses the finite
prefixes; it does not change the product law or the series. -/
theorem replacement_prop {ι : Type*} (e : ℕ ≃ ι) (p : I) (V : ι → Slot n)
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Slot n))
    (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (hr : ∀ j ∈ active, 0 < r j) :
    (p : ℝ) * (∫ η, response k active r 1 (coloredProp V η) ∂propColorLaw ι p) ≤
      ∫ η, response k active r (coloredProp V η) (coloredProp V η) ∂propColorLaw ι p := by
  let reindex : (ι → Prop) ≃ᵐ (ℕ → Prop) := MeasurableEquiv.piCongrLeft (fun _ : ℕ => Prop) e.symm
  let mapBits (η : ℕ → Prop) (j : ℕ) := toBit (η j)
  let lift := mapBits ∘ reindex
  have mBits : Measurable mapBits :=
    Measurable.of_eval (fun j => (measurable_of_countable toBit).comp (measurable_pi_apply j))
  have mLift : Measurable lift := mBits.comp reindex.measurable
  have mapIndex : (propColorLaw ι p).map reindex = propColorLaw ℕ p :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => bernoulliMeasure True False p) e.symm
  have push : (propColorLaw ι p).map lift = boolColorLaw ℕ p := by
    change (propColorLaw ι p).map (mapBits ∘ reindex) = _
    rw [← Measure.map_map mBits reindex.measurable, mapIndex, propColorLaw, boolColorLaw]
    change (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False p)).map
      (fun η j => toBit (η j)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ : ℕ => measurable_of_countable toBit)]
    simp [toBit, map_bernoulliMeasure]
  let U (j : ℕ) := V (e j)
  have positive (j) : 0 ≤ U j := hV (e j)
  have normalized : HasSum U (1 : Slot n) := e.hasSum_iff.2 total
  have readBit (η : ι → Prop) (j : ℕ) : lift η j = toBit (η (e j)) := by
    change toBit ((Equiv.piCongrLeft (fun _ : ℕ => Prop) e.symm) η j) = _
    simp only [Equiv.piCongrLeft_apply, Equiv.symm_symm, eq_rec_constant]
  have equality (η : ι → Prop) : colored U (lift η) = coloredProp V η := by
    simp only [coloredProp, colored, U, readBit]
    exact e.tsum_eq (fun j => R192.BernoulliReplacement.indicator (toBit (η j)) • V j)
  have mCol : Measurable (colored U) :=
    measurable_colored (fun _ => measurable_const) measurable_id
  have mLeft := measurable_response (k := k) (active := active) (r := r) (W := fun _ => 1) measurable_const mCol
  have mRight := measurable_response (k := k) (active := active) (r := r) mCol mCol
  have step := replacement_bool p U positive normalized k active r hr
  rw [← push] at step
  rw [integral_map mLift.aemeasurable mLeft.aestronglyMeasurable,
    integral_map mLift.aemeasurable mRight.aestronglyMeasurable] at step
  simpa only [equality] using step

end
end KiwiLean.R192.CountableCloudReplacement
