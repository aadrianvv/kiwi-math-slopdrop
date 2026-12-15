import KiwiLean.R192.AnchoredPooledSums
import KiwiLean.R192.StableMatrixPositive
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# R192 §2: raw pooled matrix and its labeled first-color readout

The actual marked sample, not a surrogate family of matrices,
supplies the rank-one PSD atoms. They vanish at padded indices.
Their complete sum is S+rT, and their first-color sum is S.
Both series are proven to converge almost surely under the real
pooled experiment.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Matrix
open scoped Classical Matrix unitInterval

namespace KiwiLean.R192.AnchoredPooledMatrices

open PositiveStableLaw StableMatrixLaplace StableBandMatrixReadout StableBandSummability
  StableBandCoupling PooledBandMatrixLaw AnchoredPooledSums CountableLaplaceAssembly FiniteMarkedPoisson
  FiniteMarkedThinning PaddedMarkedThinning StableJumpScaling StableGeometricBands

variable {A ι : Type*} [MeasurableSpace A]

noncomputable def rawAtom (dir : A → ι → ℝ) (pool : ℤ → ℕ × (ℕ → ℝ × A))
    (u : ℤ × ℕ) : Matrix ι ι ℝ :=
  if u.2 < (pool u.1).1 then rankOne dir ((pool u.1).2 u.2) else 0

omit [MeasurableSpace A] in
private theorem rawAtom_apply (dir : A → ι → ℝ) (z : PooledState (ℝ × A)) (i j : ι) (u : ℤ × ℕ) :
    rawAtom dir z.1 u i j = rawFlat (fun x => rankOne dir x i j) z u := by
  by_cases h : u.2 < (z.1 u.1).1 <;> simp [rawAtom, rawFlat, countedWeight, h]

omit [MeasurableSpace A] in
theorem rawAtom_posSemidef [Fintype ι] (dir : A → ι → ℝ)
    (pool : ℤ → ℕ × (ℕ → ℝ × A)) (u : ℤ × ℕ) : (rawAtom dir pool u).PosSemidef := by
  unfold rawAtom
  split_ifs
  · let z := (pool u.1).2 u.2
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      change (dir z.2 j * dir z.2 i) * mark z.1 = (dir z.2 i * dir z.2 j) * mark z.1
      rw [mul_comm (dir z.2 j) (dir z.2 i)]
    · intro x
      rw [star_trivial, ← qform_eq, qform_rankOne]
      exact MarkedStableLaplace.observable_nonneg (fun y => sq_nonneg (x ⬝ᵥ dir y)) z
  · exact Matrix.PosSemidef.zero

omit [MeasurableSpace A] in
private theorem weight_bound (dir : A → ι → ℝ) (bounded : ∀ u i, |dir u i| ≤ 1)
    (i j : ι) (z : ℝ × A) : ‖rankOne dir z i j‖ ≤ mark z.1 := by
  change ‖(dir z.2 i * dir z.2 j) * mark z.1‖ ≤ mark z.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mark_nonneg _)]
  exact mul_le_of_le_one_left (mark_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)).trans (bounded _ _))

theorem measurable_rawAtom (dir : A → ι → ℝ) (dm : ∀ i, Measurable (fun x => dir x i))
    (u : ℤ × ℕ) : Measurable (fun pool => rawAtom dir pool u) := by
  apply Measurable.of_eval_matrix _
  intro i j
  let g (x : ℝ × A) := rankOne dir x i j
  have gm : Measurable g :=
    (((dm i).comp measurable_snd).mul ((dm j).comp measurable_snd)).mul
      (measurable_mark.comp measurable_fst)
  have fg : Measurable (fun pool : ℤ → ℕ × (ℕ → ℝ × A) => g ((pool u.1).2 u.2)) :=
    gm.comp ((measurable_pi_apply u.2).comp (measurable_snd.comp (measurable_pi_apply u.1)))
  have gate : MeasurableSet {pool : ℤ → ℕ × (ℕ → ℝ × A) | u.2 < (pool u.1).1} :=
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply u.1))
  have eq : (fun pool => rawAtom dir pool u i j) =
      (fun pool => if u.2 < (pool u.1).1 then g ((pool u.1).2 u.2) else 0) := by
    funext pool
    by_cases h : u.2 < (pool u.1).1 <;> simp [rawAtom, h, g]
  rw [eq]
  exact fg.ite gate measurable_const

set_option maxHeartbeats 600000 in
/-- Deterministically, if the pooled scalar size is finite, both
actual sums of raw atoms agree with the intended two matrices. -/
theorem pooled_matrix_hasSum {r : ℝ} (hr : 0 < r) (dir : A → ι → ℝ)
    (bounded : ∀ u i, |dir u i| ≤ 1) (z : PooledState (ℝ × A))
    (size : Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (z.1 k))) :
    HasSum (rawAtom dir z.1) (bandMatrix dir (splitAndUndo hr z).1 +
      r • bandMatrix dir (splitAndUndo hr z).2) ∧
      HasSum (fun u : ℤ × ℕ => if u.2 ∈ z.2 u.1 then rawAtom dir z.1 u else 0)
        (bandMatrix dir (splitAndUndo hr z).1) := by
  have sizeFlat : Summable (rawFlat (fun x : ℝ × A => mark x.1) z) :=
    summable_rawFlat_nonneg (fun x : ℝ × A => mark_nonneg x.1) size
  have point (i j : ι) :
      HasSum (fun u : ℤ × ℕ => rawAtom dir z.1 u i j)
        (bandMatrix dir (splitAndUndo hr z).1 i j + r * bandMatrix dir (splitAndUndo hr z).2 i j) ∧
      HasSum (fun u : ℤ × ℕ => (if u.2 ∈ z.2 u.1 then rawAtom dir z.1 u else 0) i j)
        (bandMatrix dir (splitAndUndo hr z).1 i j) := by
    let g (x : ℝ × A) := rankOne dir x i j
    have bound (u : ℤ × ℕ) : ‖rawFlat g z u‖ ≤ rawFlat (fun x : ℝ × A => mark x.1) z u := by
      unfold rawFlat countedWeight
      by_cases h : u.2 < (z.1 u.1).1
      · simpa only [ite_eq_left h] using weight_bound dir bounded i j ((z.1 u.1).2 u.2)
      · simp [h]
    have first : Summable (firstFlat g z) := Summable.of_norm_bounded sizeFlat fun u => by
      by_cases h : u.2 ∈ z.2 u.1
      · simpa only [firstFlat, ite_eq_left h] using bound u
      · rw [firstFlat, ite_eq_right h, norm_zero]
        unfold rawFlat countedWeight
        split_ifs <;> first | exact le_rfl | exact mark_nonneg _
    have second : Summable (secondFlat g z) := Summable.of_norm_bounded sizeFlat fun u => by
      by_cases h : u.2 ∈ z.2 u.1
      · rw [secondFlat, ite_eq_left h, norm_zero]
        unfold rawFlat countedWeight
        split_ifs <;> first | exact le_rfl | exact mark_nonneg _
      · simpa only [secondFlat, ite_eq_right h] using bound u
    have scaled (x : ℝ × A) : g ((markedDilation A hr).symm x) = r⁻¹ * g x := by
      change dir x.2 i * dir x.2 j * mark ((markedDilation A hr).symm x).1 =
        r⁻¹ * (dir x.2 i * dir x.2 j * mark x.1)
      rw [mark_dilation_symm hr]
      ring
    obtain ⟨eq1, eq2⟩ := pooled_observed_decomposition hr scaled z first second
    have raw : Summable (rawFlat g z) := Summable.of_norm_bounded sizeFlat bound
    have rawSum : (∑' u, rawFlat g z u) = ∑' k, markedSum g (z.1 k) := by
      rw [raw.tsum_prod]
      apply tsum_congr
      intro k
      change (∑' l, countedWeight g (z.1 k) l) = _
      exact tsum_countedWeight g (z.1 k)
    have l : (fun u : ℤ × ℕ => (if u.2 ∈ z.2 u.1 then rawAtom dir z.1 u else 0) i j) = firstFlat g z := by
      funext u
      by_cases h : u.2 ∈ z.2 u.1 <;> simp [firstFlat, h, rawAtom_apply, g]
    constructor
    · simp_rw [rawAtom_apply]
      change HasSum (rawFlat g z) ((∑' k, observedSum g ((splitAndUndo hr z).1 k)) +
        r * ∑' k, observedSum g ((splitAndUndo hr z).2 k))
      rw [← eq2, ← rawSum]
      exact raw.hasSum
    · rw [l]
      change HasSum (firstFlat g z) (∑' k, observedSum g ((splitAndUndo hr z).1 k))
      rw [eq1]
      exact first.hasSum
  constructor
  · apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    exact (point i j).1
  · exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => (point i j).2

variable [Nonempty A]

omit [Nonempty A] in
private theorem measurableSet_sizeConverges :
    MeasurableSet {z : ℤ → Sample (ℝ × A) | Summable (fun k : ℤ => observedSum (fun x : ℝ × A => mark x.1) (z k))} := by
  classical
  let e := Equiv.intEquivNat.symm
  let X (n : ℕ) (η : ℤ → Sample (ℝ × A)) := observedSum (fun x : ℝ × A => mark x.1) (η (e n))
  have ms (n : ℕ) : Measurable (X n) := (measurable_observedSum
    (measurable_mark.comp measurable_fst)).comp (measurable_pi_apply _)
  have ns (n : ℕ) (η : ℤ → Sample (ℝ × A)) : 0 ≤ X n η :=
    observedSum_nonneg (fun z : ℝ × A => mark_nonneg z.1) (η (e n))
  have eq :
      {z : ℤ → Sample (ℝ × A) | Summable (fun k : ℤ => observedSum (fun x : ℝ × A => mark x.1) (z k))} =
      {z | 0 < expNegSum (fun n => X n z)} := by
    ext z
    change Summable (fun k : ℤ => observedSum (fun x : ℝ × A => mark x.1) (z k)) ↔
      0 < expNegSum (fun n => X n z)
    rw [← e.summable_iff]
    change Summable (fun n => X n z) ↔ 0 < expNegSum (fun n => X n z)
    by_cases h : Summable (fun n => X n z) <;> simp [expNegSum, h, Real.exp_pos]
  rw [eq]
  exact measurableSet_lt measurable_const (measurable_expNegSum ms ns)

/-- The pooled state has genuinely summable total jump sizes almost
surely, transported from the two equal-law original-sized samples. -/
theorem pooledSize_summable_ae (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) :
    ∀ᵐ z ∂pooledWithLabels ν α hr, Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (z.1 k)) := by
  let μ := bandArrayLaw ν α hr
  let Good (η : ℤ → Sample (ℝ × A)) := Summable (fun k : ℤ => observedSum (fun x : ℝ × A => mark x.1) (η k))
  have good : ∀ᵐ η ∂μ, Good η := bandSize_summable_ae ν hα hα₁ hr
  have both : ∀ᵐ z ∂μ.prod μ, Good z.1 ∧ Good z.2 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae good).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae good)
  have goodMeas : MeasurableSet {z : (ℤ → Sample (ℝ × A)) × (ℤ → Sample (ℝ × A)) |
      Good z.1 ∧ Good z.2} :=
    (measurableSet_sizeConverges.preimage measurable_fst).inter
      (measurableSet_sizeConverges.preimage measurable_snd)
  have mapped : (pooledWithLabels ν α hr).map (splitAndUndo hr) = μ.prod μ :=
    pooledBand_equal_copies ν α hr
  rw [← mapped] at both
  exact ((ae_map_iff (measurable_splitAndUndo hr).aemeasurable goodMeas).mp both).mono
    (fun z h => pooled_size_from_components hr z h.1 h.2)

/-- The exact a.e. raw matrix identities on the actual uncolored
marked pool and its independent labels. -/
theorem pooled_matrix_hasSum_ae (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → ι → ℝ)
    (bounded : ∀ u i, |dir u i| ≤ 1) :
    ∀ᵐ z ∂pooledWithLabels ν α hr,
      HasSum (rawAtom dir z.1) (bandMatrix dir (splitAndUndo hr z).1 +
        r • bandMatrix dir (splitAndUndo hr z).2) ∧
      HasSum (fun u : ℤ × ℕ => if u.2 ∈ z.2 u.1 then rawAtom dir z.1 u else 0)
        (bandMatrix dir (splitAndUndo hr z).1) :=
  (pooledSize_summable_ae ν hα hα₁ hr).mono (fun z h => pooled_matrix_hasSum hr dir bounded z h)

/-- Integer-band version of the literal Bernoulli color readout. -/
def integerLabelField (labels : ℤ → Set ℕ) (u : ℤ × ℕ) : Prop := u.2 ∈ labels u.1

theorem measurable_integerLabelField : Measurable integerLabelField :=
  Measurable.of_eval (fun u => (measurable_pi_apply u.2).comp
    (MeasurableEquiv.setOfPred.symm.measurable.comp (measurable_pi_apply u.1)))

theorem integerLabelField_law (p : I) :
    (Measure.infinitePi (fun _ : ℤ => labelsLaw p)).map integerLabelField =
      Measure.infinitePi (fun _ : ℤ × ℕ => ProbabilityTheory.bernoulliMeasure True False p) := by
  let e := MeasurableEquiv.curry ℤ ℕ Prop
  let f (labels : ℤ → Set ℕ) (n : ℤ) (k : ℕ) := k ∈ labels n
  have rev : Measurable (fun s : Set ℕ => fun k : ℕ => k ∈ s) := MeasurableEquiv.setOfPred.symm.measurable
  have fm : Measurable f := Measurable.of_eval (fun n => rev.comp (measurable_pi_apply n))
  have eq : integerLabelField = e.symm ∘ f := rfl
  have row : (labelsLaw p).map (fun s : Set ℕ => fun k : ℕ => k ∈ s) =
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.bernoulliMeasure True False p) := by
    have meas : Measurable (fun h : ℕ → Prop => {k | h k}) := MeasurableEquiv.setOfPred.measurable
    rw [labelsLaw, ProbabilityTheory.setBernoulli_eq_map, Measure.map_map rev meas]
    change (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.bernoulliMeasure True False p)).map id = _
    rw [Measure.map_id]
  rw [eq, ← Measure.map_map e.symm.measurable fm,
    Measure.infinitePi_map_pi _ (fun _ => rev)]
  simp_rw [row]
  exact Measure.infinitePi_map_curry_symm (fun _ _ => ProbabilityTheory.bernoulliMeasure True False p)

theorem pooled_label_product (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (pooledWithLabels ν α hr).map (Prod.map id integerLabelField) =
      (pooledSampler ν α hr).prod
        (Measure.infinitePi (fun _ : ℤ × ℕ => ProbabilityTheory.bernoulliMeasure True False
          (stableFirstProb α r))) := by
  rw [pooledWithLabels, ← Measure.map_prod_map _ _ measurable_id measurable_integerLabelField,
    Measure.map_id, integerLabelField_law]

end KiwiLean.R192.AnchoredPooledMatrices
