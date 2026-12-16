import KiwiLean.R192.AnchoredPooledMatrices
import KiwiLean.R192.StableMatrixPartitionLaw
import KiwiLean.R192.AnchorCloudReplacement

/-!
# R192 §2: the actual normalized anchor-cloud witness

The fixed reference law is the canonical stable matrix law, used in
both slots. At each positive anchor, the uncolored pooled rank-one
series is positive definite almost surely. Conjugating its actual
summands by the inverse square root yields PSD atoms summing to I.
Its Bernoulli-selected series has precisely the law of the anchored
matrix under the fixed iid reference law.
-/

set_option autoImplicit false

open MeasureTheory Set Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal unitInterval

namespace KiwiLean.R192.StableAnchorWitness

open ResolventMonotonicity PositiveAnchorChange MixedBoundFromAnchors AnchorCloudReplacement
  CountableCloudReplacement
open PositiveStableLaw MarkedStableLaplace StableMatrixPositive StableMatrixPartitionLaw
  StableBandMatrixReadout PooledBandMatrixLaw AnchoredPooledMatrices StableJumpScaling PaddedMarkedThinning
open FiniteMarkedPoisson CountableLaplaceAssembly

noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A] {n : ℕ}

abbrev Entries (n : ℕ) := Fin n → Fin n → ℝ
abbrev BandPool (A : Type*) := ℤ → ℕ × (ℕ → ℝ × A)

noncomputable def canonicalLaw (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    (dir : A → Fin n → ℝ) : Measure (Entries n) :=
  (markedCloud ν α).map (canonicalEntries dir)

theorem canonicalLaw_probability (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    (dir : A → Fin n → ℝ) (dm : ∀ i, Measurable (fun u => dir u i)) :
    IsProbabilityMeasure (canonicalLaw ν α dir) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_canonicalEntries dir dm).aemeasurable).mpr
    inferInstance

noncomputable def canonicalPairLaw (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    (dir : A → Fin n → ℝ) : Measure (Entries n × Entries n) :=
  (canonicalLaw ν α dir).prod (canonicalLaw ν α dir)

def firstMatrix (x : Entries n × Entries n) : Mat n := Matrix.of x.1

def secondMatrix (x : Entries n × Entries n) : Mat n := Matrix.of x.2

theorem measurable_firstMatrix : Measurable (firstMatrix (n := n)) :=
  (Matrix.measurable_of _ _ _).comp measurable_fst

theorem measurable_secondMatrix : Measurable (secondMatrix (n := n)) :=
  (Matrix.measurable_of _ _ _).comp measurable_snd

private theorem measurableSet_posDef : MeasurableSet {X : Mat n | X.PosDef} := by
  have eq : {X : Mat n | X.PosDef} = {X : Mat n | 0 ≤ X} ∩ {X : Mat n | X.det ≠ 0} := by
    ext X
    change X.PosDef ↔ 0 ≤ X ∧ X.det ≠ 0
    exact ⟨fun h => ⟨h.posSemidef.nonneg, h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
      fun ⟨h, h'⟩ => h.posSemidef.posDef_iff_det_ne_zero.mpr h'⟩
  rw [eq]
  exact ((isClosed_le continuous_const continuous_id).measurableSet).inter
    ((continuous_id.matrix_det.measurable.eq_const (0 : ℝ)).setOf.compl)


theorem canonicalLaw_positive [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    ∀ᵐ x ∂canonicalLaw ν α dir, (Matrix.of x).PosDef :=
  (ae_map_iff (measurable_canonicalEntries dir (fun i => (dc i).measurable)).aemeasurable
    (measurableSet_posDef.preimage (Matrix.measurable_of _ _ _))).mpr
    (matrix_posDef_ae ν hα hα₁ dir dc bounded span)

/-- Same uncolored total used in every normalized atom. -/
noncomputable def rawTotal (dir : A → Fin n → ℝ) (pool : BandPool A) : Mat n :=
  ∑' j : ℤ × ℕ, rawAtom dir pool j

omit [Nonempty A] in
theorem measurable_rawTotal (dir : A → Fin n → ℝ) (dm : ∀ i, Measurable (fun u => dir u i)) :
    Measurable (rawTotal dir) :=
  Measurable.tsum (fun j => measurable_rawAtom dir dm j)

private def entryPair {r : ℝ} (hr : 0 < r) (dir : A → Fin n → ℝ)
    (z : BandPool A × (ℤ → Set ℕ)) : Entries n × Entries n :=
  Prod.map (fun x i j => bandMatrix dir x i j) (fun x i j => bandMatrix dir x i j)
    (splitAndUndo hr z)

omit [Nonempty A] in
private theorem measurable_entryPair {r : ℝ} (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) :
    Measurable (entryPair hr dir) :=
  ((measurable_bandMatrix_entries dir dm).prodMap
    (measurable_bandMatrix_entries dir dm)).comp (measurable_splitAndUndo hr)

theorem rawTotal_posDef_ae [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    ∀ᵐ pool ∂pooledSampler ν α hr, (rawTotal dir pool).PosDef := by
  let μ := canonicalLaw ν α dir
  let p := stableFirstProb α r
  have dm (i : Fin n) : Measurable (fun u => dir u i) := (dc i).measurable
  have p0 : ∀ᵐ x ∂μ, (Matrix.of x).PosDef :=
    canonicalLaw_positive ν hα hα₁ dir dc bounded span
  have both : ∀ᵐ x ∂μ.prod μ, (firstMatrix x).PosDef ∧ (secondMatrix x).PosDef :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae p0).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae p0)
  have measBoth : MeasurableSet {x | (firstMatrix (n := n) x).PosDef ∧ (secondMatrix x).PosDef} :=
    (measurableSet_posDef.preimage measurable_firstMatrix).inter
      (measurableSet_posDef.preimage measurable_secondMatrix)
  have law : (pooledWithLabels ν α hr).map (entryPair hr dir) = μ.prod μ :=
    pooledBand_canonical_matrix_iid ν hα hα₁ hr dir dm bounded
  rw [← law] at both
  have component : ∀ᵐ z ∂pooledWithLabels ν α hr,
      (bandMatrix dir (splitAndUndo hr z).1).PosDef ∧ (bandMatrix dir (splitAndUndo hr z).2).PosDef :=
    (ae_map_iff (measurable_entryPair hr dir dm).aemeasurable measBoth).mp both
  have positive : ∀ᵐ z ∂pooledWithLabels ν α hr, (rawTotal dir z.1).PosDef := by
    filter_upwards [component, pooled_matrix_hasSum_ae ν hα hα₁ hr dir bounded] with z h e
    rw [rawTotal, e.1.tsum_eq]
    exact h.1.add_posSemidef (h.2.posSemidef.smul hr.le)
  have fstMap : MeasurePreserving Prod.fst (pooledWithLabels ν α hr) (pooledSampler ν α hr) :=
    measurePreserving_fst (ν := Measure.infinitePi (fun _ : ℤ => labelsLaw p))
  rw [← fstMap.map_eq]
  exact (ae_map_iff fstMap.measurable.aemeasurable
    (measurableSet_posDef.preimage (measurable_rawTotal dir dm))).mpr positive

/-- The normalized atom uses only uncolored information. -/
noncomputable def normalizedAtom (dir : A → Fin n → ℝ) (pool : BandPool A) (j : ℤ × ℕ) : Mat n :=
  (CFC.sqrt (rawTotal dir pool))⁻¹ * rawAtom dir pool j * (CFC.sqrt (rawTotal dir pool))⁻¹

omit [Nonempty A] in
theorem measurable_normalizedAtom (dir : A → Fin n → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) (j : ℤ × ℕ) :
    Measurable (fun pool => normalizedAtom dir pool j) := by
  let P := fun pool => CFC.sqrt (rawTotal dir pool)
  have mp : Measurable P := CFC.measurable_sqrt.comp (measurable_rawTotal dir dm)
  have mi : Measurable (fun X : Mat n => X⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact ((mi.comp mp).mul (measurable_rawAtom dir dm j)).mul (mi.comp mp)

omit [MeasurableSpace A] [Nonempty A] in
private theorem normalizedAtom_hasSum (dir : A → Fin n → ℝ) (pool : BandPool A)
    (positive : (rawTotal dir pool).PosDef)
    (finite : HasSum (rawAtom dir pool) (rawTotal dir pool)) :
    (∀ j, 0 ≤ normalizedAtom dir pool j) ∧ HasSum (normalizedAtom dir pool) (1 : Mat n) := by
  let Q := CFC.sqrt (rawTotal dir pool)
  have hQ : Q.PosDef := sqrt_posDef positive
  have invHerm : (Q⁻¹)ᴴ = Q⁻¹ := hQ.inv.isHermitian
  have hunit := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have normalize_one : Q⁻¹ * rawTotal dir pool * Q⁻¹ = 1 := by
    rw [← sqrt_square positive.posSemidef]
    change Q⁻¹ * (Q * Q) * Q⁻¹ = 1
    rw [← mul_assoc Q⁻¹ Q Q, Matrix.nonsing_inv_mul _ hunit, one_mul, Matrix.mul_nonsing_inv _ hunit]
  refine ⟨fun j => ?_, ?_⟩
  · change 0 ≤ Q⁻¹ * rawAtom dir pool j * Q⁻¹
    exact (invHerm ▸ (rawAtom_posSemidef dir pool j).conjTranspose_mul_mul_same Q⁻¹).nonneg
  · have sum := (finite.mul_left Q⁻¹).mul_right Q⁻¹
    rw [normalize_one] at sum
    exact sum

omit [Nonempty A] in
/-- The summability event is measurable on the uncolored pool alone:
look at the nonnegative scalar jump sizes, not at a matrix event. -/
private theorem measurableSet_pooledSizeConverges :
    MeasurableSet {pool : BandPool A |
      Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (pool k))} := by
  let e := Equiv.intEquivNat.symm
  let X (n : ℕ) (pool : BandPool A) := markedSum (fun x : ℝ × A => mark x.1) (pool (e n))
  have ms (n : ℕ) : Measurable (X n) :=
    (measurable_markedSum (measurable_mark.comp measurable_fst)).comp (measurable_pi_apply _)
  have ns (n : ℕ) (pool : BandPool A) : 0 ≤ X n pool :=
    Finset.sum_nonneg (fun _ _ => mark_nonneg _)
  have eq : {pool : BandPool A |
      Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (pool k))} =
      {pool | 0 < expNegSum (fun n => X n pool)} := by
    ext pool
    change Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (pool k)) ↔
      0 < expNegSum (fun n => X n pool)
    rw [← e.summable_iff]
    change Summable (fun n => X n pool) ↔ 0 < expNegSum (fun n => X n pool)
    by_cases h : Summable (fun n => X n pool) <;> simp [expNegSum, h, Real.exp_pos]
  rw [eq]
  exact measurableSet_lt measurable_const (measurable_expNegSum ms ns)

private theorem normalized_ae [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    ∀ᵐ pool ∂pooledSampler ν α hr,
      (∀ j, 0 ≤ normalizedAtom dir pool j) ∧ HasSum (normalizedAtom dir pool) (1 : Mat n) := by
  have fstMap : MeasurePreserving Prod.fst (pooledWithLabels ν α hr) (pooledSampler ν α hr) :=
    measurePreserving_fst (ν := Measure.infinitePi (fun _ : ℤ => labelsLaw (stableFirstProb α r)))
  have raw : ∀ᵐ pool ∂pooledSampler ν α hr,
      Summable (fun k => markedSum (fun x : ℝ × A => mark x.1) (pool k)) := by
    rw [← fstMap.map_eq]
    exact (ae_map_iff fstMap.measurable.aemeasurable measurableSet_pooledSizeConverges).mpr
      (pooledSize_summable_ae ν hα hα₁ hr)
  filter_upwards [rawTotal_posDef_ae ν hα hα₁ hr dir dc bounded span, raw] with pool hp hs
  have sum := (pooled_matrix_hasSum hr dir bounded (pool, fun _ => ∅) hs).1.summable
  exact normalizedAtom_hasSum dir pool hp sum.hasSum

/-- The actual conditioned normalized matrix law for one anchor.
The input law here is always the same canonical matrix pair. -/
theorem actual_anchor_map (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1) :
    (canonicalPairLaw ν α dir).map (fun x => anchorMatrix (firstMatrix x) (secondMatrix x) r) =
      ((pooledSampler ν α hr).prod (propColorLaw (ℤ × ℕ) (stableFirstProb α r))).map
        (cloudColor (normalizedAtom dir)) := by
  have eqPair : (pooledWithLabels ν α hr).map (entryPair hr dir) = canonicalPairLaw ν α dir :=
    pooledBand_canonical_matrix_iid ν hα hα₁ hr dir dm bounded
  have aMeas : Measurable (fun x : Entries n × Entries n =>
      anchorMatrix (firstMatrix x) (secondMatrix x) r) :=
    measurable_anchor measurable_firstMatrix measurable_secondMatrix r
  have colorMeas : Measurable (cloudColor (normalizedAtom dir)) :=
    measurable_cloudColor (measurable_normalizedAtom dir dm)
  have labelMeas : Measurable (Prod.map (id : BandPool A → BandPool A) integerLabelField) :=
    measurable_id.prodMap measurable_integerLabelField
  rw [← eqPair, Measure.map_map aMeas (measurable_entryPair hr dir dm)]
  change _ =
    ((pooledSampler ν α hr).prod (Measure.infinitePi (fun _ : ℤ × ℕ =>
      ProbabilityTheory.bernoulliMeasure True False (stableFirstProb α r)))).map _
  rw [← pooled_label_product ν α hr, Measure.map_map colorMeas labelMeas]
  apply Measure.map_congr
  filter_upwards [pooled_matrix_hasSum_ae ν hα hα₁ hr dir bounded] with z h
  let S : Mat n := bandMatrix dir (splitAndUndo hr z).1
  let T : Mat n := bandMatrix dir (splitAndUndo hr z).2
  let Q := CFC.sqrt (rawTotal dir z.1)
  have eqTotal : rawTotal dir z.1 = S + r • T := h.1.tsum_eq
  have eqSelected : HasSum (fun j : ℤ × ℕ => if j.2 ∈ z.2 j.1 then rawAtom dir z.1 j else 0) S := h.2
  have conjSum := (eqSelected.mul_left Q⁻¹).mul_right Q⁻¹
  have eqConj : HasSum (fun j => if integerLabelField z.2 j then normalizedAtom dir z.1 j else 0)
      (Q⁻¹ * S * Q⁻¹) := by
    have term :
        (fun j : ℤ × ℕ => Q⁻¹ * (if j.2 ∈ z.2 j.1 then rawAtom dir z.1 j else 0) * Q⁻¹) =
          (fun j : ℤ × ℕ => if integerLabelField z.2 j then normalizedAtom dir z.1 j else 0) := by
      funext j
      change Q⁻¹ * (if j.2 ∈ z.2 j.1 then rawAtom dir z.1 j else 0) * Q⁻¹ =
        if j.2 ∈ z.2 j.1 then Q⁻¹ * rawAtom dir z.1 j * Q⁻¹ else 0
      split_ifs <;> simp
    rw [← term]
    exact conjSum
  change anchorMatrix S T r = coloredProp (normalizedAtom dir z.1) (integerLabelField z.2)
  rw [coloredProp_eq_tsum, eqConj.tsum_eq, anchorMatrix, ← eqTotal]

/-- The data of the actual fixed-anchor cloud. Its uncolored law
and normalized atoms are exposed so that geometric occurrence
events can be proved for this very same witness. -/
noncomputable def anchorCloudData [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    AnchorCloudWitness (Ξ := BandPool A) (ι := ℤ × ℕ)
      α firstMatrix secondMatrix (canonicalPairLaw ν α dir) r := by
  have dm (i : Fin n) : Measurable (fun u => dir u i) := (dc i).measurable
  refine {
    uncoloredLaw := pooledSampler ν α hr
    finite := ?_
    probability := stableFirstProb α r
    probability_eq := ?_
    atoms := normalizedAtom dir
    measurable_atoms := measurable_normalizedAtom dir dm
    normalized := normalized_ae ν hα hα₁ hr dir dc bounded span
    anchor_map := actual_anchor_map ν hα hα₁ hr dir dm bounded
  }
  · unfold pooledSampler
    infer_instance
  · rw [stableFirstProb_real α hr, splitProbability, one_div]

/-- The same witness hidden only when the non-strict roster needs
existence rather than the identity of the uncolored data. -/
theorem anchorCloudWitness [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    Nonempty (AnchorCloudWitness (Ξ := BandPool A) (ι := ℤ × ℕ)
      α firstMatrix secondMatrix (canonicalPairLaw ν α dir) r) :=
  ⟨anchorCloudData ν hα hα₁ hr dir dc bounded span⟩

end
end KiwiLean.R192.StableAnchorWitness
