import KiwiLean.R192.StableCloudCharacteristic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# R192: the matrix law does not change with the anchor partition

Use every real continuous linear functional on the finite matrix
entry space, not only rank-one quadratic tests. The two actual
characteristic transforms both reduce to the same Gamma-intensity
integral. Mathlib's dual characteristic uniqueness identifies the
matrix law across the canonical and all common-band partitions.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R192.StableMatrixPartitionLaw

open PositiveStableLaw MarkedStableLaplace SigmaFinitePoissonLaplace StableMatrixLaplace
  StableBandCoupling StableBandSummability StableBandMatrixReadout PooledBandMatrixLaw
  FiniteMarkedPoisson FiniteMarkedThinning PaddedMarkedThinning FiniteMarkedCharacteristic
  StableCloudCharacteristic

variable {A ι : Type*} [MeasurableSpace A]

/-- Read the canonical stable matrix by its genuine real entries. -/
noncomputable def canonicalEntries (dir : A → ι → ℝ) (z : Cloud (ℝ × A)) (i j : ι) : ℝ :=
  matrixSum dir z i j

theorem measurable_canonicalEntries (dir : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) : Measurable (canonicalEntries dir) := by
  let pack (x : ℕ × (ℕ → ℝ × A)) : Sample (ℝ × A) := ⟨x.1, prefixMarks x.1 x.2⟩
  have mp : Measurable pack := by
    apply measurable_from_prod_countable_right
    intro n
    have meas : Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → ℝ × A) n) :=
      measurable_iff_le_map.mpr (iInf_le _ n)
    exact meas.comp (measurable_prefixMarks n)
  let e := Equiv.intEquivNat
  let transfer (η : Cloud (ℝ × A)) (k : ℤ) := pack (η (e k))
  have mt : Measurable transfer := Measurable.of_eval
    (fun k => mp.comp (measurable_pi_apply (e k)))
  have eq : canonicalEntries dir = (fun z i j => bandMatrix dir z i j) ∘ transfer := by
    funext η i j
    change (∑' n, matrixPiece dir n η i j) =
      ∑' k : ℤ, ∑ l : Fin (η (e k)).1, rankOne dir ((η (e k)).2 l) i j
    rw [← e.tsum_eq (fun n => matrixPiece dir n η i j)]
    apply tsum_congr
    intro k
    rw [matrixPiece, Matrix.sum_apply]
    exact (Fin.sum_univ_eq_sum_range (fun l => rankOne dir ((η (e k)).2 l) i j) _).symm
  rw [eq]
  exact (measurable_bandMatrix_entries dir dm).comp mt

variable [Fintype ι]

omit [Fintype ι] in
private theorem linear_series {J : Type*} (f : J → ι → ι → ℝ)
    (finite : ∀ i j : ι, Summable (fun n => f n i j))
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    Summable (fun n => L (f n)) ∧ L (fun i j => ∑' n, f n i j) = ∑' n, L (f n) := by
  have s : ∀ i, Summable (fun n => f n i) := fun i => Pi.summable.mpr (finite i)
  have all : Summable f := Pi.summable.mpr s
  refine ⟨L.summable all, ?_⟩
  have eq : (fun i j => ∑' n, f n i j) = ∑' n, f n := by
    funext i j
    rw [Pi.tsum_apply all, Pi.tsum_apply (s i)]
  rw [eq, L.map_tsum all]

private def rankEntries (dir : A → ι → ℝ) (z : ℝ × A) : ι → ι → ℝ :=
  fun i j => rankOne dir z i j

omit [Fintype ι] in
private theorem rankEntries_measurable (dir : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) : Measurable (rankEntries dir) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  exact ((dm i).comp measurable_snd).mul ((dm j).comp measurable_snd) |>.mul
    (measurable_mark.comp measurable_fst)

omit [MeasurableSpace A] in
private theorem rankEntries_norm (dir : A → ι → ℝ) (bounded : ∀ u i, |dir u i| ≤ 1)
    (z : ℝ × A) : ‖rankEntries dir z‖ ≤ mark z.1 := by
  apply (pi_norm_le_iff_of_nonneg (mark_nonneg z.1)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mark_nonneg z.1)).mpr
  intro j
  change ‖(dir z.2 i * dir z.2 j) * mark z.1‖ ≤ mark z.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mark_nonneg _)]
  apply mul_le_of_le_one_left (mark_nonneg _)
  exact (mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)).trans (bounded _ _)

omit [MeasurableSpace A] [Fintype ι] in
private theorem canonicalTest (dir : A → ι → ℝ)
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) (η : Cloud (ℝ × A))
    (finite : ∀ i j : ι, Summable (fun n => matrixPiece dir n η i j)) :
    let g (z : ℝ × A) := L (rankEntries dir z)
    Summable (fun n => stratumSum g n η) ∧
      L (canonicalEntries dir η) = ∑' n, stratumSum g n η := by
  let M (n : ℕ) (i j : ι) := matrixPiece dir n η i j
  have series := linear_series M finite L
  have piece (n : ℕ) : L (M n) = stratumSum (fun z => L (rankEntries dir z)) n η := by
    have eq : M n = ∑ k ∈ Finset.range (η n).1, rankEntries dir ((η n).2 k) := by
      funext i j
      simp only [M, rankEntries, matrixPiece, Matrix.sum_apply, Finset.sum_apply]
    rw [eq, map_sum]
    rfl
  change Summable _ ∧ L (fun i j => ∑' n, M n i j) = _
  rw [← funext piece]
  exact series

omit [MeasurableSpace A] [Fintype ι] in
private theorem bandTest (dir : A → ι → ℝ)
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) (η : ℤ → Sample (ℝ × A))
    (finite : ∀ i j : ι, Summable (fun k : ℤ => ∑ l : Fin (η k).1, rankOne dir ((η k).2 l) i j)) :
    let g (z : ℝ × A) := L (rankEntries dir z)
    Summable (fun k => observedSum g (η k)) ∧
      L (fun i j => bandMatrix dir η i j) = ∑' k, observedSum g (η k) := by
  let M (k : ℤ) (i j : ι) := ∑ l : Fin (η k).1, rankOne dir ((η k).2 l) i j
  have series := linear_series M finite L
  have piece (k : ℤ) : L (M k) = observedSum (fun z => L (rankEntries dir z)) (η k) := by
    have eq : M k = ∑ l : Fin (η k).1, rankEntries dir ((η k).2 l) := by
      funext i j
      simp only [M, rankEntries, Finset.sum_apply]
    rw [eq, map_sum]
    rfl
  change Summable _ ∧ L (fun i j => ∑' k, M k i j) = _
  rw [← funext piece]
  exact series

private theorem charFunDual_readout {X : Type*} [MeasurableSpace X] (P : Measure X)
    {f : X → ι → ι → ℝ} (fm : Measurable f) (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    charFunDual (P.map f) L = ∫ z, phase (L (f z)) ∂P := by
  rw [charFunDual_apply]
  have ml : Measurable (fun v : ι → ι → ℝ => phase (L v)) :=
    measurable_phase.comp L.continuous.measurable
  have rewrite : (fun v : ι → ι → ℝ => Complex.exp ((L v : ℂ) * Complex.I)) =
      (fun v => phase (L v)) := by funext v; simp [phase, mul_comm]
  rw [rewrite, integral_map fm.aemeasurable ml.aestronglyMeasurable]

variable [Nonempty A]

/-- Full characteristic transform of the canonical matrix, tested by an
arbitrary continuous real linear functional of all its entries. -/
theorem canonical_matrix_charFunDual (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (dir : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    charFunDual ((markedCloud ν α).map (canonicalEntries dir)) L =
      Complex.exp (∫ z, phase (L (fun i j => rankOne dir z i j)) - 1
        ∂(jumpMeasure α).prod ν) := by
  let g (z : ℝ × A) := L (rankEntries dir z)
  have gm : Measurable g := L.continuous.measurable.comp (rankEntries_measurable dir dm)
  have gb (z : ℝ × A) : ‖g z‖ ≤ ‖L‖ * mark z.1 :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rankEntries_norm dir bounded z) (norm_nonneg _))
  have integ := phase_decrement_integrable ν hα hα₁ (norm_nonneg L) gm gb
  have summation : ∀ᵐ η ∂markedCloud ν α,
      Summable (fun n => stratumSum g n η) ∧
        L (canonicalEntries dir η) = ∑' n, stratumSum g n η :=
    (summable_size_ae ν hα hα₁).mono
      (fun η h => canonicalTest dir L η (summable_entry dir bounded h))
  rw [charFunDual_readout _ (measurable_canonicalEntries dir dm)]
  calc
    _ = ∫ η, phase (∑' n, stratumSum g n η) ∂markedCloud ν α :=
      integral_congr_ae (summation.mono (fun _ h => congrArg phase h.2))
    _ = _ := canonical_cloud_characteristic _ gm integ (summation.mono (fun _ h => h.1))

/-- Equality of the exact matrix entry laws for the anchor-compatible
band sampler and the original sigma-finite sampler. This removes
the anchor dependence of the base matrix law. -/
theorem band_matrixLaw_eq_canonical (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1) :
    (bandArrayLaw ν α hr).map (fun η i j => bandMatrix dir η i j) =
      (markedCloud ν α).map (canonicalEntries dir) := by
  let f (η : ℤ → Sample (ℝ × A)) (i j : ι) := bandMatrix dir η i j
  let P := bandArrayLaw ν α hr
  let Q := markedCloud ν α
  have fm : Measurable f := measurable_bandMatrix_entries dir dm
  have qm : Measurable (canonicalEntries dir) := measurable_canonicalEntries dir dm
  have : IsFiniteMeasure (P.map f) := Measure.isFiniteMeasure_map P f
  have : IsFiniteMeasure (Q.map (canonicalEntries dir)) := Measure.isFiniteMeasure_map Q _
  change P.map f = Q.map (canonicalEntries dir)
  apply Measure.ext_of_charFunDual
  funext L
  let g (z : ℝ × A) := L (rankEntries dir z)
  have gm : Measurable g := L.continuous.measurable.comp (rankEntries_measurable dir dm)
  have gb (z : ℝ × A) : ‖g z‖ ≤ ‖L‖ * mark z.1 :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rankEntries_norm dir bounded z) (norm_nonneg _))
  have integ := phase_decrement_integrable ν hα hα₁ (norm_nonneg L) gm gb
  have pt : ∀ᵐ η ∂P, Summable (fun k : ℤ => observedSum g (η k)) ∧
      L (f η) = ∑' k, observedSum g (η k) :=
    (bandEntries_summable_ae ν hα hα₁ hr dir bounded).mono (fun η h => bandTest dir L η h)
  have qt : ∀ᵐ η ∂Q, Summable (fun n => stratumSum g n η) ∧
      L (canonicalEntries dir η) = ∑' n, stratumSum g n η :=
    (summable_size_ae ν hα hα₁).mono
      (fun η h => canonicalTest dir L η (summable_entry dir bounded h))
  rw [charFunDual_readout P fm, charFunDual_readout Q qm]
  calc
    _ = ∫ η, phase (∑' k, observedSum g (η k)) ∂P :=
      integral_congr_ae (pt.mono (fun _ h => congrArg phase h.2))
    _ = Complex.exp (∫ z, phase (g z) - 1 ∂(jumpMeasure α).prod ν) :=
      band_cloud_characteristic ν α hr gm integ (pt.mono (fun _ h => h.1))
    _ = ∫ η, phase (∑' n, stratumSum g n η) ∂Q :=
      (canonical_cloud_characteristic _ gm integ (qt.mono (fun _ h => h.1))).symm
    _ = _ := integral_congr_ae (qt.mono (fun _ h => congrArg phase h.2.symm))

/-- The two original-sized matrices from the same colored pool
have the same canonical matrix law for every positive anchor. -/
theorem pooledBand_canonical_matrix_iid (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1) :
    let f := fun z i j => bandMatrix dir z i j
    let law := (markedCloud ν α).map (canonicalEntries dir)
    (pooledWithLabels ν α hr).map (Prod.map f f ∘ splitAndUndo hr) = law.prod law := by
  let f (η : ℤ → Sample (ℝ × A)) (i j : ι) := bandMatrix dir η i j
  change (pooledWithLabels ν α hr).map (Prod.map f f ∘ splitAndUndo hr) =
    ((markedCloud ν α).map (canonicalEntries dir)).prod ((markedCloud ν α).map (canonicalEntries dir))
  calc
    _ = ((bandArrayLaw ν α hr).map f).prod ((bandArrayLaw ν α hr).map f) :=
      pooledBand_matrix_iid ν α hr dir dm
    _ = _ := congrArg (fun m : Measure (ι → ι → ℝ) => m.prod m)
      (band_matrixLaw_eq_canonical ν hα hα₁ hr dir dm bounded)

end KiwiLean.R192.StableMatrixPartitionLaw
