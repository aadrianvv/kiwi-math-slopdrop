import KiwiLean.R192.StableAnchorWitness
import KiwiLean.R192.StableMatrixPartitionLaw

/-!
# R192 §5: changing directions on the original common cloud

Keep every original Poisson jump and replace only its direction by
a measurable map. The matrix then has the canonical stable law for
the pushforward direction measure. We compare the finite-dimensional
matrix laws, not the arrays within two separately chosen partitions.
-/

set_option autoImplicit false

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace KiwiLean.R192.CommonCloudPushforward

open SigmaFinitePoissonLaplace MarkedStableLaplace PositiveStableLaw
open FiniteMarkedCharacteristic StableMatrixLaplace StableMatrixPartitionLaw
open StableAnchorWitness

variable {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem intensity_map_directions (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {move : A → B} (mm : Measurable move) :
    ((jumpMeasure α).prod ν).map (Prod.map id move) =
      (jumpMeasure α).prod (ν.map move) := by
  rw [← Measure.map_prod_map _ _ measurable_id mm, Measure.map_id]

private theorem measurable_phase_contribution [Fintype ι]
    (dir : B → ι → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (L : (ι → ι → ℝ) →L[ℝ] ℝ) :
    Measurable (fun z : ℝ × B => phase (L (fun i j => rankOne dir z i j)) - 1) := by
  have m : Measurable (fun z : ℝ × B => fun i j : ι => rankOne dir z i j) := by
    refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
    exact (((dm i).comp measurable_snd).mul ((dm j).comp measurable_snd)).mul
      (measurable_mark.comp measurable_fst)
  exact (measurable_phase.comp (L.continuous.measurable.comp m)).sub_const 1

/-- Test the two actual matrix laws by every continuous real linear
functional. Pushing forward the direction measure transports the
phase integral with no change to the original jump coordinate. -/
theorem canonicalEntries_map_directions [Nonempty A] [Nonempty B] [Fintype ι]
    (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {move : A → B} (mm : Measurable move)
    (dir : B → ι → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (bounded : ∀ u i, |dir u i| ≤ 1) :
    (markedCloud ν α).map (canonicalEntries (dir ∘ move)) =
      (markedCloud (ν.map move) α).map (canonicalEntries dir) := by
  have _ : IsFiniteMeasure ((markedCloud ν α).map (canonicalEntries (dir ∘ move))) :=
    Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure ((markedCloud (ν.map move) α).map (canonicalEntries dir)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFunDual
  funext L
  rw [canonical_matrix_charFunDual ν hα hα₁ (dir ∘ move)
    (fun i => (dm i).comp mm) (fun u => bounded (move u)) L,
    canonical_matrix_charFunDual (ν.map move) hα hα₁ dir dm bounded L]
  congr 1
  rw [← intensity_map_directions ν α mm,
    integral_map (measurable_id.prodMap mm).aemeasurable
      (measurable_phase_contribution dir dm L).aestronglyMeasurable]
  rfl

/-- The matrix-valued version of the same law, with each entry
summed on the original marked cloud. -/
theorem matrixSum_map_directions [Nonempty A] [Nonempty B] [Fintype ι]
    (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {move : A → B} (mm : Measurable move)
    (dir : B → ι → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (bounded : ∀ u i, |dir u i| ≤ 1) :
    (markedCloud ν α).map (matrixSum (dir ∘ move)) =
      (markedCloud (ν.map move) α).map (matrixSum dir) := by
  have mo : Measurable (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) := Matrix.measurable_of _ _ _
  change (markedCloud ν α).map (Matrix.of ∘ canonicalEntries (dir ∘ move)) =
    (markedCloud (ν.map move) α).map (Matrix.of ∘ canonicalEntries dir)
  have hm : Measurable (canonicalEntries (dir ∘ move)) :=
    measurable_canonicalEntries (dir ∘ move) (fun i => (dm i).comp mm)
  rw [← Measure.map_map mo hm,
    canonicalEntries_map_directions ν hα hα₁ mm dir dm bounded,
    Measure.map_map mo (measurable_canonicalEntries dir dm)]

/-- Read the two moved matrices from two independent copies of the
same original cloud. Their joint law is the canonical iid pair with
the pushed direction measure. No new jump sizes are sampled. -/
theorem commonCloud_movedMatrix_pairLaw [Nonempty A] [Nonempty B] {n : ℕ}
    (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {move : A → B} (mm : Measurable move)
    (dir : B → Fin n → ℝ) (dm : ∀ i, Measurable (fun u => dir u i))
    (bounded : ∀ u i, |dir u i| ≤ 1) :
    ((markedCloud ν α).prod (markedCloud ν α)).map
        (fun z => (matrixSum (dir ∘ move) z.1, matrixSum (dir ∘ move) z.2)) =
      (canonicalPairLaw (ν.map move) α dir).map (fun z => (firstMatrix z, secondMatrix z)) := by
  let C := markedCloud ν α
  let μ := canonicalLaw (ν.map move) α dir
  have _ : IsProbabilityMeasure μ :=
    canonicalLaw_probability (ν.map move) α dir dm
  let g := matrixSum (dir ∘ move)
  let P : Entries n → Matrix (Fin n) (Fin n) ℝ := Matrix.of
  have mp : Measurable P := Matrix.measurable_of _ _ _
  have mg : Measurable g :=
    mp.comp (measurable_canonicalEntries _ (fun i => (dm i).comp mm))
  have once : C.map g = μ.map P := by
    unfold C g μ canonicalLaw
    rw [Measure.map_map mp (measurable_canonicalEntries dir dm)]
    exact matrixSum_map_directions ν hα hα₁ mm dir dm bounded
  change (C.prod C).map (Prod.map g g) = (μ.prod μ).map (Prod.map P P)
  calc
    _ = (C.map g).prod (C.map g) := (Measure.map_prod_map C C mg mg).symm
    _ = (μ.map P).prod (μ.map P) := by rw [once]
    _ = _ := Measure.map_prod_map μ μ mp mp

end KiwiLean.R192.CommonCloudPushforward
