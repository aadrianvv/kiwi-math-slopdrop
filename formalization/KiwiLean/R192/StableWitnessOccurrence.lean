import KiwiLean.R192.PooledWitnessCylinder
import KiwiLean.R192.NormalizedPairGeometry
import KiwiLean.R192.StableAnchorWitness

/-!
# R192 §2: a strict pair occurs in the actual normalized pooled cloud

A finite positive-probability cylinder puts n+1 counted marks
of positive size on distinct lines. Intersect it with the
almost-sure positive-definiteness of the actual raw total.
The inverse square root is then invertible and symmetric,
and every selected atom has its exact transformed rank-one
factorization. The geometric lemma gives the witnessed pair.
-/

set_option autoImplicit false

namespace KiwiLean.R192.StableWitnessOccurrence

open MeasureTheory Matrix Set
open R192.ResolventMonotonicity R192.PositiveAnchorChange
open R192.PositiveStableLaw R192.StableMatrixLaplace R192.StableMatrixPositive
open R192.AnchoredPooledMatrices R192.PooledBandMatrixLaw R192.StableAnchorWitness
open R192.PooledWitnessCylinder R192.NormalizedPairGeometry
open R192.StrictGeometricPair R192.StrictCountableReplacement
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators

noncomputable section
variable {n : ℕ} {A : Type*}

private theorem counted_rankOne_eq (dir : A → Fin n → ℝ) (x : ℝ × A) :
    rankOne dir x = mark x.1 • vecMulVec (dir x.2) (dir x.2) := by
  ext i j
  simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- The actual counted direction, after the centered inverse
square root, with its genuine square-root jump-size scale. -/
theorem normalizedAtom_counted (dir : A → Fin n → ℝ) (pool : BandPool A) (j : ℤ × ℕ)
    (positive : (rawTotal dir pool).PosDef) (counted : j.2 < (pool j.1).1) :
    let P := (CFC.sqrt (rawTotal dir pool))⁻¹
    let x := (pool j.1).2 j.2
    let v := transformed P (Real.sqrt (mark x.1)) (dir x.2)
    normalizedAtom dir pool j = vecMulVec v v := by
  dsimp only
  let P := (CFC.sqrt (rawTotal dir pool))⁻¹
  let x := (pool j.1).2 j.2
  have symmetric : Pᵀ = P := (sqrt_posDef positive).inv.isHermitian.isSymm.eq
  have raw : rawAtom dir pool j = mark x.1 • vecMulVec (dir x.2) (dir x.2) := by
    simp only [rawAtom, ite_eq_left counted, x, counted_rankOne_eq]
  change P * rawAtom dir pool j * P = _
  rw [raw]
  exact congruence_rankOne P symmetric (mark_nonneg x.1) (dir x.2)

variable [MeasurableSpace A] [Nonempty A]

/-- Positive occurrence is proved under the literal uncolored
pooled law, on the same normalized atoms used by the anchor map. -/
theorem positive_normalized_witness_of_pd [TopologicalSpace A] [OpensMeasurableSpace A]
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ k, Continuous (fun u => dir u k)) (nonzero : ∀ u, dir u ≠ 0)
    (noCover : ¬ CoveredByLines (dir '' ν.support) n)
    (pd : ∀ᵐ pool ∂pooledSampler ν α hr, (rawTotal dir pool).PosDef) :
    0 < pooledSampler ν α hr {pool | HasWitness (normalizedAtom dir pool)} := by
  let good : Set (BandPool A) := {z |
    (∀ j : Fin (n+1), j.val < (z 0).1 ∧ 0 < ((z 0).2 j.val).1) ∧
        ¬ CoveredByLines (Set.range (fun j : Fin (n+1) => dir ((z 0).2 j.val).2)) n}
  have mass : 0 < pooledSampler ν α hr good :=
    positive_separated_band_marks ν hα hα₁ hr dir dc nonzero noCover
  refine mass.trans_le (measure_mono_ae (pd.mono fun pool positive sampled => ?_))
  have boxes : (∀ j : Fin (n+1), j.val < (pool 0).1 ∧ 0 < ((pool 0).2 j.val).1) ∧
      ¬ CoveredByLines (Set.range (fun j : Fin (n+1) => dir ((pool 0).2 j.val).2)) n := sampled
  let idx : Fin (n+1) ↪ (ℤ × ℕ) :=
    ⟨fun i => (0, i.val), fun _ _ eq => Fin.ext (congrArg Prod.snd eq)⟩
  let u (i : Fin (n+1)) := dir ((pool 0).2 i.val).2
  let scale (i : Fin (n+1)) := Real.sqrt (mark ((pool 0).2 i.val).1)
  let P := (CFC.sqrt (rawTotal dir pool))⁻¹
  have unitP : IsUnit P := (sqrt_posDef positive).inv.isUnit
  have nonzeroScale (i : Fin (n+1)) : scale i ≠ 0 :=
    (Real.sqrt_pos.2 ((boxes.1 i).2.trans_le (le_max_right _ _))).ne'
  exact witness_of_transformed_sample idx u (fun i => nonzero ((pool 0).2 i.val).2)
    boxes.2 P unitP scale nonzeroScale (normalizedAtom dir pool)
    (fun i => normalizedAtom_counted dir pool (idx i) positive (boxes.1 i).1)

/-- The positive-definite normalization supplied by the spanning
support theorem applies to the real sampler. Thus the only
additional hypothesis for strictness is lack of an n-line cover. -/
theorem positive_normalized_witness [TopologicalSpace A] [SecondCountableTopology A]
    [OpensMeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤)
    (nonzero : ∀ u, dir u ≠ 0) (noCover : ¬ CoveredByLines (dir '' ν.support) n) :
    0 < pooledSampler ν α hr {pool | HasWitness (normalizedAtom dir pool)} :=
  positive_normalized_witness_of_pd ν hα hα₁ hr dir dc nonzero noCover
    (rawTotal_posDef_ae ν hα hα₁ hr dir dc bounded span)

end
end KiwiLean.R192.StableWitnessOccurrence
