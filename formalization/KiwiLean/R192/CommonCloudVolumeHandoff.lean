import KiwiLean.R192.CommonCloudPushforward
import KiwiLean.R192.CommonCloudFatou

/-!
# R192 §5: exact determinant ratio under the common-cloud quantization

The matrix-law identity is applied to the same nonnegative half
determinant ratio appearing in the finite volume formula. This turns
the common-cloud Fatou step into a statement about the actual
canonical stable law of each pushed-forward direction measure.
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix
open scoped ENNReal Topology

namespace KiwiLean.R192.CommonCloudVolumeHandoff

open StableMatrixPositive StableAnchorWitness CommonCloudFatou CommonCloudPushforward

variable {n : ℕ} [Nonempty (Fin n)]

/-- The actual sphere in the common-cloud limit is the one used by
the original marked stable law. -/
theorem movedSphere_pairLaw (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {move : DirectionSphere n → DirectionSphere n} (mm : Measurable move) :
    (twoCloudLaw ν α).map (fun z => (movedMatrix move z.1, movedMatrix move z.2)) =
      (canonicalPairLaw (ν.map move) α Subtype.val).map
        (fun z => (firstMatrix z, secondMatrix z)) :=
  commonCloud_movedMatrix_pairLaw ν hα hα₁ mm Subtype.val
    (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) unitDirection_bounded

/-- No ratio of expectations or moment interchange is used: the
matrix-law comparison is applied to the actual half determinant
ratio, before taking any limit. -/
theorem movedSphere_halfDetRatio_lintegral (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {move : DirectionSphere n → DirectionSphere n} (mm : Measurable move) :
    (∫⁻ z, halfDetRatio (movedMatrix move z.1) (movedMatrix move z.2) ∂twoCloudLaw ν α) =
      ∫⁻ z, halfDetRatio (firstMatrix z) (secondMatrix z)
        ∂canonicalPairLaw (ν.map move) α Subtype.val := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let ratio (x : M × M) := halfDetRatio x.1 x.2
  have ratioM : Measurable ratio := by
    have hd : Measurable (fun x : M => x.det) := continuous_id.matrix_det.measurable
    have a : Measurable (fun x : M × M => x.1.det) := hd.comp measurable_fst
    have b : Measurable (fun x : M × M => x.2.det) := hd.comp measurable_snd
    exact (Real.continuous_sqrt.measurable.comp (a.div b)).ennreal_ofReal
  have movedM : Measurable (fun z : SphereCloud n × SphereCloud n =>
      (movedMatrix move z.1, movedMatrix move z.2)) :=
    ((measurable_movedMatrix move mm).comp measurable_fst).prodMk
      ((measurable_movedMatrix move mm).comp measurable_snd)
  have pairM : Measurable (fun z : Entries n × Entries n => (firstMatrix z, secondMatrix z)) :=
    measurable_firstMatrix.prodMk measurable_secondMatrix
  calc
    _ = ∫⁻ v, ratio v ∂(twoCloudLaw ν α).map
        (fun z => (movedMatrix move z.1, movedMatrix move z.2)) :=
      (lintegral_map ratioM movedM).symm
    _ = ∫⁻ v, ratio v ∂(canonicalPairLaw (ν.map move) α Subtype.val).map
        (fun z => (firstMatrix z, secondMatrix z)) := by
      rw [movedSphere_pairLaw ν hα hα₁ mm]
    _ = _ := lintegral_map ratioM pairM

omit [Nonempty (Fin n)] in
/-- A convenient name for the literal determinant half ratio under the
canonical matrix-pair law for a directional measure. -/
noncomputable def canonicalHalfRatio (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν]
    (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, halfDetRatio (firstMatrix z) (secondMatrix z) ∂canonicalPairLaw ν α Subtype.val

/-- The finite Eq. (10) inputs may now use their own canonical
directional measures. The proof transports them to the one original
cloud, applies genuine a.s. convergence and Fatou, then transports
the limiting half ratio back to the canonical law for the original
measure. -/
theorem canonical_eq10_limit (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (measurableMove : ∀ k, Measurable (move k))
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u))
    (V : ℕ → ℝ≥0∞) (Vlim : ℝ≥0∞)
    (volumeLimit : Tendsto V atTop (𝓝 Vlim))
    (finiteEq10 : ∀ᶠ k in atTop,
      V k = ENNReal.ofReal (eq10VolumeFactor n p) * canonicalHalfRatio (ν.map (move k)) (p / 2)) :
    ENNReal.ofReal (eq10VolumeFactor n p) * canonicalHalfRatio ν (p / 2) ≤ Vlim := by
  have hα : 0 < p / 2 := half_pos (zero_lt_one.trans hp)
  have hα₁ : p / 2 < 1 := by linarith
  have eventual : ∀ᶠ k in atTop,
      V k = ENNReal.ofReal (eq10VolumeFactor n p) *
        (∫⁻ z, halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2)
          ∂twoCloudLaw ν (p / 2)) := by
    filter_upwards [finiteEq10] with k eq
    rw [movedSphere_halfDetRatio_lintegral ν hα hα₁ (measurableMove k)]
    exact eq
  have limit := commonCloud_eq10_limit ν hp hp₂ span move measurableMove tend V Vlim
    volumeLimit eventual
  rw [movedSphere_halfDetRatio_lintegral ν hα hα₁ measurable_id] at limit
  simpa only [canonicalHalfRatio, Measure.map_id] using limit

end KiwiLean.R192.CommonCloudVolumeHandoff
