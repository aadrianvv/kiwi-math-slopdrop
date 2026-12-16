import KiwiLean.R192.StableGaussianMixture
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.ENNReal

/-!
# R192 §5: the same clouds after changing only the directions

The actual finite sum of jump sizes (summed over strata) dominates all
entries of the approximants. The matrix ratio is evaluated on the same
two clouds throughout, with continuity at the positive limiting
denominator. No assertion about the raw reindexed cloud law is needed.
-/

namespace KiwiLean.R192.CommonCloudFatou

open Filter Matrix MeasureTheory
open KiwiLean.R192.StableMatrixLaplace KiwiLean.R192.StableMatrixPositive
  KiwiLean.R192.StableGaussianMixture KiwiLean.R192.MarkedStableLaplace
  KiwiLean.R192.SigmaFinitePoissonLaplace KiwiLean.R192.PositiveStableLaw
open scoped BigOperators ENNReal Topology
noncomputable section

section Entries

variable {A ι J : Type*}

/-- The weight in each stratum is the existing majorant, not a tally of
new jumps after the direction map. -/
private theorem matrixPiece_entry_norm_le (D : A → ι → ℝ)
    (bounded : ∀ u i, |D u i| ≤ 1) (η : Cloud (ℝ × A)) (m : ℕ) (i j : ι) :
    ‖matrixPiece D m η i j‖ ≤ stratumSum (fun z : ℝ × A => mark z.1) m η := by
  rw [matrixPiece, Matrix.sum_apply, stratumSum, FiniteMarkedPoisson.markedSum]
  apply norm_sum_le_of_le
  intro k _
  let z := (η m).2 k
  change ‖(D z.2 i * D z.2 j) * mark z.1‖ ≤ mark z.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mark_nonneg _)]
  exact mul_le_of_le_one_left (mark_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)).trans (bounded _ _))

/-- Pointwise convergence of the moved coordinates is sufficient on a
fixed original cloud with summable sizes. No interchange of
expectations or re-sampling occurs here. -/
theorem matrixSum_tendsto_of_size_summable {l : Filter J}
    (D : A → ι → ℝ) (Dmove : J → A → ι → ℝ) (η : Cloud (ℝ × A))
    (size : Summable (fun m => stratumSum (fun z : ℝ × A => mark z.1) m η))
    (bounded : ∀ k u i, |Dmove k u i| ≤ 1)
    (each : ∀ u i, Tendsto (fun k => Dmove k u i) l (𝓝 (D u i))) :
    Tendsto (fun k => matrixSum (Dmove k) η) l (𝓝 (matrixSum D η)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun k => ∑' m, matrixPiece (Dmove k) m η i j) l
    (𝓝 (∑' m, matrixPiece D m η i j))
  apply tendsto_tsum_of_dominated_convergence size
  · intro m
    simp only [matrixPiece, Matrix.sum_apply, rankOne, Matrix.of_apply]
    refine tendsto_finsetSum _ (fun k _ => ?_)
    exact ((each ((η m).2 k).2 i).mul (each ((η m).2 k).2 j)).mul_const _
  · exact Eventually.of_forall (fun k m => matrixPiece_entry_norm_le (Dmove k) (bounded k) η m i j)

end Entries

section Sphere

variable {n : ℕ}

abbrev DirectionSphere (n : ℕ) := UnitDirections (Fin n)
abbrev SphereCloud (n : ℕ) := Cloud (ℝ × DirectionSphere n)

/-- Only the direction value in each original recorded term changes. -/
def movedMatrix (move : DirectionSphere n → DirectionSphere n) (η : SphereCloud n) :
    Matrix (Fin n) (Fin n) ℝ :=
  matrixSum (fun u => (move u).val) η

/-- The two original independent clouds remain fixed for every j. -/
def twoCloudLaw [Nonempty (Fin n)] (ν : Measure (DirectionSphere n))
    [IsFiniteMeasure ν] (α : ℝ) : Measure (SphereCloud n × SphereCloud n) :=
  (markedCloud ν α).prod (markedCloud ν α)

theorem measurable_movedMatrix [Nonempty (Fin n)] (move : DirectionSphere n → DirectionSphere n)
    (hm : Measurable move) : Measurable (movedMatrix move) :=
  measurable_matrixSum (fun u => (move u).val)
    (fun i => (measurable_pi_apply i).comp (measurable_subtype_coe.comp hm))

/-- The actual constructed marked cloud has the size gate almost surely,
so the deterministic matrix limit applies to it. -/
theorem movedMatrix_tendsto_ae [Nonempty (Fin n)] (ν : Measure (DirectionSphere n))
    [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u)) :
    ∀ᵐ η ∂markedCloud ν α,
      Tendsto (fun k => movedMatrix (move k) η) atTop (𝓝 (movedMatrix id η)) := by
  filter_upwards [summable_size_ae ν hα hα₁] with η size
  exact matrixSum_tendsto_of_size_summable Subtype.val (fun k u => (move k u).val) η size
    (fun k u i => unitDirection_bounded (move k u) i)
    (fun u i => ((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (tend u))

/-- Pairwise version on the actual product of original cloud laws. -/
theorem commonCloud_matrices_tendsto_ae [Nonempty (Fin n)] (ν : Measure (DirectionSphere n))
    [IsFiniteMeasure ν] {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u)) :
    ∀ᵐ z ∂twoCloudLaw ν α,
      Tendsto (fun k => movedMatrix (move k) z.1) atTop (𝓝 (movedMatrix id z.1)) ∧
      Tendsto (fun k => movedMatrix (move k) z.2) atTop (𝓝 (movedMatrix id z.2)) := by
  have single := movedMatrix_tendsto_ae ν hα hα₁ move tend
  exact (Measure.quasiMeasurePreserving_fst.ae single).and
    (Measure.quasiMeasurePreserving_snd.ae single)

/-- Eq. (10) uses the nonnegative half power of the actual determinant
ratio, not a ratio of expectations nor a product of two liminfs. -/
def halfDetRatio (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (S.det / T.det))

theorem halfDetRatio_eq_opposite_powers {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) :
    halfDetRatio S T = ENNReal.ofReal (S.det ^ (1 / 2 : ℝ) * T.det ^ (-(1 / 2 : ℝ))) := by
  rw [halfDetRatio, Real.sqrt_div hS.det_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_neg hT.det_pos.le, div_eq_mul_inv]

/-- Convergence only needs nonzero determinant at the limit in the
denominator. There is no integrability assumption on the ratios. -/
theorem tendsto_halfDetRatio {J : Type*} {l : Filter J}
    {S T : Matrix (Fin n) (Fin n) ℝ} {S' T' : J → Matrix (Fin n) (Fin n) ℝ}
    (hS : Tendsto S' l (𝓝 S)) (hT : Tendsto T' l (𝓝 T)) (nonzero : T.det ≠ 0) :
    Tendsto (fun k => halfDetRatio (S' k) (T' k)) l (𝓝 (halfDetRatio S T)) := by
  have detContinuous : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det
  have ratio := ((detContinuous.continuousAt.tendsto).comp hS).div
    ((detContinuous.continuousAt.tendsto).comp hT) nonzero
  exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto).comp ratio

/-- The actual almost-sure determinant-ratio limit on the original two
independent cloud samples. -/
theorem commonCloud_halfDetRatio_tendsto_ae [Nonempty (Fin n)]
    (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u)) :
    ∀ᵐ z ∂twoCloudLaw ν α,
      Tendsto (fun k => halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2))
        atTop (𝓝 (halfDetRatio (movedMatrix id z.1) (movedMatrix id z.2))) := by
  have pd := (unit_sphere_stable_matrix ν hα hα₁ span).1
  have pdRight : ∀ᵐ z ∂twoCloudLaw ν α, (movedMatrix id z.2).PosDef :=
    Measure.quasiMeasurePreserving_snd.ae pd
  filter_upwards [commonCloud_matrices_tendsto_ae ν hα hα₁ move tend, pdRight] with z h hz
  exact tendsto_halfDetRatio h.1 h.2 hz.det_pos.ne'

private theorem measurable_cloudHalfRatio [Nonempty (Fin n)] (move : DirectionSphere n → DirectionSphere n)
    (hm : Measurable move) :
    Measurable (fun z : SphereCloud n × SphereCloud n =>
      halfDetRatio (movedMatrix move z.1) (movedMatrix move z.2)) := by
  have detMeas : Measurable (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det.measurable
  have m := detMeas.comp (measurable_movedMatrix move hm)
  exact ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    ((m.comp measurable_fst).div (m.comp measurable_snd)))

/-- The Fatou direction in §5, evaluated on actual common clouds;
the limit gives a lower bound for the liminf of approximant moments. -/
theorem commonCloud_halfDetRatio_fatou [Nonempty (Fin n)]
    (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (measurableMove : ∀ k, Measurable (move k))
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u)) :
    (∫⁻ z, halfDetRatio (movedMatrix id z.1) (movedMatrix id z.2) ∂twoCloudLaw ν α) ≤
      liminf (fun k => ∫⁻ z, halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2)
        ∂twoCloudLaw ν α) atTop := by
  have ha := commonCloud_halfDetRatio_tendsto_ae ν hα hα₁ span move tend
  calc
    _ = ∫⁻ z, liminf (fun k => halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2))
          atTop ∂twoCloudLaw ν α :=
      lintegral_congr_ae (ha.mono (fun _ h => h.liminf_eq.symm))
    _ ≤ _ := lintegral_liminf_le (fun k => measurable_cloudHalfRatio (move k) (measurableMove k))

/-- If the approximating products dominate the fixed nonnegative
multiple of the actual common-cloud moments, then their volume
limit dominates the same multiple of the limiting moment. -/
theorem commonCloud_limit_volume_lower [Nonempty (Fin n)]
    (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (measurableMove : ∀ k, Measurable (move k))
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u))
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤) (V : ℕ → ℝ≥0∞) (Vlim : ℝ≥0∞)
    (volumeLimit : Tendsto V atTop (𝓝 Vlim))
    (finiteComparison : ∀ᶠ k in atTop,
      C * (∫⁻ z, halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2)
        ∂twoCloudLaw ν α) ≤ V k) :
    C * (∫⁻ z, halfDetRatio (movedMatrix id z.1) (movedMatrix id z.2)
      ∂twoCloudLaw ν α) ≤ Vlim := by
  let moment (k : ℕ) :=
    ∫⁻ z, halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2) ∂twoCloudLaw ν α
  have fatou := commonCloud_halfDetRatio_fatou ν hα hα₁ span move measurableMove tend
  calc
    _ ≤ C * liminf moment atTop := mul_le_mul' le_rfl fatou
    _ = liminf (fun k => C * moment k) atTop :=
      (ENNReal.liminf_const_mul_of_ne_top finiteC).symm
    _ ≤ liminf V atTop := liminf_le_liminf finiteComparison
    _ = _ := volumeLimit.liminf_eq

/-- The fixed real factor printed in Eq. (10), not the benchmark after
applying the opposite-moment bound. -/
def eq10VolumeFactor (n : ℕ) (p : ℝ) : ℝ :=
  let q := p / (p - 1)
  (2 * Real.pi * (p - 1) / p) ^ n /
    (Real.Gamma (1 + (n : ℝ) / p) * Real.Gamma (1 + (n : ℝ) / q))

/-- The exact deterministic-to-probabilistic limit step in §5. The
finite Eq. (10) identities are explicit inputs; this theorem does not
identify the approximating matrix laws or prove volume convergence. -/
theorem commonCloud_eq10_limit [Nonempty (Fin n)]
    (ν : Measure (DirectionSphere n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (move : ℕ → DirectionSphere n → DirectionSphere n)
    (measurableMove : ∀ k, Measurable (move k))
    (tend : ∀ u, Tendsto (fun k => move k u) atTop (𝓝 u))
    (V : ℕ → ℝ≥0∞) (Vlim : ℝ≥0∞)
    (volumeLimit : Tendsto V atTop (𝓝 Vlim))
    (finiteEq10 : ∀ᶠ k in atTop,
      V k = ENNReal.ofReal (eq10VolumeFactor n p) *
        (∫⁻ z, halfDetRatio (movedMatrix (move k) z.1) (movedMatrix (move k) z.2)
          ∂twoCloudLaw ν (p / 2))) :
    ENNReal.ofReal (eq10VolumeFactor n p) *
      (∫⁻ z, halfDetRatio (movedMatrix id z.1) (movedMatrix id z.2)
        ∂twoCloudLaw ν (p / 2)) ≤ Vlim := by
  have αpos : 0 < p / 2 := half_pos (zero_lt_one.trans hp)
  have αsmall : p / 2 < 1 := by linarith
  exact commonCloud_limit_volume_lower ν αpos αsmall span move measurableMove tend
    _ ENNReal.ofReal_ne_top V Vlim volumeLimit (finiteEq10.mono (fun _ h => h.ge))

end Sphere
end
end KiwiLean.R192.CommonCloudFatou
