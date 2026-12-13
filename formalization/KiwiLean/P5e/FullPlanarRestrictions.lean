import KiwiLean.P5e.PlanarBounds
import KiwiLean.P5e.PlanarWalkExponent
import KiwiLean.P5e.PlanarDimensionMaxima
import KiwiLean.P5e.ConeRanked

/-! Strict dimension bounds in the plane, their isotropic walk
interpretation, and the general cone inequality. In the last clause
the exponent is identified by the limit of expected dyadic Brownian
chain counts, not by an additional universality assumption. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory Filter KiwiLean.P5d
open KiwiLean.P5e.Cone.Mesh
open scoped ENNReal Topology
noncomputable section

/-- Both gaps are absolute. The upper estimate is simultaneous over
all monotone subsets, with no measurability requirement on the subsets. -/
theorem standard_planar_gaps :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      (1+ε)/3 ≤ gamma (wiener Pieces.unitCov) ∧ gamma (wiener Pieces.unitCov) ≤ 1/2-η ∧
      ∀ᵐ f : WalkPath 2 ∂(wiener Pieces.unitCov : Measure (WalkPath 2)),
        ∀ E : Set (↥unitInterval), MonotoneOn f E →
          upperMinkowski E ≤ ENNReal.ofReal (1/2-η) := by
  obtain ⟨hl,hu⟩ := standard_planar_gamma_bounds
  refine ⟨3*gamma (wiener Pieces.unitCov)-1,1/2-gamma (wiener Pieces.unitCov),
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  filter_upwards [standard_planar_dimension_maxima] with f hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hm⟩ := hf
  intro E hE
  rw [sub_sub_cancel]
  exact hm.2 ⟨E,hE,rfl⟩

theorem full_planar_restrictions :
    (1:ℝ)/3 < gamma (wiener Pieces.unitCov) ∧ gamma (wiener Pieces.unitCov) < 1/2 ∧
    Tendsto (fun m : ℕ ↦ Real.logb 2 (a (wiener Pieces.unitCov) m) / m) atTop
      (𝓝 (gamma (wiener Pieces.unitCov))) ∧
    (∀ᵐ f : WalkPath 2 ∂(wiener Pieces.unitCov : Measure (WalkPath 2)),
      ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
      (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) T) ∧ MonotoneOn f T ∧
      dimH T = ENNReal.ofReal (gamma (wiener Pieces.unitCov)) ∧
      upperMinkowski T = ENNReal.ofReal (gamma (wiener Pieces.unitCov)) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) E) ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval),
        (∀ r : Fin 2, StrictMonoOn (fun t ↦ f t r) E) ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov))) ∧
      IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ upperMinkowski E = v}
        (ENNReal.ofReal (gamma (wiener Pieces.unitCov)))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {X : Ω → ℕ → VectorD 2} {c : ℝ}, WalkIID X (P : Measure Ω) → 0 < c →
      stepCovariance X (P : Measure Ω) = c • Pieces.unitCov → PlanarLimits P X) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {Y : Ω → ℕ → Simple.Direction 2}, Measurable Y →
      iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω) →
      (∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions 2) (P : Measure Ω)) →
      PlanarLimits P (Simple.steps Y)) ∧
    ∀ {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {K : Set (KOrder.Euclid d)},
      2 ≤ d → S.PosDef → Squash.Pointed K → (interior K).Nonempty →
      IsLeast (dirichletSpectrum (KOrder.whiten S '' K))
        (firstDirichlet (KOrder.whiten S '' K)) ∧
      Tendsto (fun m : ℕ ↦ Real.logb 2
        (KOrder.avg ((RestartD.toEuclidean d) ⁻¹' K) (wiener S) m) / m)
        atTop (𝓝 (KOrder.exponent ((RestartD.toEuclidean d) ⁻¹' K) (wiener S))) ∧
      Cone.spectralDegree d (firstDirichlet (KOrder.whiten S '' K))/2 <
        KOrder.exponent ((RestartD.toEuclidean d) ⁻¹' K) (wiener S) ∧
      KOrder.exponent ((RestartD.toEuclidean d) ⁻¹' K) (wiener S) < 1/2 := by
  obtain ⟨hl,hu⟩ := standard_planar_gamma_bounds
  refine ⟨hl,hu,(wiener_spec Pieces.unitCov).exponent,standard_planar_dimension_maxima,?_,?_,?_⟩
  · intro Ω _ P X c h hc he
    exact isotropic_limits h hc he
  · intro Ω _ P Y hm hi hY
    exact simple_limits hm hi hY
  · intro d S K hd hs hk hi
    exact KOrder.ranked_interval hd hs hk hi

#print axioms standard_planar_gaps
#print axioms full_planar_restrictions
end
end KiwiLean.P5e
