import KiwiLean.R404.Dec23FiniteRadiusPowerCore
import KiwiLean.R404.TriangularFullVagueLimit
import KiwiLean.R404.TriangularSubcriticalLargeTail
import KiwiLean.R404.TriangularSupercriticalLargeTail

/-! R404 §4: specialize the geometric subcritical/supercritical
finite-shell estimates to the ordinary power tail used in the vague
limit, with the actual Euclidean cutoff. The literature inputs are
only ordinary one-arm/rectangle estimates, not the tail conclusion. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BigOperators Topology CompactlySupported

namespace KiwiLean.R404.Triangular

theorem euclideanRadius_le_twice_lattice (x : Site) :
    euclideanRadius x ≤ 2*(siteRadius x:ℝ) := by
  simpa only [equilateralCoordinates_lattice,norm_latticeCoordinates,euclideanRadius] using
    norm_equilateralCoordinates_le (latticeCoordinates x)

theorem finiteEuclideanOuterArm_subset_terminalShell (R K : ℝ) :
    finiteEuclideanOuterArm R K ⊆ terminalShell clusterRadius (K*R/2) := by
  intro ω hω
  rw [finiteEuclideanOuterArm_eq] at hω
  obtain ⟨⟨x,hx,hR⟩,hfinite⟩ := hω
  have H := hR.trans (euclideanRadius_le_twice_lattice x)
  have H' : K*R/2 ≤ (siteRadius x:ℝ) := by linarith only [H]
  have hue : ENNReal.ofReal (K*R/2) ≤ clusterRadius ω := by
    refine (ENNReal.ofReal_le_ofReal H').trans ?_
    rw [ENNReal.ofReal_natCast]
    exact siteRadius_le_clusterRadius hx
  exact ⟨hue,(finite_radius_iff_finite_volume ω).mpr hfinite⟩

theorem spatialFiniteTailBound_of_published_inputs {σ : Type*} {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hInputs : ∀ j, ∀ᶠ R : ℝ in atTop, FiniteRadiusPowerInputs ((P j).p R) A B c) :
    SpatialFiniteTailBound P (finiteRadiusPowerConstant A B c * 2^armExponent) := by
  intro j K hK
  filter_upwards [eventually_ge_atTop (2:ℝ),hInputs j] with R hR h
  have hKR : 2 ≤ K*R := calc
    _ ≤ R := hR
    _ = 1*R := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith only [hR])
  refine (measureReal_mono (finiteEuclideanOuterArm_subset_terminalShell R K)).trans
    ((finiteRadius_le_power_of_ordinary_inputs ((P j).p R) (by linarith only [hKR]) hA hB hc h).trans_eq ?_)
  rw [half_neg_power (by linarith only [hKR]),mul_assoc]

theorem nearCritical_finiteVolume_vague_of_published_tail {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hInputs : ∀ j, ∀ᶠ R : ℝ in atTop, FiniteRadiusPowerInputs ((P j).p R) A B c)
    (hGood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K) :
    ∃ ν : Measure PositiveScaledVolume, ν.Regular ∧ ∀ j (f : C_c(PositiveScaledVolume,ℝ)),
      Tendsto (fun R : ℝ => ∫ v, f v ∂finiteClusterPositiveVolumeMeasure ((P j).p R) R)
        atTop (𝓝 (∫ v, f v ∂ν)) :=
  nearCritical_finiteVolume_vague P (spatialFiniteTailBound_of_published_inputs P hA hB hc hInputs) hGood

#print axioms spatialFiniteTailBound_of_published_inputs
#print axioms nearCritical_finiteVolume_vague_of_published_tail

end KiwiLean.R404.Triangular

