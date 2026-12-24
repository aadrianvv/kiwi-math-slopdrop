import KiwiLean.R404.Dec24ShapeCutoffDensity
import KiwiLean.R404.Dec24GoodSpatialCutoffCore
/-! K1613, §3: the same cutoff already supplied by the actual moving
percolation state works for all bounded continuous functions of the
marked locations. The finite left side is a weighted *literal* joint
cluster probability summed over all rounded lattice cells. -/
noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

theorem goodCutoff_all_spatial_tests {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (hm : 0 < m) :
    ∃ f : (Fin m → ℝ×ℝ) → ℝ, ∀ (φ : (Fin m → ℝ×ℝ) →ᵇ ℝ) (j : σ),
      Tendsto (fun R : ℝ => (R⁻¹)^(2*m) *
        ∑ x : Fin m → latticeBox (euclideanCutoffBoxScale K*R),
          φ (fun i => R⁻¹ • latticeCoordinates (x i).val) *
            scaledCutoffMass ((P j).p R) R K (Fin.cons 0 (fun i => (x i).val)))
          atTop (𝓝 (∫ y, φ y * f y)) := by
  obtain ⟨A,hA,hArm,hJoint⟩ := good
  let _ : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨f,hf⟩ := cutoffDensity_all_marked_tests (fun j => (P j).p) hA hm hArm (by
    intro y hy
    obtain ⟨b,c,C,q,A',hb,hc,hC,hSep,hFar,hq,hq₁,hKA,hmicro,hOrd,hMacro⟩ := hJoint m hm y hy
    have hz0 : spatialPhysicalMarks y 0 = 0 := by
      simp only [spatialPhysicalMarks,Fin.cons_zero,equilateralCoordinates_zero]
    exact nearCritical_multipoint_cutoff_eq6 (fun j => (P j).rounded y) hb hc hC hz0
      hSep hFar hq hq₁ hKA hmicro hOrd hMacro)
  refine ⟨f,fun φ j => (hf φ j).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact weighted_cell_integral_eq ((P j).p R) rp K m φ

#print axioms goodCutoff_all_spatial_tests
end KiwiLean.R404.Triangular
