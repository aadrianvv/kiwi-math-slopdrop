import KiwiLean.R404.TriangularMultipointLimitInputs
/-! Tightness of the normalized bias path follows from its scalar convergence. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem bounded_parameter {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) :
    ∀ᶠ R : ℝ in atTop, |(f.p R:ℝ)-1/2| ≤(|lam|+1)*R^(-(3/4:ℝ)) := by
  have h := (Metric.tendsto_nhds.mp f.parameter_limit) 1 one_pos
  filter_upwards [h,f.parameter_eq,eventually_gt_atTop (0:ℝ)] with R hR he R0
  have h' : |f.parameter R-lam|<1 := by simpa only [Real.dist_eq] using hR
  have absP : |f.parameter R| ≤|lam|+1 := by
    calc
      _ = |(f.parameter R-lam)+lam| := by rw [sub_add_cancel]
      _ ≤ |f.parameter R-lam|+|lam| := abs_add_le _ _
      _ ≤ _ := by linarith only [h']
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg R0.le _)]
  exact mul_le_mul_of_nonneg_right absP (Real.rpow_nonneg R0.le _)

#print axioms bounded_parameter
end KiwiLean.R404.Triangular.OrdinaryArms
