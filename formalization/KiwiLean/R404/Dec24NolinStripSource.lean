import KiwiLean.R404.Dec24LengthCalibration
import KiwiLean.R404.Dec24NolinRectangleTrim
import KiwiLean.R404.TriangularMultipointLimitInputs
/-! Precisely Nolin’s ordinary (3.4) strip crossings and (7.13) lower length product,
without any six-arm or FISHER supplier. The comparison (6.1) of six-word events
is only needed in the separate shortcut branch. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
def minority (p:Bias):Bias:= if (p:ℝ)<1/2 then p else unitInterval.symm p
/-- Eq. (3.1), off critical; the value at critical is ignored throughout
by the first alternative of `embeddedWindow`, i.e. L(1/2)=∞. -/
def nolinLength (ε:ℝ)(p:Bias):ℕ := sInf {n:ℕ|0<n ∧
  (siteLaw (minority p)).real (relaxedHorizontal 0 0 n n)≤ε}
structure PublishedStrips (ε:ℝ) (q g η:ℝ) : Prop where
  epsilon_pos : 0<ε
  epsilon_half : ε<1/2
  positive_q : 0<q
  positive_g : 0<g
  near : 0<η
  /-- (3.4), specializing the homogeneous closed colour in one translate, at heights n≥3 to exclude degenerate strips with no interior row. -/
  rsw : ∀ p:Bias,∀ color:Bool,∀ n:ℕ,3≤n→embeddedWindow p (nolinLength ε) n →
     q≤(siteLaw (if color then p else unitInterval.symm p)).real (relaxedHorizontal (-1) (-1) (803*n) n)
  /-- Lower bound (7.13); relaxing the terminal marker disjointness
  in `axialFour` only increases the right-hand side. -/
  product : ∀ p:Bias, (p:ℝ)≠1/2 → |(p:ℝ)-1/2|<η →
     g≤|(p:ℝ)-1/2| * (nolinLength ε p:ℝ)^2*axialFour (nolinLength ε p)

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
