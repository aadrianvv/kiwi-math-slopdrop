import KiwiLean.R404.Dec23CompactDiskVariation
import KiwiLean.R404.TriangularRelocatedArmStability
/-! Published critical disk amplitude without any convergence rate, together
with the actual finite Bernoulli four-arm transport, gives the required
microscopic calibration at every separated moving mark of a bounded
nearcritical family. The constant and spatial scale are uniform across
paths with the same limiting tilt; the cutoff mesh may depend on the path. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem relocated_from_plain_disk {ι σ:Type*}{z:ι→PhysicalPlane}{o:ι}{lam:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam){M D K c:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K)
    (hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃b C:ℝ,0<b ∧ 0<C ∧ LocatedMicroscopicArmBound f b c C:=by
  let J:=|lam|+1
  have J0:0≤J:=by dsimp only [J];positivity
  obtain ⟨d,A,dp,Ap,actual⟩:=compact_centered_calibration env K1 uniform disk J0
  have C0:0<(4*A+c)/c:=by positivity
  refine ⟨d/2,(4*A+c)/c,half_pos dp,C0,locatedMicroscopicArmBound_of_centered hc Ap.le ?_⟩
  intro j b bp bd
  have bound:∀ᶠ R:ℝ in atTop,|((f j).p R:ℝ)-(critical:ℝ)| * R^(3/4:ℝ)≤J:=by
    filter_upwards [Metric.tendsto_nhds.mp (f j).parameter_limit 1 zero_lt_one,(f j).parameter_eq,
      eventually_gt_atTop (0:ℝ)] with R near eq rp
    have H:=abs_add_le ((f j).parameter R-lam) lam
    rw [sub_add_cancel] at H
    rw [Real.dist_eq] at near
    change |((f j).p R:ℝ)-1/2| * R^(3/4:ℝ)≤|lam|+1
    rw [eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _),Real.rpow_neg rp.le]
    have val:=Real.rpow_pos_of_pos rp (3/4:ℝ)
    calc _=|(f j).parameter R|:=by field_simp [val.ne']
         _≤_:=by linarith only [H,near]
  exact actual tendsto_id (f j).p bound b bp (by linarith only [bd])

#print axioms relocated_from_plain_disk
end KiwiLean.R404.Triangular.RecordCross