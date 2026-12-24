import KiwiLean.R404.Dec23VolumeReadCore
import KiwiLean.R404.MultipointCauchyEstimate
import KiwiLean.R404.TriangularArmIndependence
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.VolumeRead
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
theorem common_compact_read {ι σ:Type*}[Nonempty σ]{l:Filter ι}[l.NeBot]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:σ→ι→Icc (0:ℝ) 1)(f:VolumeRead)
    {A q:ℝ}(qp:0<q)(q1:q≤1)
    (physical:∀j,∀ᶠ n in l,(R n)^armExponent*(siteLaw (p j n)).real (fullPlaneArm 0 ⌊R n⌋₊)≤A)
    (excision:∀m:ℕ,∃K:ℝ,0<K ∧ ∀ᶠ r:ℝ in atTop,∀v:Icc (0:ℝ) 1,
       |f.full v r-f.visible v r K|≤(r^armExponent*(siteLaw v).real (fullPlaneArm 0 ⌊r⌋₊))*(1-q)^m)
    (limits:∀K:ℝ,0<K→∃v:ℝ,∀j,Tendsto (fun n=>f.visible (p j n) (R n) K) l (𝓝 v)):
    ∃v:ℝ,∀j,Tendsto (fun n=>f.full (p j n) (R n)) l (𝓝 v):=by
  let L:=fun j n=>f.full (p j n) (R n)
  have ex (ε:ℝ)(ep:0<ε):∃v:ℝ,∀j,∀ᶠ n in l,|L j n-v|≤ε:=by
    have geom:Tendsto (fun m:ℕ=>A*(1-q)^m) atTop (𝓝 0):=by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr q1) (by linarith:1-q<1)).const_mul A
    obtain ⟨m,small⟩:=(geom.eventually (Iio_mem_nhds (show (0:ℝ)<ε/3 by positivity))).exists
    obtain ⟨K,Kp,cut⟩:=excision m
    obtain ⟨v,V⟩:=limits K Kp
    refine ⟨v,fun j=>?_⟩
    filter_upwards [inf.eventually cut,physical j,Metric.tendsto_nhds.mp (V j) (ε/3) (by positivity)] with n C H H'
    rw [Real.dist_eq] at H'
    have first:|L j n-f.visible (p j n) (R n) K|≤A*(1-q)^m:=(C _).trans (mul_le_mul_of_nonneg_right H (pow_nonneg (sub_nonneg.mpr q1) _))
    exact (abs_sub_le (L j n) (f.visible (p j n) (R n) K) v).trans (by linarith only [first,H',small,ep])
  exact common_limit_of_approximation L ex

#print axioms common_compact_read
end KiwiLean.R404.Triangular.RecordCross.VolumeRead
