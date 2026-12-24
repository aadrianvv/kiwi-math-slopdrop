import KiwiLean.R404.Dec24GPSWiredSecondMoment
import KiwiLean.R404.Dec24GPSL2Diagonal

/-! Exact aggregate second moment on the original critical product
law, and the actual near-diagonal fine/fine domination. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal BigOperators Classical

theorem actual_wired_particle_pair {c : ℝ} {o : ℂ} {B : ℝ} (large : 4≤B)
    (x y : AreaProbe c (gpsCenterDisk o (B+2)))
    (sx : dist (center x.site) o≤B/4) (sy : dist (center y.site) o≤B/4)
    {L : ℕ} (size : 4*(L:ℝ)≤B) (close : latticeDist x.site y.site≤L)
    {K : ℝ} (K0 : 0≤K) (arms : ∀z : Site, ∀ n : ℕ, 0<n →
       (siteLaw critical).real (fullPlaneArm z n) ≤ K * (n:ℝ)^(-armExponent)) :
    (siteLaw critical).real (x.particle∩y.particle)≤
      armPairConstant K*(1+(latticeDist x.site y.site:ℝ))^(-(2*armExponent)) := by
  let τ:=shortcutThresholdConfig critical
  rw [←(measurePreserving_shortcutThresholdConfig critical).measureReal_preimage
    (x.measurable_particle.inter y.measurable_particle).nullMeasurableSet]
  have inc : τ ⁻¹' (x.particle∩y.particle) ⊆ rawGPSJoint o B x.site y.site := by
    intro w h
    have hx : x.site∈wired (gpsCenterDisk o (B+2)) (τ w) := h.1 _ (mem_singleton _)
    have hy : y.site∈wired (gpsCenterDisk o (B+2)) (τ w) := h.2 _ (mem_singleton _)
    exact ⟨(actual_gate_wired_sandwich o B (τ w) (sx.trans (by linarith))).1 hx,
      (actual_gate_wired_sandwich o B (τ w) (sy.trans (by linarith))).1 hy⟩
  exact (measureReal_mono inc (measure_ne_top _ _)).trans (two_gps_sites_price large sx sy size close K0 arms)

theorem observed_mse_exact {c : ℝ} {U : Set Site} {ι : Type*}
    (W : Finset ι) (P : ι→AreaProbe c U) (f : ι→ℝ) :
    (∫w,(∑ i∈W, f i*(P i).resid w)^2 ∂(siteLaw critical))=
      ∑ i∈W,∑ j∈W,(f i*f j)*(P i).kernel (P j) := by
  let μ:=siteLaw critical
  let g:=fun i j (w:Config)=>(f i*f j)*((P i).resid w*(P j).resid w)
  have e (w:Config) : (∑i∈W,f i*(P i).resid w)^2=∑i∈W,∑j∈W,g i j w := by
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [g];ring
  have L (i j) : Integrable (g i j) μ:= ((P i).residual_product_L1 (P j)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum W (fun i _=>integrable_finsetSum W (fun j _=>L i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum W (fun j _=>L i j)]
  apply Finset.sum_congr rfl
  intro j hj
  change (∫w,(f i*f j)*((P i).resid w*(P j).resid w) ∂μ)=_
  rw [integral_const_mul,AreaProbe.residual_product_mean]

#print axioms actual_wired_particle_pair
#print axioms observed_mse_exact
end KiwiLean.R404.GPSOccupation
end
