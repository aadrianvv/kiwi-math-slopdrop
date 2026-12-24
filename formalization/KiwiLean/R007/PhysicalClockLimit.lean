import KiwiLean.R007.PhysicalVarianceRiemann
import KiwiLean.R007.FullBoltzmannLocal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Place the ordinary full-wing variance on the n^(3/4) size
scale. The limiting variance is genuinely positive. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real Set
open scoped Topology Interval

theorem clock_int {b:ℝ} (hb:0≤b):IntervalIntegrable varianceDensity volume 0 b:=by
  apply AntitoneOn.intervalIntegrable
  exact density_anti.mono (by rw [uIcc_of_le hb];exact fun _ hx=>hx.1)
theorem clock_positive {b:ℝ} (hb:0<b):0<clock b:=by
  have H:=intervalIntegral.integral_mono_on (μ:=volume) hb.le (f:=fun _:ℝ=>varianceDensity b)
    (g:=varianceDensity) intervalIntegrable_const (clock_int hb.le)
    (fun x hx=>density_anti hx.1 hb.le hx.2)
  have L:0<b*varianceDensity b:=mul_pos hb (sq_pos_of_pos (continuum_sd_pos hb.le))
  exact L.trans_le (by simpa only [clock,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H)
theorem clock_continuousAt {b:ℝ} (hb:0<b):ContinuousAt clock b:=by
  have D:0≤b+1:=by linarith
  have K:=intervalIntegral.continuousOn_primitive_interval' (clock_int D) (left_mem_uIcc : (0:ℝ)∈uIcc 0 (b+1))
  rw [uIcc_of_le D] at K
  exact K.continuousAt (Icc_mem_nhds hb (by linarith))

theorem true_clock_limit (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    (d:ℕ→ℕ){b:ℝ}(bp:0<b)(scale:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)):
    Tendsto (fun n=>(∑i∈range (d n),cellSD (((i:ℝ)+1)/M n)^2)/M n)
      atTop (𝓝 (clock b)):=by
  let V:=fun n=>∑i∈range (d n),cellSD (((i:ℝ)+1)/M n)^2
  let g:=fun n=>clock ((d n:ℝ)/M n)-V n/M n
  have H:Tendsto g atTop (𝓝 0):=by
    apply squeeze_zero (fun n=>?_ ) (fun n=>?_ ) (tendsto_const_nhds.div_atTop large : Tendsto (fun n=>(1:ℝ)/M n) atTop (𝓝 0))
    · have h:=(physical_clock_error (P n) (d n)).1
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (P n)).mpr (by dsimp only [V];linarith only [h, mul_comm (M n) (clock _)])
    · have h:=(physical_clock_error (P n) (d n)).2
      apply (le_div_iff₀ (P n)).mpr
      calc _=M n*clock ((d n:ℝ)/M n)-V n:=by dsimp only [g];field_simp [(P n).ne'];ring
           _≤1:=h
  have C: Tendsto (fun n=>clock ((d n:ℝ)/M n)) atTop (𝓝 (clock b)):=(clock_continuousAt bp).tendsto.comp scale
  have T:=C.sub H;rw [sub_zero] at T
  apply T.congr';filter_upwards with n
  dsimp only [g,V];ring
#print axioms true_clock_limit
end KiwiLean.R007.BlockFourier
