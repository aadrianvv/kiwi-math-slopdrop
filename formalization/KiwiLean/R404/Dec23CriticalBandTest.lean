import KiwiLean.R404.Dec23DyadicVolumeEvent
import KiwiLean.R404.Dec23DyadicBandLimit
import KiwiLean.R404.Dec23CriticalTailDerivatives
import KiwiLean.R404.Dec23CriticalVolumeTailUpper

/-! A single unmarked, untilted volume-band normalization determines all
critical lattice coefficients. It is an actual Bernoulli event with a finite
cluster, not a local probability or an assumed smooth density. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Real KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_tail_amplitude_iff_one_band {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ↔
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)) atTop
      (𝓝 ((1-(2:ℝ)^(-(5/91:ℝ)))*cV)):=by
  obtain ⟨B,_,bound⟩:=critical_finite_tail_upper_from_disk hc disk
  have bb:∀ᶠ n:ℕ in atTop,|(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n|≤B:=by
    filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with n hn np
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg)]
    rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _)] at hn
    exact (mul_comm _ _).trans_le hn
  simpa only [finite_tail_dyadic_band] using power_tail_limit_iff_dyadic_band (finiteClusterVolumeTail critical) (l:=cV) (by norm_num:(0:ℝ)<5/91) bb

theorem critical_lattice_differences_of_one_band {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (band:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)) atTop
      (𝓝 ((1-(2:ℝ)^(-(5/91:ℝ)))*cV))) (j:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91+(j:ℝ))*diff j (fullVolumeMass critical) n)
      atTop (𝓝 (criticalDifferenceCoefficient cV j)):=
  critical_all_differences_of_tail_amplitude hc disk ((critical_tail_amplitude_iff_one_band hc disk).mpr band) j

#print axioms finite_tail_dyadic_band
#print axioms critical_tail_amplitude_iff_one_band
#print axioms critical_lattice_differences_of_one_band
end KiwiLean.R404.Triangular.RecordCross
end
