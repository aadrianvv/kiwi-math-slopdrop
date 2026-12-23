import KiwiLean.R404.Dec23PolynomialFloor
import KiwiLean.R404.Dec23TrueCentralRatio
import KiwiLean.R404.Dec23LateTailMassBlock
import KiwiLean.R404.Dec23CriticalLocalUpper
import KiwiLean.R404.GridDifferences

/-! Local-to-pointwise inference for the actual critical law. Its inputs
are the standard two-sided critical finite-cluster tail and the first
pointwise difference upper, not a local limit, positivity hypothesis at
every volume, near-critical input, or assumption about a profile. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_polynomial_from_eventual_tail_and_first_difference
    {a B C : ℝ} (ap:0<a) (C0:0≤C)
    (tail:∀ᶠ n:ℕ in atTop, a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)))
    (first:∀ᶠ n:ℕ in atTop,(n:ℝ)^(1+5/91+(1:ℝ)) * |diff 1 (fullVolumeMass critical) n| ≤ C) :
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  let ρ:ℝ:=1+5/91
  have ρ0:0≤ρ := by norm_num [ρ]
  obtain ⟨M,M2,δ,dp,atoms⟩ := finite_size_positive_in_every_late_block critical (by norm_num : (0:ℝ)<5/91) ap tail
  have block:∀ᶠ N:ℕ in atTop, ∃j:ℕ,N≤j ∧ j≤M*N ∧ δ*(j:ℝ)^(-ρ)≤fullVolumeMass critical j := by
    filter_upwards [eventually_gt_atTop (0:ℕ),atoms] with N Np atom
    obtain ⟨j,Nj,jM,h⟩:=atom
    have pos:0<(N:ℝ):=Nat.cast_pos.mpr Np
    have dec:(j:ℝ)^(-ρ)≤(N:ℝ)^(-ρ) := Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast Nj) (neg_nonpos.mpr ρ0)
    refine ⟨j,Nj,jM.le,(mul_le_mul_of_nonneg_left dec dp.le).trans ?_⟩
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos pos ρ),mul_comm]
    exact h
  have smooth:∀ᶠ j:ℕ in atTop,|fullVolumeMass critical (j+1)-fullVolumeMass critical j|
      ≤ C*(j:ℝ)^(-(ρ+1)) := by
    filter_upwards [first,eventually_gt_atTop (0:ℕ)] with j h jp
    have pos:0<(j:ℝ):=Nat.cast_pos.mpr jp
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pos _),mul_comm]
    exact h
  exact IntervalSmoothing.eventual_polynomial (fun _=>measureReal_nonneg)
    (fun _ _ ha hb=>AnimalJoin.cluster_supermultiplicative critical ha hb) ρ0 dp C0 (by omega : 0<M) block smooth

theorem true_central_of_eventual_tail_and_first_difference
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {a B C:ℝ} (ap:0<a) (C0:0≤C)
    (tail:∀ᶠ n:ℕ in atTop, a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)))
    (first:∀ᶠ n:ℕ in atTop,(n:ℝ)^(1+5/91+(1:ℝ)) * |diff 1 (fullVolumeMass critical) n| ≤ C) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_from_eventual_tail_and_first_difference ap C0 tail first
  exact central_ratio_of_polynomial_floor scale H0 floor

/-- No hypothesis on pointwise differences or on an exact tail amplitude:
the j=1 estimate here is now a theorem for the true site law. -/
theorem critical_polynomial_of_disk_and_tail {c a B:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (ap:0<a)
    (tail:∀ᶠ n:ℕ in atTop, a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ))):
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  obtain ⟨C,C0,first⟩:=critical_local_difference_upper_from_disk hc lim 1
  apply critical_polynomial_from_eventual_tail_and_first_difference ap C0 tail
  simpa only [Nat.cast_one] using first

theorem central_relative_of_disk_and_tail {c a B:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (ap:0<a)
    (tail:∀ᶠ n:ℕ in atTop, a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)))
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_of_disk_and_tail hc lim ap tail
  exact central_ratio_of_polynomial_floor scale H0 floor

#print axioms critical_polynomial_of_disk_and_tail
#print axioms central_relative_of_disk_and_tail
#print axioms critical_polynomial_from_eventual_tail_and_first_difference
#print axioms true_central_of_eventual_tail_and_first_difference
end KiwiLean.R404.Triangular
