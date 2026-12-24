import KiwiLean.R404.Dec23QuasiPolynomialFloor
import KiwiLean.R404.Dec23EntropySizeRatio
import KiwiLean.R404.Dec23TrueCentralRatio
import KiwiLean.R404.Dec23TailMassBlock
/-! Genuine finite cluster tails at one critical parameter force
unregularized stability at sqrt(n) log(n) scale. No pointwise
first-difference or inverse-Fourier hypotheses remain. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem quasi_floor_from_finite_tail (p:Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1)
    {γ a B:ℝ} (gp:0<γ) (ap:0<a)
    (tail:∀n:ℕ,0<n → a*(n:ℝ)^(-γ)≤finiteClusterVolumeTail p n ∧
      finiteClusterVolumeTail p n≤B*(n:ℝ)^(-γ)) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*(log (n:ℝ))^2)≤fullVolumeMass p n := by
  let ρ:ℝ:=1+γ
  have ρ0:0≤ρ := by dsimp only [ρ];linarith
  obtain ⟨M,M2,δ,dp,atoms⟩:=finite_size_positive_in_every_block p gp ap tail
  have block:∀ᶠ N:ℕ in atTop,∃j:ℕ,N≤j ∧ j≤M*N ∧ δ*(j:ℝ)^(-ρ)≤fullVolumeMass p j := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N Np
    obtain ⟨j,Nj,jM,h⟩:=atoms N Np
    have pos:0<(N:ℝ):=Nat.cast_pos.mpr Np
    have dec:(j:ℝ)^(-ρ)≤(N:ℝ)^(-ρ) := Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast Nj) (neg_nonpos.mpr ρ0)
    refine ⟨j,Nj,jM.le,(mul_le_mul_of_nonneg_left dec dp.le).trans ?_⟩
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos pos ρ),mul_comm]
    exact h
  exact IntervalSmoothing.quasipolynomial_floor (fun _=>measureReal_nonneg)
    (positive_exact_mass p p0 p1 (by decide : 0<1))
    (fun _ _ ha hb=>AnimalJoin.cluster_supermultiplicative p ha hb) ρ0 dp (by omega : 0<M) block

theorem true_central_of_two_sided_tail {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>sqrt (n:ℝ)*log (n:ℝ)*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {γ a B:ℝ} (gp:0<γ) (ap:0<a)
    (tail:∀n:ℕ,0<n → a*(n:ℝ)^(-γ)≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-γ)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨K,Kp,floor⟩:=quasi_floor_from_finite_tail critical (by norm_num [critical]) (by norm_num [critical]) gp ap tail
  let h (n:ℕ):=K*(log (n:ℝ))^2
  have logtop:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have top:Tendsto h atTop atTop := by
    simpa only [h,pow_two] using (logtop.atTop_mul_atTop₀ logtop).const_mul_atTop Kp
  have little:Tendsto (fun n:ℕ=>h n/(n:ℝ)) atTop (𝓝 0) := by
    have g: Tendsto (fun x:ℝ=>(log x)^2/x) atTop (𝓝 0) := by
      simpa only [Real.rpow_two,Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [h,Function.comp_apply,mul_div_assoc,mul_zero] using (g.comp tendsto_natCast_atTop_atTop).const_mul K
  have cap:∀ᶠ n:ℕ in atTop,h n≤(n:ℝ)/4 := by
    filter_upwards [little.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),eventually_gt_atTop (0:ℕ)] with n hr hn
    have xx:0<(n:ℝ):=by exact_mod_cast hn
    have L: h n≤(1/4)*(n:ℝ) := (div_le_iff₀ xx).mp hr.le
    linarith only [L]
  apply entropy_ratio_limit top cap (by simpa only [h,neg_mul] using floor)
  have eq(n:ℕ):sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|=sqrt K*(sqrt (n:ℝ)*log (n:ℝ)*|2*(p n:ℝ)-1|) := by
    dsimp only [h];rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul Kp.le,Real.sqrt_sq (Real.log_natCast_nonneg n)];ring
  simpa only [eq,mul_zero] using scale.const_mul (sqrt K)

#print axioms quasi_floor_from_finite_tail
#print axioms true_central_of_two_sided_tail
end KiwiLean.R404.Triangular
