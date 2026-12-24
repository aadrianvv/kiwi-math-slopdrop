import KiwiLean.R404.Dec24NolinOneWindow
import KiwiLean.R404.Dec24UniformBiasExtraction
/-! Remove all pathwise thresholds in the arm upper bound at the
reference radius. Small integer radii cost a single finite constant;
no restriction on the bias away from criticality is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped Topology
theorem all_bias_inner_arm {ε q g η c d:ℝ}(P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)):
    ∃ A:ℝ,0<A ∧ ∀ p:Bias,(p:ℝ)≠1/2→∀ n:ℕ,0<n → (n:ℝ)≤|(p:ℝ)-1/2|^(-(4/3:ℝ)) →
      (siteLaw p).real (fullPlaneArm 0 n)≤A*(n:ℝ)^(-armExponent):=by
  obtain ⟨k,K,_,Kp,arms⟩:=common_colored_powers (A:=1) P amp oneWord one_pos one_pos dp sharp4 sharp1
  let Test:=fun (R:ℝ)(p:Bias)=>∀ n:ℕ,0<n→(n:ℝ)≤R→ (siteLaw p).real (fullPlaneArm 0 n)≤K*(n:ℝ)^(-armExponent)
  obtain ⟨l₀,_,bound⟩:=unit_bias_uniform (Test:=Test) (fun path hp=>by
    filter_upwards [arms path hp] with R ar n pos le
    exact (ar n pos (by simpa only [one_mul] using le)).2)
  let A:=max K ((l₀:ℝ)^armExponent)
  refine ⟨A,Kp.trans_le (le_max_left _ _),?_⟩
  intro p off n hn hi
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have ap:0≤armExponent:=by norm_num [armExponent]
  have hp : 0 < |(p:ℝ)-1/2|:=abs_pos.mpr (sub_ne_zero.mpr off)
  by_cases large:l₀≤n
  · have pw:=Real.rpow_le_rpow np.le hi (by norm_num:0≤(3/4:ℝ))
    rw [←Real.rpow_mul hp.le,show (-(4/3:ℝ))*(3/4:ℝ)=-1 by norm_num,Real.rpow_neg_one] at pw
    have band:=mul_le_mul_of_nonneg_left pw hp.le
    rw [mul_inv_cancel₀ hp.ne'] at band
    exact (bound n large p band n hn le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg np.le _))
  · have less:(n:ℝ)≤l₀:=by exact_mod_cast (not_le.mp large).le
    have a:(n:ℝ)^armExponent≤A:=(Real.rpow_le_rpow np.le less ap).trans (le_max_right _ _)
    apply (measureReal_le_one (μ:=siteLaw p)).trans
    rw [Real.rpow_neg np.le,←div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos np _)).mpr a
#print axioms all_bias_inner_arm
end KiwiLean.R404.Triangular.OrdinaryArms
