import KiwiLean.R007.OrdinaryMarkedPrice
import KiwiLean.R007.OrdinaryGibbsEquivalent
import KiwiLean.R007.ExactQuarterLayer
import KiwiLean.R007.ExactQuarterSplitLimit

/-! Removing the wall with two auxiliary area marks. The height is
chosen after fixing the signed slope but before the partition size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.MacroBridge
open KiwiLean.R007.SideCLT
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem marked_wall_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {ρ : ℝ} (ar : 1/sqrt 2 < ρ) (r1 : ρ < 1) (br : packetGain < ρ)
    {a C : ℝ} (cp : 0 < C)
    (hard : Tendsto (fun t => exp (a*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0})
      atTop (𝓝 C))
    (soft : ∀ D : ℝ, 0 ≤ D → ∃ d : ℝ, 0 < d ∧
      Tendsto (fun t => exp (a*t)*softMass P J t D (-log ρ)) atTop (𝓝 d))
    {m : ℕ → ℕ} {M : ℕ → ℝ} (ml : Tendsto m atTop atTop)
    (mp : ∀ n, 0 < M n) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (r : ℝ) (B : ∀ n, Set (ArrayPair (m n)))
    (retained : ∀ D : ℝ, 0 ≤ D → ∃ c : ℝ, Tendsto (fun n => markedPrice J D (-log ρ) (mp n)
      (ordinaryEarlyComparison (m n) (m n) (slopeThreshold (M n) r) ∩ B n)) atTop (𝓝 c)) :
    ∃ c : ℝ, Tendsto (fun n => ((m n:ℝ)+1)^a * (pairLaw (boltzTilt (M n) (mp n)) (m n)).real
      (ordinaryEarlyComparison (m n) (m n) (slopeThreshold (M n) r) ∩ B n)) atTop (𝓝 c) := by
  obtain ⟨N,K,q,kn,qn,qu,H⟩ := slope_marked_outer J law ar r1 br
  apply marked_approximation_limit
  intro ε ep
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one qn qu).const_mul (2*C*(1+|r|)^N*K)
  rw [mul_zero] at decay
  obtain ⟨j,hj⟩ := (decay.eventually_lt_const ep).exists
  let D := (2:ℝ)^j + |r|
  obtain ⟨d,dp,L⟩ := soft D (by unfold D; positivity)
  obtain ⟨c,lim⟩ := retained D (by unfold D; positivity)
  have tl := ordinary_side_log_tendsto ml
  have S := L.comp tl
  refine ⟨_,_,S.mul lim,?_⟩
  filter_upwards [ml.eventually_gt_atTop 0,cap,tl.eventually_ge_atTop 1,
    (hard.comp tl).eventually_lt_const (show C < 2*C by linarith),
    S.eventually_const_lt dp] with n hm hcap time hardUpper softPos
  let T := log ((m n:ℝ)+1)
  let Z := P.real {z | ∀ i : ℚ, J (interior T (grid T i)) z ≤ 0}
  have nz : softMass P J T D (-log ρ) ≠ 0 := by
    change 0 < exp (a*T)*softMass P J T D (-log ρ) at softPos
    exact right_ne_zero_of_mul softPos.ne'
  have slope (k : ℕ) (_ : k ≤ m n) : -(|r| * k*sqrt (M n)) ≤ slopeThreshold (M n) r k := by
    have le := mul_le_mul_of_nonneg_right (neg_abs_le r) (show 0 ≤ (k:ℝ)*sqrt (M n) by positivity)
    unfold slopeThreshold
    linarith only [le]
  have err := H hm (mp n) hcap (abs_nonneg r) time j _ slope (B n)
  change exp (a*T)*Z < 2*C at hardUpper
  simp only [Function.comp_apply,markedPrice,dite_eq_left (And.intro hm hcap)]
  rw [Real.rpow_def_of_pos (by positivity : 0 < (m n:ℝ)+1),mul_comm _ a,
    mul_assoc (exp _) (softMass ..),mul_div_cancel₀ _ nz,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left err (exp_pos (a*T)).le).trans
  calc exp (a*T) * (Z * (1+|r|)^N * K * q^j)
          = exp (a*T)*Z*(1+|r|)^N*K*q^j := by ring
       _ ≤ 2*C*(1+|r|)^N*K*q^j := by gcongr
       _ ≤ ε := hj.le

#print axioms marked_wall_limit
end KiwiLean.R007.Gaussian
