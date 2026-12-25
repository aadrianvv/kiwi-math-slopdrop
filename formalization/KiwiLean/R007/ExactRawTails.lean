import KiwiLean.R007.OrdinaryRetainedContrastTail
import KiwiLean.R007.ExactRawOrthantLimit
import KiwiLean.R007.OrdinaryRetainedSumTail

/-! The two centered areas are tight on every fixed lower half-line
of allowed slopes. The escape bound for a single wall is applied before
choosing the cutoffs on the two area coordinates. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.MacroBridge
open KiwiLean.R007.SideCLT
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem quarter_reference_bound {a D : ℝ} {f : ℝ → ℝ} (dp : 0 < D)
    (conv : Tendsto (fun t => exp (a*t) * f t) atTop (𝓝 D)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      (temperature n)^a * f (log ((quarterSide (temperature n):ℝ)+1)) ≤ B := by
  obtain ⟨_,ml,_⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  have H := (quarter_power_ratio a).mul (conv.comp (ordinary_side_log_tendsto ml))
  refine ⟨(1/4:ℝ)^(-a) * D + 1,by positivity,?_⟩
  filter_upwards [H.eventually_lt_const (lt_add_one _)] with n bound
  have dn : 0 < (quarterSide (temperature n):ℝ)+1 := by positivity
  have mp := temperature_pos n
  apply le_trans _ bound.le
  dsimp only [Function.comp_apply]
  rw [Real.div_rpow dn.le mp.le,Real.rpow_neg dn.le,Real.rpow_neg mp.le,
    mul_comm a,← Real.rpow_def_of_pos dn]
  exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos dn a).ne',(Real.rpow_pos_of_pos mp a).ne'])

theorem raw_tail_assembly {M a x y w z p C H ε : ℝ}
    (mp : 0 < M) (cp : 0 < C) (pn : 0 ≤ p)
    (hard : M^a * z ≤ H) (soft : M^a * w ≤ C)
    (small : H * p ≤ ε/2)
    (outer : |x - y| ≤ z * p)
    (inner : y ≤ w * (ε/2/C)) (ep : 0 < ε) :
    M^a * x ≤ ε := by
  have left := sub_le_iff_le_add.mp ((le_abs_self (x-y)).trans outer)
  calc
    _ ≤ M^a * (z*p + w*(ε/2/C)) :=
      mul_le_mul_of_nonneg_left (left.trans (add_le_add le_rfl inner)) (rpow_nonneg mp.le _)
    _ = (M^a*z)*p + (M^a*w)*(ε/2/C) := by ring
    _ ≤ H*p + C*(ε/2/C) := by gcongr
    _ ≤ ε := by rw [mul_div_cancel₀ _ cp.ne']; linarith only [small]

#print axioms quarter_reference_bound
#print axioms raw_tail_assembly

theorem stationary_raw_tails {a D : ℝ} (dp : 0 < D) (stat : StationaryPrefactor a D)
    {R ε : ℝ} (rn : 0 ≤ R) (ep : 0 < ε) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ n in atTop,
      let M := temperature n
      let m := quarterSide M
      M^a * (pairLaw (originalTilt n) m).real
        (ordinaryEarlyComparison m m (slopeThreshold M (-R)) ∩
          {v | X < |wingTotal M (temperature_pos n) v| ∨ X < lastWingContrast m M v}) ≤ ε := by
  obtain ⟨Ω,ms,P,pr,J,law⟩ := exists_family Gaussian.Driving
  obtain ⟨ρ,ar,r1,br,hu⟩ := terminal_grid_parameters
  obtain ⟨h,hp,hard,soft⟩ := marked_reference law dp stat
  obtain ⟨H,_,hardBound⟩ := quarter_reference_bound hp hard
  obtain ⟨N,K,q,kn,qn,qu,outer⟩ := slope_marked_outer J law ar r1 br
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one qn qu).const_mul (H*(1+R)^N*K)
  rw [mul_zero] at decay
  obtain ⟨j,hj⟩ := (decay.eventually_lt_const (half_pos ep)).exists
  let B := (2:ℝ)^j + R
  let η := -log ρ
  have bn : 0 ≤ B := by unfold B; positivity
  have ηp : 0 < η := neg_pos.mpr (log_neg ((by positivity : 0 < (1:ℝ)/sqrt 2).trans ar) r1)
  obtain ⟨c,cp,lim⟩ := soft B η bn ηp
  obtain ⟨C,cpos,softBound⟩ := quarter_reference_bound cp lim
  let δ := ε/2/C
  have δp : 0 < δ := by dsimp only [δ]; positivity
  let m := fun n => quarterSide (temperature n)
  obtain ⟨heat,ml,cap⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  have side : ∀ᶠ n in atTop, (m n:ℝ) ≤ temperature n :=
    cap.mono fun n hn => (le_add_of_nonneg_right zero_le_one).trans hn
  obtain ⟨X,xp,sum⟩ := retained_sum_tight law ml temperature_pos side heat
    (by norm_num : (0:ℝ) < 1/4) bn ηp.le (half_pos δp)
  obtain ⟨Y,_,contrast⟩ := retained_positive_contrast law ar r1 br hu bn (half_pos δp)
  refine ⟨max X Y,xp.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ml.eventually_gt_atTop 0,side,(ordinary_side_log_tendsto ml).eventually_ge_atTop 1,
    hardBound,softBound,sum] with n hm hlim time hardCap softCap sum
  intro M m
  have mp := temperature_pos n
  let b := slopeThreshold M (-R)
  let marks := {v : ArrayPair m | max X Y < |wingTotal M mp v| ∨ max X Y < lastWingContrast m M v}
  let T := log ((m:ℝ)+1)
  let A := ordinarySoftWall J T B η
  let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
  let F := fun z => (permanentGibbsPair J hm mp hlim z).swap
  have slope (k : ℕ) (_ : k ≤ m) : -(R*k*sqrt M) ≤ b k := by
    unfold b slopeThreshold
    exact le_of_eq (by ring)
  have cut := outer hm mp hlim rn time j b slope marks
  let p := (1+R)^N*K*q^j
  have fee : H*p ≤ ε/2 := by unfold p; linarith only [hj]
  have loss : Q.real (F ⁻¹' (ordinaryEarlyComparison m m b ∩ marks)) ≤ softMass P J T B η * δ := by
    have low := sum hm hlim
    have high := contrast hm mp hlim time
    refine (measureReal_mono ?_ (measure_ne_top Q _)).trans
      ((measureReal_union_le ..).trans ((add_le_add low high).trans_eq ?_))
    · intro z hz
      rcases hz.2 with bad|bad
      · exact Or.inl ((le_max_left _ _).trans_lt bad)
      · exact Or.inr ((le_max_right _ _).trans_lt bad)
    · rw [← mul_add, add_halves]
  apply raw_tail_assembly mp cpos (show 0 ≤ p by unfold p; positivity) hardCap softCap fee _ loss ep
  dsimp only [p]
  rw [← mul_assoc,← mul_assoc]
  exact cut

#print axioms stationary_raw_tails
end KiwiLean.R007.Gaussian
