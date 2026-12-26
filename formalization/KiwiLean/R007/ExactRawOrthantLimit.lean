import KiwiLean.R007.OrdinaryMarkedWall
import KiwiLean.R007.OrdinaryMarkedLimit
import KiwiLean.R007.ExactQuarterLayerLimit
import KiwiLean.R007.OrdinaryTerminalReferenceFloor

/-! All upper orthants of the unweighted early record have a limit at
the genuine stationary power, with no restriction on the three levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.MacroBridge
open KiwiLean.R007.SideCLT
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem marked_reference {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a D : ℝ} (dp : 0 < D) (stationary : StationaryPrefactor a D) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t => exp (a*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0})
        atTop (𝓝 C) ∧
      ∀ B η : ℝ, 0 ≤ B → 0 < η → ∃ d : ℝ, 0 < d ∧
        Tendsto (fun t => exp (a*t)*softMass P J t B η) atTop (𝓝 d) := by
  obtain ⟨Ω',ms',Q,pr',I,law'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨u,F,G,_,fp,gp,hard,cau,_,_,_⟩ := canonical_reference_prefactors law law'
  have U : Tendsto (fun t => exp (u*t)*P.real (freeGrid J t)) atTop (𝓝 G) := by
    apply cau.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [stationary_grid_mass_matches law law' ht]
  have same : u = a := (positive_prefactor_unique gp dp U (stationary law).1).1
  subst u
  obtain ⟨v,C,_,cp,hc,soft⟩ := actual_soft_prefactors law
  have eq : v = a := (positive_prefactor_unique cp fp hc hard).1
  subst v
  exact ⟨C,cp,hc,soft⟩

theorem quarter_power_ratio (a : ℝ) :
    Tendsto (fun n => (((quarterSide (temperature n):ℝ)+1)/temperature n)^(-a))
      atTop (𝓝 ((1/4:ℝ)^(-a))) := by
  have I : Tendsto (fun n => 1/temperature n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop temperature_large
  have J := (quarter_split_asymptotic temperature temperature_pos temperature_large).1.add I
  rw [add_zero] at J
  simp_rw [add_div]
  exact J.rpow_const (Or.inl (by norm_num))

theorem stationary_raw_orthants {a D : ℝ} (dp : 0 < D) (stat : StationaryPrefactor a D)
    (r s d : ℝ) :
    ∃ c : ℝ, Tendsto (fun n => rawOrthant a n r s d) atTop (𝓝 c) := by
  obtain ⟨Ω,ms,P,pr,J,law⟩ := exists_family Gaussian.Driving
  obtain ⟨ρ,ar,r1,br,_⟩ := terminal_grid_parameters
  obtain ⟨C,cp,hard,soft⟩ := marked_reference law dp stat
  have ep : 0 < -log ρ := neg_pos.mpr (log_neg ((by positivity : 0 < (1:ℝ)/sqrt 2).trans ar) r1)
  let m := fun n => quarterSide (temperature n)
  obtain ⟨heat,ml,cap⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  have lim : ∀ᶠ n in atTop, (m n:ℝ) ≤ temperature n :=
    cap.mono fun n hn => (le_add_of_nonneg_right zero_le_one).trans hn
  obtain ⟨c,H⟩ := marked_wall_limit law ar r1 br cp hard
    (fun B bp => soft B _ bp ep) ml temperature_pos lim r
    (fun n => areaMarks (temperature_pos n) (m n) s d)
    (fun _ bp => marked_retained_limit law ar r1 br bp (by norm_num : (0:ℝ) < 1/4) ml
      temperature_pos lim heat r s d)
  refine ⟨_, ((quarter_power_ratio a).mul H).congr' ?_⟩
  filter_upwards [ml.eventually_gt_atTop 0] with n hn
  have dn : 0 < (quarterSide (temperature n):ℝ)+1 := by positivity
  have mp := temperature_pos n
  unfold rawOrthant
  rw [quarter_orthant_mass hn r s d]
  dsimp only [m,originalTilt]
  rw [Real.div_rpow dn.le mp.le,Real.rpow_neg dn.le,Real.rpow_neg mp.le]
  field_simp [(Real.rpow_pos_of_pos dn a).ne',(Real.rpow_pos_of_pos mp a).ne']

#print axioms stationary_raw_orthants
end KiwiLean.R007.Gaussian
