import KiwiLean.R007.OrdinaryCanonicalGibbsOrder
import KiwiLean.R007.OrdinaryWallPositive
import KiwiLean.R007.OrdinaryRetainedLimit
import KiwiLean.R007.ActualSoftCapLimit

/-! A positive common equivalent for the genuine Gibbs comparisons.
The exponent is the stationary Gaussian persistence exponent. The
amplitude may depend on the limiting heat ratio but is uniform over
all thresholds between zero and the cut index. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem ordinary_gibbs_equivalent {a D θ : ℝ} (dp : 0 < D) (stationary : StationaryPrefactor a D)
    (tp : 0 < θ) (tu : θ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ OrdinaryFamilyLimit (ordinaryNormalized a) θ c := by
  obtain ⟨Ω,ms,P,pr,J,law⟩ := exists_family Gaussian.Driving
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
  have sl : (1:ℝ)/sqrt 2 < 1 := by
    rw [div_lt_iff₀ (sqrt_pos.mpr (by norm_num)),one_mul]
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
  obtain ⟨r,rp,r1⟩ := exists_between (max_lt sl packetGain_mem.2)
  obtain ⟨ar,br⟩ := max_lt_iff.mp rp
  have ep : 0 < -log r := neg_pos.mpr (log_neg ((by positivity : 0 < (1:ℝ)/sqrt 2).trans ar) r1)
  obtain ⟨c,family⟩ := ordinary_wall_limit law ar r1 br cp hc
    (fun d hd => soft d (-log r) hd ep)
    (fun _ hd => ordinary_retained_price_limit law ar r1 br hd tp)
  exact ⟨c,ordinary_wall_limit_pos law ar r1 br cp hc tp tu family,family⟩

#print axioms ordinary_gibbs_equivalent
end KiwiLean.R007.Gaussian
