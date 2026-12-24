import KiwiLean.R404.Dec23PositiveSiteAssembly
import KiwiLean.R404.Dec23CriticalAnchoredPowers
import KiwiLean.R404.Dec23BalancedWindowReadout
import KiwiLean.R404.Dec23CriticalThreeAperture
/-! Correct four-arm nearcritical aperture for the actual independent triangular
site law. Critical input only: DGLZ's one-root sharp four and nonendpoint
variable-four and six powers, and the standard critical one-arm envelope.
No Nolin comparison below the characteristic length, Kesten product, or
moving-arm premise is used. This is not a GPS trajectory convergence result. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem positive_phase_window_of_init {M H : ℝ} (init : AnchorInitialization) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=by
  obtain ⟨K,large,K1,base⟩:=init gateFactor
  obtain ⟨z,zp,tri⟩:=small_rank_three_aperture K1 env
  let B:=tripleCoeff M H (annFourCost K)
  let L:=max 1 (totalSiteBudget K B)
  have Lp:0<L:=zero_lt_one.trans_le (le_max_left _ _)
  have Kp:=zero_lt_one.trans_le K1
  obtain ⟨b,bp,good⟩:=simultaneous_weighted_window anchorWeight (fun Q=>(anchorWeight_pos Q).le) Kp Lp zp base (by
    intro Q hard p cp close earlier
    have T:ThreePrices Q p B:=tri Q p cp.le close earlier
    have actual:=genuine_positive_site_sum K1 cp.le earlier T (hard_query_wide large hard)
    apply actual.trans
    have scale0:0≤Q.scale:=Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc _≤L*(Q.scale*anchorWeight Q):=mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg scale0 (anchorWeight_pos Q).le)
         _=_:=by ring)
  exact ⟨b,K,bp,K1,good⟩

theorem positive_phase_window_from_prices {M H : ℝ} (prices : CriticalPrices) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=
  positive_phase_window_of_init prices.anchor env

theorem positive_phase_window_from_critical_orders {D:ℝ→Set Site}{err M H:ℝ}(disks:DiskMasks D err)
    (orders:CriticalDiskOrders D) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=
  positive_phase_window_of_init (critical_anchor_initialization disks orders) env

theorem four_window_of_init {M H : ℝ} (init : AnchorInitialization) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ Clock.Window b K:=by
  obtain ⟨b,K,bp,K1,good⟩:=positive_phase_window_of_init init env
  exact ⟨b,K*(2:ℝ)^(5/4:ℝ),bp,one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num) (by norm_num)),
    balanced_window_from_positive_queries K1 good⟩

theorem four_window_from_prices {M H : ℝ} (prices : CriticalPrices) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ Clock.Window b K:=
  four_window_of_init prices.anchor env

theorem four_window_from_critical_orders {D:ℝ→Set Site}{err M H:ℝ}(disks:DiskMasks D err)
    (orders:CriticalDiskOrders D) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ Clock.Window b K:=
  four_window_of_init (critical_anchor_initialization disks orders) env

#print axioms positive_phase_window_from_prices
#print axioms positive_phase_window_from_critical_orders
#print axioms four_window_from_prices
#print axioms four_window_from_critical_orders
end KiwiLean.R404.Triangular.ArmMenger