import KiwiLean.R404.Dec23NegativeSiteAssembly
import KiwiLean.R404.Dec23CriticalOnlyFourWindow
/-! Genuine current-parameter control of the asymmetric six-arm event.
The positive direction supplies microscopic balanced prices. On the other
side, a dying two-closed bundle is a positive balanced pivot in the reflected
configuration, while independent outer gates retain ALL six original colors.
Thus no moving six-arm (or Nolin comparison) input is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem full_phase_window_of_init {M H : ℝ} (init : AnchorInitialization) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)| *Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=by
  obtain ⟨posb,C,bp,_C1,current⟩:=positive_phase_window_of_init init env
  obtain ⟨K,big,K1,base⟩:=init (max gateFactor C)
  have CK:C≤K:=(le_max_right _ _).trans big
  have large:gateFactor≤K:=(le_max_left _ _).trans big
  obtain ⟨z,zp,tri⟩:=small_rank_three_aperture K1 env
  let B:=tripleCoeff M H (annFourCost K)
  let L:=max 1 (totalSiteBudget K B)
  have Lp:0<L:=zero_lt_one.trans_le (le_max_left _ _)
  have Kp:=zero_lt_one.trans_le K1
  obtain ⟨bn,bnp,neg⟩:=simultaneous_mirror_window anchorWeight (fun Q=>(anchorWeight_pos Q).le)
    Kp Lp (lt_min bp zp) base (by
      intro Q hard p cp close earlier
      have gateSmall:WeightedLowerQueries (balancedQuery Q) p K anchorWeight:=by
        intro A low v cv vp
        have ao:A.outer≤Q.outer:=by
          by_contra! h
          exact (lower_outer_rank (balancedQuery Q) A h).not_gt low
        have sc:A.scale≤Q.scale:=Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ao) (by norm_num)
        have cap:=((mul_le_mul (sub_le_sub_right vp _) sc (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr cp.le)).trans close).trans (min_le_left _ _)
        exact (current A v cv cap).trans (mul_le_mul_of_nonneg_right CK (anchorWeight_pos A).le)
      have T:ThreePrices (balancedQuery Q) p B:=tri (balancedQuery Q) p cp.le (close.trans (min_le_right _ _)) gateSmall
      have actual:=genuine_negative_site_sum K1 cp.le earlier (reverse_local_supply K1 cp.le gateSmall T) (hard_query_wide large hard)
      apply actual.trans
      have scale0:0≤Q.scale:=Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc _≤L*(Q.scale*anchorWeight Q):=mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg scale0 (anchorWeight_pos Q).le)
           _=_:=by ring)
  refine ⟨min posb bn,K,lt_min bp bnp,K1,?_⟩
  intro Q p dose
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · rw [abs_of_nonneg (sub_nonneg.mpr cp)] at dose
    exact (current Q p cp (dose.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right CK (anchorWeight_pos Q).le)
  · let v:=unitInterval.symm p
    have cq:(critical:ℝ)≤v:=by change 1/2≤1-(p:ℝ);change (p:ℝ)≤1/2 at pc;linarith only [pc]
    have gap:(v:ℝ)-(critical:ℝ)=|(p:ℝ)-(critical:ℝ)|:=by
      rw [abs_of_nonpos (sub_nonpos.mpr pc)]
      change 1-(p:ℝ)-1/2= -((p:ℝ)-1/2)
      ring
    simpa only [v,dual_dual] using neg Q v cq (gap.symm ▸ (dose.trans (min_le_right _ _)))

theorem full_phase_window_from_prices {M H : ℝ} (prices : CriticalPrices) (env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)| *Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=
  full_phase_window_of_init prices.anchor env

theorem full_phase_window_from_critical_orders {D:ℝ→Set Site}{err M H:ℝ}
    (disks:DiskMasks D err)(orders:CriticalDiskOrders D)(env:CriticalEnvelope M H):
    ∃b K:ℝ,0<b ∧ 1≤K ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)| *Q.scale≤b→
      (siteLaw p).real Q.event≤K*anchorWeight Q:=
  full_phase_window_of_init (critical_anchor_initialization disks orders) env

#print axioms full_phase_window_from_prices
#print axioms full_phase_window_from_critical_orders
end KiwiLean.R404.Triangular.ArmMenger
