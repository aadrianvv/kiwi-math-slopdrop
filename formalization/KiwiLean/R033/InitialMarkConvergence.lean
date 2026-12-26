import KiwiLean.R033.InitialTestAgree
import KiwiLean.R033.InitialReduction
import KiwiLean.R033.InitialRefresh

/-! Uniform approximation by a single finite test and convergence of the initial conditioned laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initial_finite_approx (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    InitialApprox F W d L η := by
  intro k _ τ tp
  have ep : 0 < τ/4 := by positivity
  obtain ⟨D,δ,dp,pos,likely⟩ := forward_likely_shave F W ind noise lp η ep
  obtain ⟨B,H,bp,cheap,fresh⟩ := initial_fresh_cap F W ind noise k ep
  obtain ⟨J,jp,margin⟩ := reverse_shave_width (add_pos bp dp).le pos
  let s := cutClock k+J
  let r := δ * exp (-(1/4:ℝ)*(s-log 2)) / 2
  have ks : cutClock k ≤ s := le_add_of_nonneg_right jp
  have low : log 2 ≤ s := by
    refine le_trans ?_ ks
    rw [cutClock_embedding]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
  obtain ⟨K,loc,gap⟩ := zero_cut_exists (J:=s-log 2) dp (show 0 < r by unfold r; positivity)
  rw [show log 2+(s-log 2) = s by ring] at loc gap
  have kk := cutClock_strictMono.le_iff_le.mp (ks.trans loc)
  refine ⟨K,initialTest F K s L η r,initialTest_mark F K low L η r,?_⟩
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  have late := tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2:ℝ)
    (tendsto_natCast_atTop_atTop.comp grow))
  filter_upwards [grow.eventually_ge_atTop 2,grow.eventually_ge_atTop (firstDyadSite K),
    late.eventually_ge_atTop (2*s-log 2)] with n hn size bound
  obtain ⟨U,mu,cost,test⟩ := likely hn k
  obtain ⟨T,_,cost',test'⟩ := likely hn K
  have nz := symmetricPhysicalEvent_pos F W ind noise hn lp η
  refine (initialRefresh_union W ind k (initial_symmetric_meas ..) mu nz (T:=T) (H:=H)
    (fun z hz ht x hx ha => initialTest_agree F size kk bp dp jp pos margin L η U test hz
      (test' z ht).1 (fresh x hx) ha loc gap bound)).trans ?_
  exact (add_le_add (add_le_add (add_le_add cost cost') cheap) cost).trans (by linarith)

theorem initial_mark_limits (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    InitialMarkLimits F W d L η :=
  initial_limits_of_overlap W ind noise big lp (forward_initial_overlap F W ind noise big lp η)
    (initial_finite_approx F W ind noise big lp η)

#print axioms initial_mark_limits
end KiwiLean.R033
