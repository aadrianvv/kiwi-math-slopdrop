import KiwiLean.R033.DyadicHistoryLaw
import KiwiLean.R033.ReversePhysicalProduct

/-! The exact logarithmic widths exhaust the half line at every cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

def dyadicDepth (K j : ℕ) := (K:ℝ)*log 2 - j*log 2

theorem dyadicDepth_large {K : ℕ → ℕ} (big : Tendsto K atTop atTop) (j : ℕ) :
    Tendsto (fun n => dyadicDepth (K n) j) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop.comp big).atTop_mul_const
    (log_pos (by norm_num : (1:ℝ)<2))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually_ge_atTop (b + j*log 2)] with n hn
  exact le_sub_iff_add_le.mpr hn

theorem dyadic_observation (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (h2 : 2 ≤ h) (dy : (h:ℝ)+2 = actualStart K) (sg : Bool) {s : ℝ} {f : ℝ → ℝ}
    (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    {P : ProbabilityMeasure ReverseHistory}
    (law : MeasurePreserving (reversePhysicalHistory F h K sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F h K s f)) (P : Measure ReverseHistory))
    {m : ℕ} (mk : m ≤ K) {w : ℝ} (width : w ≤ dyadicDepth K m) :
    Nonempty (ReverseObservation F (P.map (reverseAt m)) (reverseClock s m) f (fun y t => y t) w) := by
  obtain ⟨ne,band,gp⟩ := dyadicWall_parameters dy fp
  refine physical_history_observation F W ind noise h2 _ ne band _
    (cf.comp (continuous_id.sub continuous_const)) gp K sg s f (by simp) law mk ?_
  apply Icc_subset_Icc _ le_rfl
  rw [cutClock_embedding]
  unfold dyadicDepth at width
  linarith only [width]

theorem dyadic_stationarity (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (dy : (h:ℝ)+2 = actualStart K) (sg : Bool) (s : ℝ) (f : ℝ → ℝ)
    {P : ProbabilityMeasure ReverseHistory}
    (law : MeasurePreserving (reversePhysicalHistory F h K sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F h K s f)) (P : Measure ReverseHistory))
    {m : ℕ} (mk : m ≤ K) :
    prefixUpdateKernel (reverseProposals F s m)
      (reverseAccept m (Icc (reverseClock s m-dyadicDepth K m) s) f) ∘ₘ
        (P : Measure _).map (reverseSplit m) = (P : Measure _).map (reverseSplit m) := by
  obtain ⟨σ,_,prod⟩ := reverse_physical_product F W ind noise dy sg s mk
  refine signed_history_invariant F W ind noise dy sg s _ f prod ?_
  dsimp only
  rw [show reverseClock s m-dyadicDepth K m+(cutClock K-s) = log 2 by
    unfold reverseClock dyadicDepth; rw [cutClock_embedding]; ring]
  exact law

#print axioms dyadic_stationarity
end KiwiLean.R033
