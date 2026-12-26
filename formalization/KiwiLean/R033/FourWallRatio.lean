import KiwiLean.R033.ZeroProxyLimit
import KiwiLean.R033.FourWallPrice
import KiwiLean.R033.EscapeConfig

/-! The limiting ratio of the soft and zero reference probabilities
is positive and finite for each fixed softening. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem symmetric_zero_pos (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (wh : 2 ≤ h) (η : ℝ) :
    0 < (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F h 0 η) := by
  have E : escapeCoat h 0 0 = fun _ => 0 := by
    funext t
    exact zero_div _
  simpa only [symmetricFourEvent,physicalWall,escapeWall,escapeWindow,E,zero_mul]
    using escape_coat_positive F W ind noise wh 0 le_rfl

theorem four_wall_ratio_limit (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (d4 : ∀ n, 4 ≤ d n)
    {L η : ℝ} (lp : 0 ≤ L) (hp : 0 < η) (initial : InitialMarkLimits F W d L η) :
    let V := Measure.pi fun _ : Fin 3 => W
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => V.real (symmetricFourEvent F (terminalCut (d n)) L η) /
      V.real (symmetricFourEvent F (terminalCut (d n)) 0 η)) atTop (𝓝 c) := by
  intro V
  obtain ⟨c,lim⟩ := zero_ratio_limit F W ind noise big d4 lp hp initial
  obtain ⟨C,cp,pay⟩ := four_wall_price lp hp
  have pos : 0 < c := by
    refine (one_div_pos.mpr cp).trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_)
    filter_upwards [(evenQuarter_tendsto.comp big).eventually_ge_atTop 2] with n wh
    let h := terminalCut (d n)
    have zp : 0 < V.real (symmetricFourEvent F h 0 η) := symmetric_zero_pos F W ind noise wh η
    have ap : 0 < V.real (symmetricFourEvent F h L η) :=
      zp.trans_le (measureReal_mono (symmetric_zero_subset F h lp η))
    apply (div_le_div_iff₀ cp ap).mpr
    rw [one_mul,mul_comm _ C]
    exact pay F W ind noise h wh
  refine ⟨c⁻¹,inv_pos.mpr pos,?_⟩
  exact (lim.inv₀ pos.ne').congr (fun _ => inv_div ..)

#print axioms four_wall_ratio_limit
end KiwiLean.R033
