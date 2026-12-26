import KiwiLean.R033.FourOriginAtom
import KiwiLean.R033.OriginDecision
import KiwiLean.R033.FourAnnulusDecision

/-! Localize the sign tested at zero, including any exact atom.
One radius works for both ends along the whole tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_origin_decision (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {r ε : ℝ} (rp : 0 < r) (ep : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ r ∧ ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let u := orderedDegree F (d n) rev
      V.real {z | ¬ (u z ∈ smallNegative (d n+1) {x | |x| ≤ a} ↔ u z 0 < 0)} < ε := by
  obtain ⟨C,cp,tail⟩ := four_compact_tail F ν H m2 W raw ind noise big lp η
  have half : 0 < ε/2 := by positivity
  obtain ⟨δ,dp,tiny⟩ := four_origin_atom F ν W raw ind noise big lp η half
  have cont : ContinuousAt (fun a : ℝ => C*a^1/(1-a)/δ) 0 := by fun_prop (disch := norm_num)
  have lim : Tendsto (fun a : ℝ => C*a^1/(1-a)/δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using cont.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have pick : ∀ᶠ a : ℝ in 𝓝[>] 0,
      C*a^1/(1-a)/δ < ε/2 ∧ 0 < a ∧ a ≤ r ∧ a < 1 := by
    filter_upwards [lim.eventually_lt_const half,self_mem_nhdsWithin,
      (eventually_lt_nhds rp).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with a h ha hr h1
    exact ⟨h,ha,hr.le,h1⟩
  obtain ⟨a,small,ap,ar,a1⟩ := pick.exists
  refine ⟨a,ap,ar,?_⟩
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  filter_upwards [grow.eventually_ge_atTop 1,tiny,tail ap.le a1 1 dp] with n nh tn bn
  intro rev V u
  let : IsFiniteMeasure V := terminal_finite F W L η (d n)
  let Z := orderedReplica F rev
  let B := {z | δ ≤ compactRemainder (u z) 1 (d n+1) a}
  let E := {z | -ordinaryPhysicalStream F (Z z) 0 ∈ Ioc 0 δ}
  have sub : {z | ¬ (u z ∈ smallNegative (d n+1) {x | |x| ≤ a} ↔ u z 0 < 0)} ⊆ B ∪ E := by
    intro z hz
    simp only [mem_ofPred_eq,reflected_small_test] at hz
    have changed : ¬ ((∀ x : ℝ, |x| ≤ a →
        0 < (kac (d n+1) (fun j => -u z j)).eval x) ↔ 0 < -u z 0) := by
      simpa only [neg_pos] using hz
    rcases origin_only_exception _ _ ap.le dp changed with b|b
    · left
      simpa only [B,mem_ofPred_eq,compactRemainder,abs_neg] using b
    · right
      have eq : u z 0 = ordinaryPhysicalStream F (Z z) 0 :=
        congrFun (orderedDegree_prefix (n:=d n) (m:=1) z nh rev) (0:Fin 1)
      change -ordinaryPhysicalStream F (Z z) 0 ∈ Ioc 0 δ
      rw [←eq]
      exact b
  have dropped : V.real B < ε/2 := (bn rev).trans_lt small
  have tight : V.real E < ε/2 := tn rev
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans_lt
    ((add_lt_add dropped tight).trans_le (by linarith))

#print axioms four_origin_decision
end KiwiLean.R033
