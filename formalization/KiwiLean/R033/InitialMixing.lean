import KiwiLean.R033.MarkedPairMass
import KiwiLean.R033.WindowMarkedMixing

/-! Initial marks on the actual coupled coefficients decorrelate from
terminal tests. The other sign may be tested in the same experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem terminalEdge_ge (h k : ℕ) : exp (terminalStart h 0) ≤ terminalEdge h k := by
  rw [← terminalEdge_low]
  unfold terminalEdge
  exact mul_le_mul_of_nonneg_right
    (monotone_nat_of_le_succ (cutDyad_next (b:=(h:ℝ)+2) (by norm_num : (0:ℝ)<2))
      (Nat.zero_le k)) (exp_pos _).le

theorem WindowHistories.initial_mixing (sg : Bool) {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {h : ℕ → ℕ} (big : Tendsto h atTop atTop)
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    (p : WindowHistories F P 0 (fun n => terminalStart (h n) 0) K g)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0)
    {k : ℕ} {S : ℕ → Set (DyadicWorld F)} (ms : ∀ᶠ n in atTop, InitialMark F k (S n))
    {T : ℕ → Set C(ℝ,ℝ)} (mt : ∀ᶠ n in atTop, MeasurableSet (T n) ∧
      T n ⊆ terminalTest (terminalStart (h n) 0) 0 (g n)) :
    let A n := terminalTest (terminalStart (h n) 0) 0 (g n)
    let M n U := markedPairMass sg F W (h n) (g n) (S n) U (T n)
    Tendsto (fun n => M n (A n ∩ laplaceDecode ⁻¹' B) -
      (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B * M n (A n)) atTop (𝓝 0) := by
  intro A M
  apply p.marked_mixing cf fp agree weak mb nb (terminalEdge_small big k)
  filter_upwards [ms,mt,big.eventually_ge_atTop 2,big.eventually_ge_atTop (firstDyadSite k)]
    with n hn tn h2 hk
  have large := hk.trans (prefixCover_large (h n))
  have kn : k ≤ prefixCover (h n) := firstDyad_strict.le_iff_le.mp large
  obtain ⟨L,R,τ,ft,dom,price⟩ :=
    markedPairMass_law sg F W ind noise kn hn h2 (p.pos n) tn.1 tn.2
  have ma : MeasurableSet (A n) := terminalTest_meas ..
  exact ⟨terminalEdge_ge ..,L,R,τ,ft,dom,price _ (ma.inter (laplaceDecode_meas mb)),price _ ma⟩

#print axioms WindowHistories.initial_mixing
end KiwiLean.R033
