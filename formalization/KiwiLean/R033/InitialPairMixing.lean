import KiwiLean.R033.InitialPairPrice
import KiwiLean.R033.SignedLaplaceFour

/-! Initial marks on the actual coupled coefficients decorrelate from
terminal tests. The other sign may be tested in the same experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem markedPairMass_cond (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (h : ℕ) {f : ℝ → ℝ} (cf : Continuous f)
    {S : Set (DyadicWorld F)} (ms : MeasurableSet S) (B D : Set C(ℝ,ℝ)) :
    let A := terminalTest (terminalStart h 0) 0 f
    markedPairMass false F W h f S (A ∩ laplaceDecode ⁻¹' B) (A ∩ laplaceDecode ⁻¹' D) =
      (ProbabilityTheory.cond W (terminalEvent F h 0 f)).real
        (S ∩ signedTerminalPair F h ⁻¹' (B ×ˢ D)) := by
  intro A
  have me : MeasurableSet (terminalEvent F h 0 f) := by
    have ne := nonempty_Icc.mpr (log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ (h:ℝ)+2 by simp))
    exact physical_signed_meas F h _ ne (by fun_prop) (by fun_prop)
  have eq : terminalPair F h 0 ⁻¹' orientedTests false
        (A ∩ laplaceDecode ⁻¹' B) (A ∩ laplaceDecode ⁻¹' D) ∩ S =
      terminalEvent F h 0 f ∩ (S ∩ signedTerminalPair F h ⁻¹' (B ×ˢ D)) := by
    rw [terminalEvent_pair]
    ext z
    simp only [orientedTests,Bool.false_eq_true,ite_false,mem_inter_iff,mem_preimage,mem_prod,
      signedTerminalPair,signedTerminalPath,terminalPair,A]
    tauto
  rw [markedPairMass,measureReal_restrict_apply' ms,eq]
  simp only [Measure.real,cond_apply me,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

theorem WindowHistories.initial_pair_mixing {F : FBM.{0} (1/2)}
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
    {D : Set C(ℝ,ℝ)} (md : MeasurableSet D)
    (nd : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier D) = 0) :
    let V n := ProbabilityTheory.cond W (terminalEvent F (h n) 0 (g n))
    let Q : Measure C(ℝ,ℝ) := μ.map (reverseSignedAt 0)
    Tendsto (fun n => (V n).real (S n ∩ signedTerminalPair F (h n) ⁻¹' (B ×ˢ D)) -
      Q.real B * Q.real D * (V n).real (S n)) atTop (𝓝 0) := by
  intro V Q
  apply (p.initial_pair_price big W ind noise cf fp agree weak mb nb ms md nd).congr'
  filter_upwards [ms] with n hn
  have eq := markedPairMass_cond F W (h n) (p.cont n) hn.1 univ univ
  simp only [preimage_univ,inter_univ,univ_prod_univ] at eq
  rw [markedPairMass_cond F W (h n) (p.cont n) hn.1 B D,eq]

#print axioms WindowHistories.initial_pair_mixing
end KiwiLean.R033
