import KiwiLean.R033.SignedLaplacePath
import KiwiLean.R033.SignedLaplaceWindow

/-! Conditional convergence of the signed-frequency transforms on all
four edges. The unobserved auxiliary cells on the original sample
space need no extra independence hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def signedTerminalPair (F : FBM.{0} (1/2)) (h : ℕ) (z : DyadicWorld F) : TerminalPair :=
  (signedTerminalPath F h false z,signedTerminalPath F h true z)

def signedTerminalFour (F : FBM.{0} (1/2)) (h : ℕ) (z : Fin 3 → DyadicWorld F) : TerminalFour :=
  (signedTerminalPair F h (z 0),signedTerminalPair F h (z 1))

def signedFourLaw (P : ProbabilityMeasure ReverseHistory) : ProbabilityMeasure TerminalFour :=
  let Q := P.map (reverseSignedAt 0)
  (Q.prod Q).prod (Q.prod Q)

theorem signedFourLaw_preserving (P : ProbabilityMeasure ReverseHistory) :
    let d := Prod.map laplaceDecode laplaceDecode
    MeasurePreserving (Prod.map d d) (terminalFourLaw P : Measure TerminalFour)
      (signedFourLaw P : Measure TerminalFour) := by
  intro d
  have H : MeasurePreserving laplaceDecode (P.map (reverseAt 0) : Measure C(ℝ,ℝ))
      (P.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) := by
    refine ⟨laplaceDecode_meas,?_⟩
    change ((P : Measure ReverseHistory).map (reverseAt 0)).map laplaceDecode = _
    rw [Measure.map_map laplaceDecode_meas (reverseAt_continuous 0).measurable]
    rfl
  exact (H.prod H).prod (H.prod H)

theorem signed_terminal_convergence (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ → ℕ} (big : Tendsto h atTop atTop) (h2 : ∀ n, 2 ≤ h n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ (P : ℕ → ProbabilityMeasure ReverseHistory) (μ : ProbabilityMeasure ReverseHistory),
      WindowHistories F P 0 (fun n => terminalStart (h n) 0)
        (fun n => prefixCover (h n)) (terminalWall 0 L η ∘ h) ∧
      Tendsto P atTop (𝓝 μ) ∧ ReverseInvariant μ (reverseProposals F 0) 0 (reverseEndWall 0 L η) ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      (∀ n, MeasurePreserving (signedTerminalFour F (h n))
        (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (symmetricFourEvent F (h n) L η))
        (signedFourLaw (P n) : Measure TerminalFour)) ∧
      Tendsto (fun n => signedFourLaw (P n)) atTop (𝓝 (signedFourLaw μ)) := by
  obtain ⟨P,p⟩ := physical_terminal_windows F big h2 0 lp η
  obtain ⟨μ,weak,inv,small⟩ := p.convergence (reverseEndWall_cont 0 L η)
    (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually 0 L η big)
  refine ⟨P,μ,p,weak,inv,small,fun n => (signedFourLaw_preserving (P n)).comp
    (physical_terminal_four F W ind noise (h2 n) 0 L η (p.law n)),?_⟩
  have a := p.signed_weak weak 0
  have b := (ProbabilityMeasure.continuous_prod.tendsto _).comp (a.prodMk_nhds a)
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (b.prodMk_nhds b)

#print axioms signed_terminal_convergence
end KiwiLean.R033
