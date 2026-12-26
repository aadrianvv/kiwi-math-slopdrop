import KiwiLean.R033.WindowMark
import KiwiLean.R033.WindowIndices
import KiwiLean.R033.SignedLaplaceMixing

/-! A selected initial path with arbitrary auxiliary randomness has the
same asymptotic terminal test probabilities as the unmarked process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowHistories.marked_mixing (p : WindowHistories F P 0 l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0)
    {b x y : ℕ → ℝ} (small : Tendsto b atTop (𝓝 0))
    (data : ∀ᶠ n in atTop, exp (l n) ≤ b n ∧
      ∃ (L : PathLaw (windowKernel (exp (l n)) (b n)))
        (R : PathLaw (windowKernel (b n) (exp 0))) (τ : Measure C(ℝ,ℝ)),
      IsFiniteMeasure τ ∧ τ ≤ L.rowMeasure ∧
      let A := terminalTest (l n) 0 (g n)
      let W := pathSumLaw L.rowMeasure R.rowMeasure
      let V := pathSumLaw τ R.rowMeasure
      x n = V.real (A ∩ laplaceDecode ⁻¹' B) / W.real A ∧ y n = V.real A / W.real A) :
    Tendsto (fun n => x n - (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B * y n)
      atTop (𝓝 0) := by
  obtain ⟨m,big,cut⟩ := reverse_split_indices small 0
  apply p.signed_selected_mixing cf fp agree weak big mb nb
  intro r d
  filter_upwards [cut,data] with n hn h
  obtain ⟨low,L,R,τ,_,dom,hx,hy⟩ := h
  rw [hx,hy]
  exact p.mark_select n hn.1 low hn.2 L R dom (laplaceDecode_meas mb) r d

#print axioms WindowHistories.marked_mixing
end KiwiLean.R033
