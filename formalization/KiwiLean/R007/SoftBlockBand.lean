import KiwiLean.R007.CausalRealization
import KiwiLean.P4a.IsonormalBand
import KiwiLean.P4a.WindowGrid
/-! An actual barrier can be varied on any unit time block at cost O(epsilon)
in unconditional probability. The control direction is the first state
coordinate at the start; its covariance with every cut on the block is at
least exp(-1/2), uniformly in the block position and original barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace symmDiff

def causalBlock {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (s : ℝ) (b : ℚ → ℝ) : Set Ω :=
  {ω | ∀ q : ℚ, J ((hidden 0).load (s+grid 1 q)) ω ≤ b q}

theorem causal_block_band {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (s : ℝ) (b : ℚ → ℝ)
    {l r : ℝ} (h : l ≤ r) :
    P.real (causalBlock J s (fun q => b q + r) \ causalBlock J s (fun q => b q + l)) ≤
      (r-l) / exp (-1/2) := by
  apply level_band law (fun q : ℚ => (hidden 0).load (s+grid 1 q)) (b:=(hidden 0).load s)
      _ (exp_pos _) _ b h
  · simpa only [sub_self,covariance,abs_zero,neg_zero,zero_div,add_zero,exp_zero,mul_one] using hidden_position s s
  intro q
  rw [real_inner_comm,hidden_position,add_sub_cancel_left]
  let x := grid 1 q
  have H := grid_mem (by norm_num : (0:ℝ) ≤ 1) q
  change _ ≤ (1+|x|/2)*exp (-|x|/2)
  rw [abs_of_nonneg H.1]
  have C : exp (-1/2) ≤ exp (-x/2) := exp_le_exp.mpr (by linarith [H.2])
  exact C.trans (le_mul_of_one_le_left (exp_pos _).le (by linarith [H.1] : 1 ≤ 1+x/2))

theorem causal_block_disagreement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (s : ℝ) (b f : ℚ → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hb : ∀ q, |b q-f q| ≤ u) :
    P.real (causalBlock J s b ∆ causalBlock J s f) ≤ (2*u)/exp (-1/2) := by
  letI := (law 0).hasGaussianLaw.isProbabilityMeasure
  refine (measureReal_mono (t:=causalBlock J s (fun q => f q+u) \ causalBlock J s (fun q => f q+(-u))) ?_).trans ?_
  · rintro w (h|h)
    · refine ⟨fun q => (h.1 q).trans (by linarith [(abs_le.mp (hb q)).2]),?_⟩
      intro low; exact h.2 (fun q => (low q).trans (by linarith))
    · refine ⟨fun q => (h.1 q).trans (by linarith),?_⟩
      intro low; exact h.2 (fun q => (low q).trans (by linarith [(abs_le.mp (hb q)).1]))
  · simpa only [sub_neg_eq_add,← two_mul] using causal_block_band law s f (l := -u) (r := u) (neg_le_self hu)

#print axioms causal_block_band
#print axioms causal_block_disagreement
end KiwiLean.R007.Gaussian
