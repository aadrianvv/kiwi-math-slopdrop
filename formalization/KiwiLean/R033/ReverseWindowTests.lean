import KiwiLean.R033.ReverseWindowShave
import KiwiLean.R033.ReverseWindowProfiles

/-! A single pair of thresholds controls the suffix tests at every
cut and every real lower endpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

def WindowHeightBound (F : FBM.{0} (1/2)) (C : ℝ) : Prop :=
  ∀ {l s : ℝ} {K : ℕ}, l ≤ reverseClock s 1 → reverseClock s K ≤ l →
  ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) →
  ∀ j : ℕ, l ≤ reverseClock s j →
  let H := reverseWindowHeight F l s K j
  let W := reverseWindowMeasure F K
  let A := reverseWindowEvent F l s K f
  Integrable H W ∧ (∫ w in A, H w ∂W)/W.real A ≤ C

theorem reverseWindow_tests {F : FBM.{0} (1/2)} {C ε : ℝ} (cp : 0 ≤ C)
    (bound : WindowHeightBound F C) (ep : 0 < ε) :
    ∃ j₀ D : ℝ, 0 ≤ j₀ ∧ 0 < D ∧ ∀ {l s : ℝ} {K : ℕ},
      l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) →
      ∀ (j : ℕ) (J : ℝ) (n : ℕ), j₀ ≤ J → l ≤ reverseClock s j-J-n →
      let A := reverseWindowEvent F l s K f
      let W := reverseWindowMeasure F K
      let y := fun w => ⇑(reverseWindowHistory F l s K w j)
      W.real (A ∩ (reverseTests (reverseClock s j) s J D f y n)ᶜ)/W.real A ≤ ε := by
  obtain ⟨L,lp,price⟩ := reverseWindow_shave F
  let D := 1 + 2*C/ε
  let δ := min 1 (ε/(2*(L+1)))
  have dp : 0 < D := by unfold D; positivity
  have pos : 0 < δ := by unfold δ; positivity
  have cd : C/D ≤ ε/2 := by
    apply (div_le_iff₀ dp).mpr
    unfold D
    field_simp
    linarith
  have ld : L*δ ≤ ε/2 := by
    have B := (le_div_iff₀ (by positivity : 0 < 2*(L+1))).mp
      (show δ ≤ ε/(2*(L+1)) from min_le_right _ _)
    linarith only [B,pos]
  obtain ⟨j₀,p₀,margin⟩ := reverse_shave_width dp.le pos
  refine ⟨j₀,D,p₀,dp,?_⟩
  intro l s K wide cover f cf fp j J n hj span A W y
  let c := reverseClock s j
  have jp := p₀.trans hj
  have lc : l ≤ c := by unfold c; linarith
  have cs : c ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num)).le)
  have mar : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ := by
    refine le_trans (b := (D+1)*exp (-(1/4:ℝ)*j₀)) ?_ margin
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have cost := price wide cover f cf fp c δ ⟨pos.le,min_le_left _ _⟩
  have H := bound wide cover f cf fp j lc
  let B := reverseWindowEvent F l s K (radialShave c (1/4) δ f)
  have sub : B ⊆ A := by
    intro w h t ht
    exact (h t ht).trans (sub_le_self _ (mul_nonneg pos.le (exp_pos _).le))
  apply le_trans _ (show C/D+L*δ ≤ ε by linarith only [cd,ld])
  refine reverse_conditional_test W (reverseWindowEvent_meas ..) (reverseWindowEvent_meas ..)
    sub (mul_nonneg lp pos.le) cost _ (reverseWindowHeight_nonneg F l s K j)
    H.1 H.2 dp jp n mar f y
    (fun w t => reverseWindowHistory F l s K w 0 t - y w t)
    (reverseWindow_low F l s K j) (reverseWindow_high F l s K j) ?_
  intro w hw t ht
  rw [add_sub_cancel]
  exact hw t ⟨span.trans ht.1,ht.2.trans cs⟩

#print axioms reverseWindow_tests
end KiwiLean.R033
