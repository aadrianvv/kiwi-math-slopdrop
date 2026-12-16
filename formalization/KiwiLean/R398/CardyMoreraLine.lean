import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic

/-! A continuous function holomorphic away from a line is
holomorphic across that line. Subdivide literal rectangles at
the line and apply Morera. The form with a countable exceptional
set permits the finitely many interpolation vertices. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory intervalIntegral
open scoped Interval Topology NNReal
noncomputable section

private def rectBoundary (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x+c*I)) - (∫ x in a..b, f (x+d*I)) +
    I • (∫ y in c..d, f (b+y*I)) - I • ∫ y in c..d, f (a+y*I)

private def rect (a b c d : ℝ) : Set ℂ := uIcc a b ×ℂ uIcc c d

private theorem boundary_one_side {U : Set ℂ} {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    {a b c d : ℝ} (inside : rect a b c d ⊆ U) (side : 0 ≤ min c d ∨ max c d ≤ 0) :
    rectBoundary f a b c d = 0 := by
  let z : ℂ := ⟨a,c⟩
  let w : ℂ := ⟨b,d⟩
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hc.mono inside)
  intro x hx
  have hm : x ∈ rect a b c d := ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩
  have ne : x.im ≠ 0 := by
    rcases side with hs|hs
    · exact (hs.trans_lt hx.2.1).ne'
    · exact (hx.2.2.trans_le hs).ne
  exact (hd x (inside hm) ne).differentiableWithinAt

private theorem boundary_split {U : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    {a b c d : ℝ} (inside : rect a b c d ⊆ U) : rectBoundary f a b c d = 0 := by
  by_cases side : 0 ≤ min c d ∨ max c d ≤ 0
  · exact boundary_one_side hc hd inside side
  · have mn : min c d ≤ 0 := (lt_of_not_ge (fun h => side (Or.inl h))).le
    have mx : 0 ≤ max c d := (lt_of_not_ge (fun h => side (Or.inr h))).le
    have low : uIcc c 0 ⊆ uIcc c d := by
      intro y hy
      exact ⟨(le_min (min_le_left _ _) mn).trans hy.1,hy.2.trans (max_le (le_max_left _ _) mx)⟩
    have high : uIcc 0 d ⊆ uIcc c d := by
      intro y hy
      exact ⟨(le_min mn (min_le_right _ _)).trans hy.1,hy.2.trans (max_le mx (le_max_right _ _))⟩
    have side0 (e : ℝ) : 0 ≤ min e 0 ∨ max e 0 ≤ 0 := by
      rcases le_total e 0 with h|h
      · exact Or.inr (max_le h le_rfl)
      · exact Or.inl (le_min h le_rfl)
    have h₁ : rectBoundary f a b c 0 = 0 := boundary_one_side hc hd
      (fun _ hz => inside ⟨hz.1,low hz.2⟩) (side0 c)
    have h₂ : rectBoundary f a b 0 d = 0 := boundary_one_side hc hd
      (fun _ hz => inside ⟨hz.1,high hz.2⟩) (by simpa only [min_comm,max_comm] using side0 d)
    have vert (x : ℝ) (hx : x ∈ uIcc a b) :
        (∫ y in c..0, f (x+y*I)) + (∫ y in 0..d, f (x+y*I)) = ∫ y in c..d, f (x+y*I) := by
      have hh : ContinuousOn (fun y : ℝ => f (x+y*I)) (uIcc c d) := by
        apply hc.comp (by fun_prop)
        intro y hy
        exact inside (by simpa only [rect,mem_reProdIm,Complex.add_re,Complex.add_im,
          Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
          mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] using And.intro hx hy)
      exact integral_add_adjacent_intervals (hh.mono low).intervalIntegrable (hh.mono high).intervalIntegrable
    have va := vert a left_mem_uIcc
    have vb := vert b right_mem_uIcc
    unfold rectBoundary at h₁ h₂ ⊢
    rw [← va,← vb,smul_add,smul_add]
    linear_combination h₁+h₂

theorem differentiableOn_of_off_real_line {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp
  refine ⟨fun z w inc => ?_,hc⟩
  rw [eq_neg_iff_add_eq_zero,wedgeIntegral_add_wedgeIntegral_eq]
  exact boundary_split hc hd (show rect z.re w.re z.im w.im ⊆ U from inc)

theorem differentiableAt_of_off_line {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U) {z v : ℂ} (hz : z ∈ U) (vn : v ≠ 0)
    (hd : ∀ w ∈ U, ((w-z)/v).im ≠ 0 → DifferentiableAt ℂ f w) :
    DifferentiableAt ℂ f z := by
  let A : ℂ → ℂ := fun y => z+y*v
  let B : ℂ → ℂ := fun y => (y-z)/v
  let V := A ⁻¹' U
  have inv (y : ℂ) : B (A y) = y := by dsimp [A,B]; rw [add_sub_cancel_left,mul_div_cancel_right₀ _ vn]
  have ret (y : ℂ) : A (B y) = y := by dsimp [A,B]; rw [div_mul_cancel₀ _ vn,add_sub_cancel]
  have hA : Differentiable ℂ A := by dsimp [A]; fun_prop
  have vo : IsOpen V := ho.preimage hA.continuous
  have h₀ : (0:ℂ) ∈ V := by change z+0*v ∈ U; simpa only [zero_mul,add_zero] using hz
  have hsub : DifferentiableOn ℂ (f ∘ A) V := differentiableOn_of_off_real_line vo
    (hc.comp hA.continuous.continuousOn (fun _ h => h))
    (fun y hy py => ((hd (A y) hy) (show (B (A y)).im ≠ 0 by rwa [inv])).comp y (hA y))
  have bz : B z = 0 := by dsimp [B]; rw [sub_self,zero_div]
  have hB : DifferentiableAt ℂ B z := by dsimp [B]; fun_prop
  have atB : DifferentiableAt ℂ (f ∘ A) (B z) := by
    rw [bz]
    exact hsub.differentiableAt (vo.mem_nhds h₀)
  have comp : ((f ∘ A) ∘ B) = f := by funext w; simp only [Function.comp_apply,ret]
  rw [← comp]
  exact atB.comp z hB

theorem differentiableOn_of_off_lines_and_countable
    {U bad : Set ℂ} (ho : IsOpen U) (count : bad.Countable) {f : ℂ → ℂ}
    (hc : ContinuousOn f U)
    (localLine : ∀ z ∈ U ∩ badᶜ, ∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ 0 < r ∧ ball z r ⊆ U ∧
      ∀ w ∈ ball z r, ((w-z)/v).im ≠ 0 → DifferentiableAt ℂ f w) :
    DifferentiableOn ℂ f U := by
  have ok : ∀ z ∈ U ∩ badᶜ, DifferentiableAt ℂ f z := by
    intro z hz
    obtain ⟨v,r,vn,rp,sub,df⟩ := localLine z hz
    exact differentiableAt_of_off_line isOpen_ball (hc.mono sub) (mem_ball_self rp) vn df
  intro z hz
  obtain ⟨r,rp,h⟩ := Metric.isOpen_iff.mp ho z hz
  let R : ℝ≥0 := ⟨r/2,(by positivity)⟩
  have hs : closedBall z (R:ℝ) ⊆ U := (closedBall_subset_ball (show (R:ℝ) < r from half_lt_self rp)).trans h
  have hr : 0 < R := by exact_mod_cast half_pos rp
  have loc : ∀ w ∈ ball z (R:ℝ) ∩ badᶜ, DifferentiableAt ℂ f w :=
    fun w hw => ok w ⟨hs (ball_subset_closedBall hw.1),hw.2⟩
  have P := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable count (hc.mono hs) loc hr
  exact P.analyticAt.differentiableAt.differentiableWithinAt

#print axioms differentiableAt_of_off_line
#print axioms differentiableOn_of_off_lines_and_countable

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

