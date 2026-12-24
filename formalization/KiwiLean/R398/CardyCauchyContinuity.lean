import KiwiLean.R398.CardyCauchyKernel

/-! Continuity of the area potential of a bounded integrable density.
A near part has a uniformly small norm by the disk kernel estimate.
The complementary part is holomorphic near the center. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section

theorem integrable_cauchy_away {g : ℂ → ℂ} (gm : Measurable g) (gi : Integrable g)
    {z : ℂ} {a : ℝ} (ap : 0 < a) (off : ∀ w ∈ ball z a, g w=0) :
    Integrable (fun w : ℂ => (z-w)⁻¹*g w) := by
  apply Integrable.mono' (gi.norm.const_mul a⁻¹) ((measurable_const.sub measurable_id).inv.mul gm).aestronglyMeasurable
  filter_upwards with w
  by_cases hw : w ∈ ball z a
  · simp [off w hw]
  · have far : a ≤ dist w z := le_of_not_gt hw
    change ‖(z-w)⁻¹*g w‖ ≤ _
    rw [norm_mul,norm_inv,← dist_eq_norm,dist_comm z w]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ap far) (norm_nonneg _)

theorem integrable_cauchy {g : ℂ → ℂ} (gm : Measurable g) (gi : Integrable g)
    {B : ℝ} (bound : ∀ w, ‖g w‖ ≤ B) (z : ℂ) :
    Integrable (fun w : ℂ => (z-w)⁻¹*g w) := by
  let L : ℂ → ℂ := (ball z 1).indicator g
  let R : ℂ → ℂ := (ball z 1)ᶜ.indicator g
  have lg : Measurable L := gm.indicator measurableSet_ball
  have rg : Measurable R := gm.indicator measurableSet_ball.compl
  have li := (cauchyPotential_bound (z := z) (R := 1) lg zero_lt_one
    (fun w => by
      by_cases hw : w ∈ ball z 1
      · simpa only [L,indicator_of_mem hw] using bound w
      · change ‖(ball z 1).indicator g w‖ ≤ B
        rw [indicator_of_notMem hw,norm_zero]
        exact (norm_nonneg _).trans (bound w))
    (fun _ hw => indicator_of_notMem hw _)).1
  have ri := integrable_cauchy_away rg (gi.indicator measurableSet_ball.compl) zero_lt_one
    (fun w hw => show R w = 0 from indicator_of_notMem (notMem_compl_iff.mpr hw) g)
  have both := li.add ri
  have eq :
      (fun w : ℂ => (z-w)⁻¹*L w)+ (fun w : ℂ => (z-w)⁻¹*R w) =
        (fun w : ℂ => (z-w)⁻¹*g w) := by
    funext w
    change (z-w)⁻¹*L w+(z-w)⁻¹*R w = (z-w)⁻¹*g w
    by_cases hw : w ∈ ball z 1
    · have hnot : w ∉ (ball z 1)ᶜ := notMem_compl_iff.mpr hw
      simp only [L,R,indicator_of_mem hw,indicator_of_notMem hnot,mul_zero,add_zero]
    · have hyes : w ∈ (ball z 1)ᶜ := hw
      simp only [L,R,indicator_of_notMem hw,indicator_of_mem hyes,mul_zero,zero_add]
  exact eq ▸ both

theorem cauchyPotential_add {g h : ℂ → ℂ} {z : ℂ}
    (hi : Integrable (fun w : ℂ => (z-w)⁻¹*g w))
    (hj : Integrable (fun w : ℂ => (z-w)⁻¹*h w)) :
    cauchyPotential (g+h) z = cauchyPotential g z + cauchyPotential h z := by
  simp only [cauchyPotential,Pi.add_apply,mul_add]
  rw [integral_add hi hj,mul_add]

theorem cauchyPotential_continuous {g : ℂ → ℂ} (gm : Measurable g) (gi : Integrable g)
    {B : ℝ} (bound : ∀ w, ‖g w‖ ≤ B) : Continuous (cauchyPotential g) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  have Bp : 0 ≤ B := (norm_nonneg _).trans (bound z)
  let d := ε/(16*(B+1))
  have dp : 0 < d := div_pos ep (by positivity)
  let L : ℂ → ℂ := (ball z d).indicator g
  let R : ℂ → ℂ := (ball z d)ᶜ.indicator g
  have Lm : Measurable L := gm.indicator measurableSet_ball
  have Rm : Measurable R := gm.indicator measurableSet_ball.compl
  have Li : Integrable L := gi.indicator measurableSet_ball
  have Ri : Integrable R := gi.indicator measurableSet_ball.compl
  have Lb (w : ℂ) : ‖L w‖ ≤ B := by
    by_cases hw : w ∈ ball z d
    · simpa only [L,indicator_of_mem hw] using bound w
    · simpa only [L,indicator_of_notMem hw,norm_zero] using Bp
  have Rb (w : ℂ) : ‖R w‖ ≤ B := by
    by_cases hw : w ∈ (ball z d)ᶜ
    · simpa only [R,indicator_of_mem hw] using bound w
    · simpa only [R,indicator_of_notMem hw,norm_zero] using Bp
  have split (w : ℂ) : cauchyPotential g w = cauchyPotential L w + cauchyPotential R w := by
    have eq : L + R = g := by
      funext w
      change L w + R w = g w
      by_cases hw : w ∈ ball z d
      · have hnot : w ∉ (ball z d)ᶜ := notMem_compl_iff.mpr hw
        simp only [L,R,indicator_of_mem hw,indicator_of_notMem hnot,add_zero]
      · have hyes : w ∈ (ball z d)ᶜ := hw
        simp only [L,R,indicator_of_notMem hw,indicator_of_mem hyes,zero_add]
    rw [← eq, cauchyPotential_add (integrable_cauchy Lm Li Lb w) (integrable_cauchy Rm Ri Rb w)]
  have lc (w : ℂ) (hw : dist w z < d) : ‖cauchyPotential L w‖ ≤ 4*d*B := by
    have sub : ball z d ⊆ ball w (2*d) := by
      intro u hu
      have hh := dist_triangle u z w
      rw [dist_comm z w] at hh
      change dist u z < d at hu
      change dist u w < 2*d
      linarith only [hh,hu,hw]
    have key := (cauchyPotential_bound (g := L) Lm (z := w) (R := 2*d)
      (by positivity) Lb (fun u hu => indicator_of_notMem (fun hz => hu (sub hz)) g)).2
    simpa only [show (2:ℝ)*(2*d) = 4*d by ring] using key
  have off : ∀ w ∈ ball z (2*(d/2)), R w=0 := by
    intro w hw
    have hw' : w ∉ (ball z d)ᶜ := by
      rw [show 2*(d/2)=d by ring] at hw
      exact notMem_compl_iff.mpr hw
    exact indicator_of_notMem hw' g
  have RC := (cauchyPotential_differentiableAt Rm Ri (by positivity : 0 < d/2) off).continuousAt
  obtain ⟨t,tp,Rmod⟩ := Metric.continuousAt_iff.mp RC (ε/2) (by positivity)
  refine ⟨min d t,lt_min dp tp,fun w hw => ?_⟩
  have wnear : dist w z < d := hw.trans_le (min_le_left _ _)
  have close := Rmod (hw.trans_le (min_le_right _ _))
  have small : 8*d*B < ε/2 := by
    have deq : d*(16*(B+1)) = ε := by dsimp [d]; field_simp
    have lt : d*B < d*(B+1) := mul_lt_mul_of_pos_left (lt_add_one B) dp
    linarith only [deq,lt]
  rw [dist_eq_norm] at close ⊢
  rw [split w,split z,show cauchyPotential L w+cauchyPotential R w-
    (cauchyPotential L z+cauchyPotential R z) =
    (cauchyPotential L w-cauchyPotential L z)+(cauchyPotential R w-cauchyPotential R z) by ring]
  have jump := (norm_sub_le (cauchyPotential L w) (cauchyPotential L z)).trans
    (add_le_add (lc w wnear) (lc z (by simpa only [dist_self] using dp)))
  have Bnorm := (norm_add_le (cauchyPotential L w-cauchyPotential L z)
    (cauchyPotential R w-cauchyPotential R z)).trans_lt (add_lt_add_of_le_of_lt jump close)
  linarith only [Bnorm,small]

#print axioms integrable_cauchy
#print axioms cauchyPotential_continuous

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

