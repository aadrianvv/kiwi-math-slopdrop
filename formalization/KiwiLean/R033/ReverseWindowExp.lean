import KiwiLean.R033.WeightedExpPrice

/-! Uniform exponential moments of the whole reverse window at the outer endpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem reverse_window_exp (F : FBM.{0} (1/2)) {r : ℝ} (rp : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l s : ℝ} {K : ℕ}, l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ {f : ℝ → ℝ}, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) →
      let W := reverseWindowMeasure F K
      let A := reverseWindowEvent F l s K f
      let H := reverseWindowHeight F l s K 0
      Integrable (fun w => exp (r * H w)) W ∧ (∫ w in A, exp (r * H w) ∂W)/W.real A ≤ C := by
  let d := exp (-(log 2)/2)
  have dp : 0 < d := exp_pos _
  have small : d < 1 := exp_lt_one_iff.mpr (by linarith only [log_pos (by norm_num : (1:ℝ) < 2)])
  let B := ∑' i : ℕ, d^i
  let t := 2*r*B
  obtain ⟨C,cp,price⟩ := reverse_slab_exp F t
  obtain ⟨_,_,integ⟩ := blockHeight_exp_sq F t
  refine ⟨C,cp,?_⟩
  intro l s K wide cover f cf fp W A H
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => by
    subst K
    exact (reverseWindow_lt wide).not_ge (by simpa [reverseClock] using cover))
  let a := fun i : Fin K => reverseLevel l s (i.val+1)
  let h := fun (i : Fin K) (z : Fin K → F.Ω) => blockHeight F (a i) (z i)
  let b := ∑ i : Fin K, d^i.val
  have bp : 0 < b := Finset.sum_pos (fun i _ => pow_pos dp i.val)
    ⟨⟨0,kp⟩, Finset.mem_univ _⟩
  have bB : b ≤ B := by
    unfold b
    rw [Fin.sum_univ_eq_sum_range (fun i => d^i)]
    exact Summable.sum_le_tsum _ (fun i _ => (pow_pos dp i).le)
      (summable_geometric_of_lt_one dp.le small)
  let w := fun i : Fin K => d^i.val / b
  let g := fun i z => t * h i z
  have hm (i : Fin K) : Measurable (h i) :=
    (blockHeight_meas F _).comp (measurable_pi_apply _)
  have hi (i : Fin K) : Integrable (fun z => exp (g i z)) W := by
    have pres : MeasurePreserving (fun z : Fin K → F.Ω => z i) W F.μ :=
      measurePreserving_eval _ i
    exact pres.hasLaw.integrable_comp ((integ (show 0 < a i from reverseLevel_pos ..)).1.integrable
      (by norm_num))
  have ws : ∑ i, w i = 1 := by unfold w; rw [← Finset.sum_div]; exact div_self bp.ne'
  obtain ⟨int,cost⟩ := weighted_exp_price W A g w (fun i => div_nonneg
    (pow_nonneg dp.le _) bp.le) ws (fun i => measurable_const.mul (hm i)) hi (price wide cover cf fp)
  have le (z) : exp (r * H z) ≤ exp (∑ i, w i * g i z) := by
    rw [exp_le_exp]
    unfold H reverseWindowHeight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have id : exp (-|reverseClock s i.val - reverseClock s 0|/2) = d^i.val := by
      have l2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
      unfold d reverseClock
      rw [← exp_nat_mul]
      simp only [Nat.cast_zero,zero_mul,sub_zero,sub_right_comm s _ s,sub_self,zero_sub,
        abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) l2)]
      congr 1
      ring
    rw [reverseSlabHeight,id]
    change r * (2 * h i z * d^i.val) ≤ d^i.val / b * (2*r*B*h i z)
    calc
      _ = d^i.val / b * (2*r*b*h i z) := by field_simp
      _ ≤ _ := by
        have hn : 0 ≤ h i z := blockHeight_nonneg ..
        gcongr
  have int' : Integrable (fun z => exp (r * H z)) W := by
    refine int.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have mh : Measurable H := Finset.measurable_fun_sum _
        (fun i _ => (measurable_const.mul (hm i)).mul_const _)
      exact (measurable_const.mul mh).exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (exp_pos _).le]
      exact le z
  exact ⟨int',(div_le_div_of_nonneg_right
    (setIntegral_mono int'.integrableOn int.integrableOn le) measureReal_nonneg).trans cost⟩

#print axioms reverse_window_exp
end KiwiLean.R033
