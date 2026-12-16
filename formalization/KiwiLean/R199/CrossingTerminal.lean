import KiwiLean.R199.CrossingSetup
import KiwiLean.R199.CrossingBeyond
import KiwiLean.R199.CrossingConclusion

/-!
# R199: propagation from interval bounds to the terminal estimate

A near-extremal absolute value cannot occur before c, or with a
large initial deficit. The sharp interval comparison then forces
the low mass to be small, and a separate late-spectrum deficit
rules out every endpoint beyond 3a. Up to 3a a positive terminal
value is excluded directly by the two-term sieve polynomial.
-/

namespace KiwiLean.R199.Crossing

open Real Filter MeasureTheory
noncomputable section

theorem terminal_of_estimates
    (coarse : ∀ {h : Sign} {y e : ℝ}, Sample h y e → 3/10 ≤ tau (marks h y) y →
      (∫ t in 0..c, mag h y t) ≤ c*hallD-1/10000+10*e)
    (fine : ∀ {h : Sign} {y e : ℝ}, Sample h y e → tau (marks h y) y ≤ 3/10 →
      (∫ t in 0..b, mag h y t) ≤ b*hallD-(tau (marks h y) y)^2/1000+100*e)
    (part : ∀ {h : Sign} {y e v : ℝ}, Sample h y e → tau (marks h y) y ≤ 3/10 →
      c ≤ v → v ≤ b → mag h y v*v ≤ (∫ t in 0..v, mag h y t) + e →
      mag h y v*b ≤ b*hallD-(tau (marks h y) y)^2/1000+100*e) :
    Terminal := by
  intro C _ ε he
  obtain ⟨η,hη,R,rp,last⟩ := beyond
  let m := min ε η
  have mp : 0 < m := lt_min he hη
  let e := min (min (1/1000000) (η/105)) (m^2/104000)
  have ep : 0 < e := by unfold e; positivity
  have es : e ≤ 1/1000000 := (min_le_left _ _).trans (min_le_left _ _)
  have eu : e ≤ η/105 := (min_le_left _ _).trans (min_le_right _ _)
  have em : e ≤ m^2/104000 := min_le_right _ _
  obtain ⟨R',rp',setup⟩ := sample_exists ep (by linarith)
  refine ⟨e,ep,max R R',rp.trans (le_max_left _ _),?_⟩
  have small := (tendsto_log_atTop.const_div_atTop (32*exp (4*C))).eventually (ge_mem_nhds ep)
  filter_upwards [last,setup,small] with y late H err h v hv massH start hit
  have s := H h (fun p hp => (le_max_right R _).trans (start p hp)) hit
  have run (u : ℝ) (hu : 0 < u) (le : u ≤ v) :
      mag h y v * u ≤ (∫ t in 0..u, mag h y t) + e :=
    (h.running_bound s.hy hu le massH).trans (add_le_add le_rfl err)
  have critical (close : hallD-e ≤ mag h y v) :
      tau (marks h y) y ≤ ε ∧ v ≤ 3*a := by
    have cv : c ≤ v := by
      by_contra! hsmall
      linarith [s.mag_early hv hsmall.le,hallD_precise]
    have cp : 0 < c := by unfold c; norm_num
    have sm : tau (marks h y) y ≤ 3/10 := by
      by_contra! high
      have lo := mul_le_mul_of_nonneg_right close cp.le
      have h₁ := run c cp cv
      have h₂ := coarse s high.le
      unfold c at lo h₁ h₂
      linarith
    have sharp : mag h y v*b ≤ b*hallD-(tau (marks h y) y)^2/1000+101*e := by
      rcases le_total v b with lo|hi
      · linarith [part s sm cv lo (run v (cp.trans_le cv) le_rfl)]
      · linarith [fine s sm,run b b_pos hi]
    have tiny : tau (marks h y) y ≤ m := by
      have sq : (tau (marks h y) y)^2 ≤ m^2 := by
        linarith [mul_le_mul_of_nonneg_right close b_pos.le,
          mul_le_mul_of_nonneg_right b_two.le ep.le]
      exact le_of_sq_le_sq sq mp.le
    refine ⟨tiny.trans (min_le_left _ _),?_⟩
    by_contra! large
    have endBound : (∫ t in b..3*a, mag h y t) ≤ (3*a-b)*hallD-η :=
      late h (fun p hp => (le_max_left _ R').trans (start p hp)) hit (tiny.trans (min_le_right _ _))
    have ap := b_pos.trans b_three_a
    have m₁ := mag_int s.hy h (le_refl 0) b_pos.le
    have m₂ := mag_int s.hy h b_pos.le ap.le
    have h₃ := run (3*a) ap large.le
    rw [← intervalIntegral.integral_add_adjacent_intervals m₁ m₂] at h₃
    linarith [fine s sm,sq_nonneg (tau (marks h y) y),
      mul_le_mul_of_nonneg_right close ap.le,mul_le_mul_of_nonneg_right three_a_two.le ep.le]
  constructor
  · by_contra! high
    have near : hallD-e ≤ mag h y v := high.le.trans (le_abs_self _)
    linarith [s.upper_guard hv ((critical near).2.trans three_a_two.le),hallD_precise]
  · intro close
    apply critical
    unfold mag
    linarith [neg_le_abs (h.avg (scale y v))]

end
end KiwiLean.R199.Crossing
