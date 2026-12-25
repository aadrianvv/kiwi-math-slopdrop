import KiwiLean.R404.RingRoughRowStep
import KiwiLean.R404.RingScaleUniformSpare

/-! A summability theorem for mixed arms starting in interior caps on
a genuine rough domain. One constant works for every fixed refinement.
The mesh cutoff is chosen after that refinement and before the board. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
open scoped Topology

theorem rough_row_budget (rings : RingGap) {a b : ℝ} (ap : 0 < a) (ar : a < 2*π)
    (bp : 0 < b) (bs : b ≤ 1/100) :
    ∃ K : ℕ, 0 < K ∧ ∃ w : ℝ, 0 < w ∧ w < b ∧ ∀ k : ℕ, ∃ M : ℝ, ∀ {V : Set Site},
      Domain V → M ≤ radius V → ∀ (D : Pointed V) (F : Set Site),
        (∀ x ∈ F, b ≤ D.tipDist a x) →
        (∑ j ∈ range (2^k), D.capPrice a (rowPitch w k) F j) ≤ 8*(K:ℝ) := by
  obtain ⟨c,cp,spare⟩ := single_ratio_for_small_spare rings (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨u,M₀,up,quarter⟩ := small_tip_arms rings bp bs (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨w,wp,thin⟩ := positive_patch ap ar bp up cp
  obtain ⟨K,width⟩ := exists_nat_gt (20*c)
  have kp : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith only [cp,width])
  have wb : w < b := by
    have low := (min_le_left b (min a (2*π-a)))
    have upper := (thin.trans (min_le_right ..)).trans low
    nlinarith only [upper,wp,mul_nonneg (show 0 ≤ c by linarith only [cp]) wp.le]
  refine ⟨K,kp,w,wp,wb,?_⟩
  intro k
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro V _ _ D F _
    rw [pow_zero,sum_range_one]
    have big : (1:ℝ) ≤ K := by exact_mod_cast kp
    exact (show D.capPrice a (rowPitch w 0) F 0 ≤ 1 from measureReal_le_one).trans
      (by linarith only [big])
  | succ k ih =>
    obtain ⟨M₁,old⟩ := ih
    let h := rowPitch w (k+1)
    have hp : 0 < h := div_pos wp (by positivity)
    have hw : h ≤ w := pitch_le wp.le _
    have room := (patch_numerics cp wp hp hw (left_mem_Icc.mpr
      (show a ≤ a+w from le_add_of_nonneg_right wp.le)) thin).1
    obtain ⟨M₂,short⟩ := spare (2*h) (by positivity) room
    have vanish : Tendsto (fun r : ℝ => 3*(tileConstant*r^(-holder))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (3:ℝ)
    obtain ⟨M₃,fine⟩ := eventually_atTop.mp (vanish.eventually_lt_const (half_pos hp))
    refine ⟨max (max M₀ M₁) (max M₂ M₃),?_⟩
    intro V dom vm D F away
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := by simpa only [max_le_iff] using vm
    have twice : 2*2^k = (2:ℕ)^(k+1) := by rw [pow_succ,Nat.mul_comm]
    rw [← twice]
    refine D.rough_row_step dom cp wp hp hw thin (fine (radius V) h₃).le F away kp width.le
      (fun j hj => mark_in_patch wp.le a (twice ▸ hj)) (quarter dom h₀ D a).le
      (fun t => (short dom h₂ D t).le) ?_
    dsimp only [h]
    rw [pitch_twice]
    exact old dom h₁ D F away

#print axioms rough_row_budget
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
