import KiwiLean.R412.HostBudget

/-!
# R412: the volume row from the actual host geometry

For every nonzero summand in the sigma volume constraint, choose
one of at most 9 b s unit balls covering the open s-ball. Count
each unit ball with the load of all labels meeting it. No choice
of a consistent lift, or separation of the vertices, is needed.
-/

set_option autoImplicit false
open Finset Metric
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Interpolation
open Threshold

variable {X I E Y : Type*} [MetricSpace Y] {G : SimpleGraph X} (F : Interpolation G Y)
  {A : Family I X} {K s b : ℝ} {z : I → X}

theorem volume_rows [Fintype E] (T : Host Y E)
    (he : (Fintype.card E:ℝ) ≤ b) (hb : 1 ≤ b) (hk : 0 < K)
    (hw : F.window A (K/(100*b))) (hs : 1 ≤ s)
    (hz : ∀ i ∈ A.labels, z i ∈ A.points i) (x : X) :
    ∑ i ∈ A.labels, A.mass i * (1-F.sigma s x (z i)) ≤ 10*K*s := by
  have hb' := zero_lt_one.trans_le hb
  have hs' := zero_lt_one.trans_le hs
  obtain ⟨B,hB,hc⟩ := (T.windows (F.send x) s).some.unit_cover (by positivity)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hB
  have hbB : (B.card:ℝ) ≤ b*3*(3*s) := hB.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) (by linarith)
      (by positivity) (by positivity))
  let p := fun i y => ∃ a ∈ A.points i, dist (F.send a) y ≤ 1
  let f := fun i y => if p i y then A.mass i else 0
  have hf (i : I) (hi : i ∈ A.labels) (y : Y) : 0 ≤ f i y :=
    ite_nonneg (A.nonnegative i hi) le_rfl
  calc
    _ ≤ ∑ i ∈ A.labels, ∑ y ∈ B, f i y := by
      refine sum_le_sum fun i hi => ?_
      unfold sigma
      by_cases h : s ≤ dist (F.send x) (F.send (z i))
      · rw [scaled_one hs' h,sub_self,mul_zero]
        exact sum_nonneg fun y _ => hf i hi y
      · obtain ⟨y,hy,hd⟩ := hc (F.send (z i)) (mem_ball.mpr (by
          rw [dist_comm]; exact lt_of_not_ge h))
        refine le_trans ?_ (single_le_sum (f := f i) (fun u _ => hf i hi u) hy)
        have hp : p i y := ⟨z i,hz i hi,hd⟩
        simp only [f,ite_eq_left hp]
        exact mul_le_of_le_one_right (A.nonnegative i hi)
          (sub_le_self _ (scaled_nonneg hs' dist_nonneg))
    _ ≤ ∑ _y ∈ B, K/(100*b) := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      simpa only [sum_filter,p,f] using hw y
    _ = (B.card:ℝ) * (K/(100*b)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ b*3*(3*s)*(K/(100*b)) := mul_le_mul_of_nonneg_right hbB (by positivity)
    _ = 9/100*K*s := by field_simp; ring
    _ ≤ 10*K*s := by linarith [mul_pos hk hs']

end KiwiLean.R412.Adaptive.Interpolation
