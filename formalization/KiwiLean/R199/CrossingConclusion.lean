import KiwiLean.R199.CrossingClean
import KiwiLean.R199.SignMass
import KiwiLean.R199.HallPrecision

/-!
# R199: reduction of both real-sign gaps to the terminal estimate

A near-extremal sign has bounded negative-prime mass. Remove a fixed
initial interval of primes; if the residual sign crosses, the terminal
estimate bounds its early mass. The late spectrum then bounds its
negative mean, so the discarded Euler factor cannot be far from one.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real Upper
noncomputable section

private theorem abs_large {e x : ℝ} (he : 0 ≤ e) (heu : e ≤ 1) (hx : e*x < 0) :
    x ≤ e*x := by
  have neg : x < 0 := lt_of_not_ge (fun h => hx.not_ge (mul_nonneg he h))
  exact le_mul_of_le_one_left neg.le heu

theorem Terminal.positive (H : Terminal) : LargeRealMean := by
  intro ε he
  obtain ⟨C,hc,massH⟩ := sign_mass
  obtain ⟨δ,dp,R,rp,hit⟩ := H.crossed hc he
  filter_upwards [massH,clean C rp he,no_hit] with N hN hclean bound h high
  by_contra! low
  have m := hN h (by linarith [hallD_precise,le_abs_self (h.mean N)])
  obtain ⟨k,p,e,hp,ep,eu,cost,near,parts,_,start⟩ := hclean h m
  have hs : hallD ≤ e*k.mean N := by linarith [(abs_le.mp near).2]
  rcases le_total 1 (2*mass (k.negPrimes N)) with big|small
  · have top := (hit N k (by linarith) start big).1
    have pos : 0 ≤ k.mean N := le_of_not_gt fun h =>
      (show 0 < e*k.mean N by linarith [hallD_precise]).not_ge (mul_nonpos_of_nonneg_of_nonpos ep h.le)
    linarith [mul_le_of_le_one_left pos eu]
  · linarith [(bound k small).2 p e hp ep eu cost (by linarith),hallD_precise]

private theorem residual_lower {η : ℝ} (hp : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Sign, 2 * mass (k.early N) ≤ η →
      -hallD-2*η ≤ k.mean N := by
  filter_upwards [late_upper (show 0 < η/2 by positivity),eventually_gt_atTop 0]
    with N estimate hn k m
  have up := estimate _ (k.truncated_late N)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  rw [k.mean_mul_neg hn]
  unfold alpha at up
  linarith [k.truncate_size N,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg N)]

private theorem discarded {η p e x : ℝ} (hp : 0 ≤ p) (ep : 0 ≤ e) (eu : e ≤ 1)
    (cost : e*(1+2*p) ≤ 1) (small : η ≤ 1/1000)
    (hi : e*x ≤ 3*η-hallD) (lo : -hallD-2*η ≤ x) : p ≤ 5*η := by
  have hx : x < 0 := (abs_large ep eu (by linarith [hallD_precise] : e*x < 0)).trans_lt
    (by linarith [hallD_precise])
  have t := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1+2*p)
  have f := mul_le_mul_of_nonpos_right cost hx.le
  have g : 1 ≤ 2*(hallD-3*η) := by linarith [hallD_precise]
  linarith [mul_le_mul_of_nonneg_right g hp]

theorem Terminal.early (H : Terminal) : EarlyGap := by
  intro ε he
  obtain ⟨C,hc,massH⟩ := sign_mass
  let η := min (ε/10) (1/1000)
  have ep : 0 < η := lt_min (by positivity) (by norm_num)
  have es : η ≤ 1/1000 := min_le_right _ _
  have et : η ≤ ε/10 := min_le_left _ _
  obtain ⟨ζ,zp,R,rp,hit⟩ := H.crossed hc ep
  let δ := min (ζ/3) η
  have dp : 0 < δ := lt_min (by positivity) ep
  have ds : δ ≤ η := min_le_right _ _
  have dt : δ ≤ ζ/3 := min_le_left _ _
  refine ⟨δ,dp,?_⟩
  filter_upwards [massH,clean C rp dp,no_hit,residual_lower ep,eventually_gt_atTop 0]
    with N hN hclean bound lower hn h high
  have up : h.mean N ≤ 2*δ - hallD := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    rw [h.mean_mul_neg hn]
    unfold alpha at high
    linarith
  have m := hN h (by linarith [hallD_precise,neg_le_abs (h.mean N)])
  obtain ⟨k,p,e,hp,h₀,h₁,cost,near,parts,early,start⟩ := hclean h m
  have hi : e*k.mean N ≤ 3*δ-hallD := by linarith [(abs_le.mp near).1]
  have hk := abs_large h₀ h₁ (by linarith [hallD_precise] : e*k.mean N < 0)
  rcases le_total 1 (2*mass (k.negPrimes N)) with big|small
  · have tiny := (hit N k (by linarith) start big).2 (by linarith)
    have sm := discarded hp h₀ h₁ cost es (by linarith) (lower k tiny)
    change mass (h.early N) ≤ ε
    linarith
  · linarith [(bound k small).1,hallD_precise]

theorem Terminal.gaps (H : Terminal) : EarlyGap ∧ LargeRealMean := ⟨H.early,H.positive⟩

end
end KiwiLean.R199.Crossing
