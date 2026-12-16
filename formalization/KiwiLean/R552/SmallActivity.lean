import KiwiLean.R552.SwitchConflict
import KiwiLean.R552.HighActivitySelection

/-!
# Small discrepancy at a larger argument controls the high-activity tests

The mean-value selection is on the actual graph. The bounds for
isolated free vertices and for unequal bounded free degrees are
the two distinct high-activity tests.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.High

variable {q d K : ℕ} {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {U z P δ D : ℝ}

lemma scaled_slope (hp : 100000000 ≤ P) (hD : 0 ≤ D) (hs : D*P^40 ≤ 1)
    (hδ : δ ≤ D / Real.log 2) {k : ℕ} (hk : k+1 ≤ 40) :
    384 * P^k * δ ≤ 1 := by
  have hp₀ : 0 < P := by linarith
  have hu : δ ≤ 2*D := by
    refine hδ.trans ((div_le_iff₀ (Real.log_pos (by norm_num))).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hD]
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ P by linarith) hk) hD
  rw [pow_succ] at hv
  linarith only [hs,hv,mul_le_mul_of_nonneg_right
    (show 768 ≤ P by linarith only [hp]) (show 0 ≤ D * P^k by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ P^k by positivity)]

lemma small_gap {g : ℝ} (hp : 100000000 ≤ P) (hU : 1 ≤ U) (hu : U ≤ P)
    (hc : (K:ℝ)+5 ≤ 2*P^3)
    (hD : 0 ≤ D) (hs : D*P^40 ≤ 1) (hδ : δ ≤ D / Real.log 2) (hδ₀ : 0 ≤ δ)
    (hg : 1/(24*U^3*((K:ℝ)+5)^4)*g ≤ δ) : g*P^9 ≤ 1 := by
  have hp₀ : 0 < P := by linarith
  have hU₀ : 0 < U := by linarith
  have hv : g ≤ δ * (24*U^3*((K:ℝ)+5)^4) := by
    apply (div_le_iff₀ (by positivity)).mp
    rwa [one_div,mul_comm,← div_eq_mul_inv] at hg
  have ht : 24*U^3*((K:ℝ)+5)^4 ≤ 24*P^3*(2*P^3)^4 := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU₀.le hu _) (by norm_num))
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
  have he := hv.trans (mul_le_mul_of_nonneg_left ht hδ₀)
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg hp₀.le 9)).trans ?_
  linarith only [scaled_slope hp hD hs hδ (show 24+1 ≤ 40 by decide)]

theorem select_small_activity (hd : 2 ≤ d) (hr : G.IsRegularOfDegree d)
    (hp : 100000000 ≤ P) (hU : 1 ≤ U) (hu : U ≤ P)
    (hz : 2*(d:ℝ)/U ≤ z) (hc : (K:ℝ)+5 ≤ 2*P^3)
    (hs : logDiscrepancy G q d z * P^40 ≤ 1) :
    ∃ x I : ℝ, 0 < x ∧ d ≤ x*P ∧ x ≤ 2*d ∧ 0 ≤ I ∧ I*P^20 ≤ 1 ∧
      logDiscrepancy G q d x ≤ logDiscrepancy G q d z ∧
      gibbsMean G x (isolatedFreeCount G) ≤ I ∧
      gibbsMean G x (boundedGapCount G (K+3)) * P^9 ≤ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : Fintype.card (Vert q (n+1)) = 2*q*(n+1) := by
    simp only [Vert,BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  have hU₀ : 0 < U := by linarith only [hU]
  have hn₀ := Nat.zero_lt_succ n
  obtain ⟨x,⟨hx₁,hx₂⟩,hδ₀,hδ⟩ := exists_highActivity_of_le G hn₀ hn hr hU₀ hz
  have hx : 0 < x := (div_pos (by positivity) hU₀).trans hx₁
  have hd' : ((n.succ:ℕ):ℝ) ≤ x*P :=
    ((div_le_iff₀ hU₀).mp hx₁.le).trans (mul_le_mul_of_nonneg_left hu hx.le)
  have hx' : x ≤ 2 * (n.succ:ℝ) := hx₂.le.trans
    ((div_le_iff₀ hU₀).mpr (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2*(n.succ:ℝ))))
  have hxz := hx₂.le.trans hz
  have hD := logDiscrepancy_nonneg G hn₀ hn hr (hx.le.trans hxz)
  have hm := logDiscrepancy_mono G hn₀ hn hr (show x ∈ Set.Ici 0 from hx.le)
    (show z ∈ Set.Ici 0 from hx.le.trans hxz) hxz
  rw [Nat.cast_succ] at hx₁ hx₂
  have hi := highActivity_isolated_le G (show 0 < n by omega) hn hr hU hx hx₁.le hx₂.le
  have hg := highActivity_boundedGap_le G (K+3) hn hr hU hx hx₁.le hx₂.le
  rw [show ((↑(K+3 : ℕ):ℝ)+2) = K+5 by push_cast; ring] at hg
  refine ⟨x,384*U^3*(x*deriv (logDiscrepancy G q (n+1)) x),hx,hd',hx',by positivity,?_,hm,hi,small_gap hp hU hu hc hD hs hδ hδ₀ hg⟩
  have hp₀ : 0 < P := by linarith only [hp]
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU₀.le hu 3) hδ₀
  linarith only [scaled_slope hp hD hs hδ (show 23+1 ≤ 40 by decide),
    mul_le_mul_of_nonneg_right hv (pow_nonneg hp₀.le 20)]

#print axioms select_small_activity
end KiwiLean.R552.High
