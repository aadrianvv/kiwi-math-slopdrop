import KiwiLean.S0009.Divergent
import KiwiLean.S0009.BlockHit

/-! The matching convergence direction for all ties, using the
window bound and Cauchy condensation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Costs
variable {μ : Measure Path} [IsProbabilityMeasure μ] {L U c : ℝ} (C : Costs μ L U c)
include C

lemma block {N : ℕ} (p : 0 < N) {x : ℝ} (b : L ≤ x) (t : x ≤ log N) :
    μ.real (BlockHit N x) ≤ 2*(U*(8*exp 1))*mass x := by
  have B : 2 ≤ x := by linarith [C.level]
  have xp : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N / x^2 by positivity)
  apply (blockHit_bound B N).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Ico N (3*N), U*((8*exp 1)*price x) := by
      apply Finset.sum_le_sum
      intro m hm
      have l : log N ≤ log m := log_levels (Finset.mem_Ico.mp hm).1
      apply (C.max_hit (by linarith [shift_half B])
        (by linarith [one_div_pos.mpr xp])).trans
      exact mul_le_mul_of_nonneg_left (price_shift B) C.up.le
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,show 3*N-N=2*N by omega,nsmul_eq_mul,Nat.cast_mul,
        Nat.cast_ofNat,price,mass]
      field_simp

theorem convergent {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i)
    (s : Summable (term a)) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, ∀ z, Favourite w n z → (z:ℝ) < a n * √n := by
  let x (k : ℕ) := min (log (↑(2^k:ℕ))) (a (2^k))
  have A : ∀ᵐ w ∂μ, ∀ᶠ k : ℕ in atTop, w ∉ BlockHit (2^k) (x k) := by
    apply summable_events ((summable_dyadic h p s).mul_left (2*(U*(8*exp 1))))
    have T := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
    filter_upwards [T.eventually (log_eventually L),
      ((level_big h p s).comp T).eventually (eventually_ge_atTop L)] with k b t
    exact C.block (by positivity) (le_min b t) (min_le_left _ _)
  filter_upwards [A] with w hw
  obtain ⟨K,q⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop (2^K),eventually_gt_atTop 0] with n hn pn
  let k := Nat.log 2 n
  have u : 2^k ≤ n := Nat.pow_log_le_self _ pn.ne'
  have v : n < 2*(2^k) := by
    simpa only [k,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) n
  intro z hz
  by_contra! e
  apply q k (Nat.le_log_of_pow_le (by decide) hn)
  exact ⟨n,u,v,n,le_rfl,z,(mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (h u)) (sqrt_nonneg _)).trans e,hz⟩

end Costs
end KiwiLean.S0009
