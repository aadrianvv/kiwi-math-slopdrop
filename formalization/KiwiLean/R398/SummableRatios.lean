import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# From a comparable-scale power error to a single absolute normalizer

The exponent alone, or even a qualitative ratio limit, is not enough.
A geometric series bounds the change of logarithm on the entire tail;
completeness then supplies a finite limit with the same power error.
-/

namespace KiwiLean.R398.Arm

open Real Filter
open scoped Topology
noncomputable section

private theorem iterate {g : ℝ → ℝ} {K η R : ℝ} (kp : 0 < K) (ep : 0 < η) (rp : 0 < R)
    (step : ∀ r ≥ R, ∀ s ∈ Set.Icc r (2*r), |g r - g s| ≤ K*r^(-η)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ≥ R, ∀ s ≥ r, |g r - g s| ≤ B*r^(-η) := by
  let q := (2:ℝ)^(-η)
  have qp : 0 < q := by unfold q; positivity
  have ql : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let B := K / (1-q)
  have bp : 0 < B := div_pos kp (sub_pos.mpr ql)
  have eq : K+B*q = B := by
    have := div_mul_cancel₀ K (sub_pos.mpr ql).ne'
    change B * (1-q) = K at this
    linarith
  have kb : K ≤ B := by linarith [mul_pos bp qp]
  have base {r s : ℝ} (hr : R ≤ r) (lo : r ≤ s) (hi : s ≤ 2*r) :
      |g r - g s| ≤ B*r^(-η) :=
    (step r hr s ⟨lo,hi⟩).trans
      (mul_le_mul_of_nonneg_right kb (rpow_nonneg (rp.le.trans hr) _))
  have all (n : ℕ) {r s : ℝ} (hr : R ≤ r) (lo : r ≤ s) (hi : s ≤ 2^n*r) :
      |g r - g s| ≤ B*r^(-η) := by
    induction n generalizing r with
    | zero =>
      rw [pow_zero,one_mul] at hi
      exact base hr lo (by linarith)
    | succ n ih =>
      have rr := rp.trans_le hr
      rcases le_total s (2*r) with short|long
      · exact base hr lo short
      have far := ih (r := 2*r) (by linarith) long (by rw [pow_succ,mul_assoc] at hi;exact hi)
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) rr.le] at far
      calc
        |g r-g s| ≤ |g r-g (2*r)| + |g (2*r)-g s| := abs_sub_le _ _ _
        _ ≤ K*r^(-η)+B*(q*r^(-η)) := add_le_add (step r hr (2*r) ⟨by linarith,le_rfl⟩) far
        _ = B*r^(-η) := by rw [← mul_assoc,← add_mul,eq]
  refine ⟨B,bp,?_⟩
  intro r hr s lo
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (s/r) (by norm_num : (1:ℝ) < 2)
  exact all n hr lo ((div_lt_iff₀ (rp.trans_le hr)).mp h).le

theorem summable_steps {g : ℝ → ℝ} {K η : ℝ} (kp : 0 < K) (ep : 0 < η)
    (step : ∀ᶠ r : ℝ in atTop, ∀ s ∈ Set.Icc r (2*r), |g r - g s| ≤ K*r^(-η)) :
    ∃ L B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop, |g r-L| ≤ B*r^(-η) := by
  obtain ⟨R,Rg⟩ := eventually_atTop.mp (step.and (eventually_gt_atTop 0))
  obtain ⟨B,bp,all⟩ := iterate kp ep (Rg R le_rfl).2 fun r hr => (Rg r hr).1
  have cauchy : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    have tend : Tendsto (fun r : ℝ => B*r^(-η)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop ep).const_mul B
    obtain ⟨N,hn⟩ := eventually_atTop.mp
      ((tend.eventually (gt_mem_nhds hp)).and (eventually_ge_atTop R))
    refine ⟨N,?_⟩
    intro r hr s hs
    rw [Real.dist_eq]
    rcases le_total r s with le|le
    · exact (all r (hn r hr).2 s le).trans_lt (hn r hr).1
    · rw [abs_sub_comm];exact (all s (hn s hs).2 r le).trans_lt (hn s hs).1
  obtain ⟨L,lim⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨L,B,bp,?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  apply le_of_tendsto ((tendsto_const_nhds (x := g r)).sub lim).abs
  filter_upwards [eventually_ge_atTop r] with s hs
  exact all r hr s hs

theorem log_ratio {x y e : ℝ} (xp : 0 < x) (yp : 0 < y)
    (small : e ≤ 1/2) (h : |x/y-1| ≤ e) : |log x-log y| ≤ 2*e := by
  have zp := div_pos xp yp
  rw [← log_div xp.ne' yp.ne']
  have ⟨lo,hi⟩ := abs_le.mp h
  have ep := (abs_nonneg _).trans h
  apply abs_le.mpr
  constructor
  · have inv := log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [log_inv] at inv
    have bound : (x/y)⁻¹ ≤ 2*e+1 := (inv_le_iff_one_le_mul₀ zp).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right lo ep])
    linarith
  · linarith [log_le_sub_one_of_pos zp]

theorem exp_ratio {x L e : ℝ} (xp : 0 < x) (small : e ≤ 1) (h : |log x-L| ≤ e) :
    |x - exp L| ≤ 2*exp L*e := by
  have b := abs_exp_sub_one_le (h.trans small)
  rw [exp_sub,exp_log xp] at b
  have p := exp_pos L
  rw [show x-exp L = (x/exp L-1)*exp L by field_simp,
    abs_mul,abs_of_pos p]
  linarith [mul_le_mul_of_nonneg_right b p.le,mul_le_mul_of_nonneg_right h p.le]

end
end KiwiLean.R398.Arm
