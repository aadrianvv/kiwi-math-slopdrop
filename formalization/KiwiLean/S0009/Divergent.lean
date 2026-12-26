import KiwiLean.S0009.WitnessTrials
import KiwiLean.S0009.Condensed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Divergence test with a margin on both local time and position
that eventually beats any fixed constant on a subsequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open scoped ENNReal

variable {μ : Measure Path} [IsProbabilityMeasure μ]

lemma summable_events {A : ℕ → Set Path} {f : ℕ → ℝ} (s : Summable f)
    (b : ∀ᶠ n in atTop, μ.real (A n) ≤ f n) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, w ∉ A n := by
  have B : Summable (fun n => μ.real (A n)) := by
    refine s.of_norm_bounded_eventually_nat (b.mono fun n hn => ?_)
    rwa [norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  apply ae_eventually_notMem
  simpa only [ofReal_measureReal (measure_ne_top μ _)] using B.tsum_ofReal_ne_top

namespace Costs
variable {L U c : ℝ} (C : Costs μ L U c)
include C

omit [IsProbabilityMeasure μ] in
lemma max_hit {n : ℕ} {x : ℝ} (p : L/2 ≤ x) (q : x ≤ 2*log n) :
    μ.real (MaxHit n (x*√n)) ≤ U*price x := by
  have e (w : Path) : shift w 0 = w := funext fun _ => by simp [shift]
  simpa only [e,ofPred_mem_eq] using C.upper 0 n x p q

lemma logarithmic :
    ∀ᵐ w ∂μ, ∀ᶠ n : ℕ in atTop, w ∉ MaxHit n (log n * √n) := by
  apply summable_events (summable_log_price.mul_left U)
  filter_upwards [log_eventually L] with n l
  exact C.max_hit (by linarith [C.level]) (by linarith [C.level])

theorem divergent_robust (ind : iIndepFun coordinate μ) (tail : GaussianCost μ)
    {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i) (div : ¬ Summable (term a)) :
    ∀ᵐ w ∂μ, w ∈ Robust (fun n => a n * √n) := by
  have q : 0 < L := by linarith [C.level]
  have F := C.robust ind tail (capped_mono h L) (capped_ge a L) (capped_eventually a L)
    (cap_diverges h p div q)
  filter_upwards [F,C.logarithmic] with w hw upper
  intro k
  refine ((hw k).and_eventually upper).mono ?_
  rintro n ⟨hit,avoid⟩
  have r : min (log n) (a n) ≤ capped L a n := le_max_right _ _
  rcases le_total (log n) (a n) with e|e
  · rw [min_eq_left e] at r
    exact (avoid (hit.hit ((mul_le_mul_of_nonneg_right r (sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))))).elim
  rw [min_eq_right e] at r
  exact hit.mono (add_le_add (mul_le_mul_of_nonneg_right r (sqrt_nonneg _)) le_rfl) le_rfl

theorem divergent (ind : iIndepFun coordinate μ) (tail : GaussianCost μ)
    {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i) (div : ¬ Summable (term a)) :
    ∀ᵐ w ∂μ, ∃ᶠ n in atTop, ∀ z, Favourite w n z → a n * √n < z := by
  filter_upwards [C.divergent_robust ind tail h p div] with w hw
  refine (hw 0).mono fun n hn z hz => ?_
  simpa only [Nat.cast_zero,add_zero] using hn.all hz

end Costs
end KiwiLean.S0009
