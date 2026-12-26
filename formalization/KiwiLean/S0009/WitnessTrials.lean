import KiwiLean.S0009.WalkCosts
import KiwiLean.S0009.Trials
import KiwiLean.S0009.LevelScale

/-! The two cost estimates for moderate levels imply a divergent
integral test on every sequence of logarithmically bounded levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def testEvent (a : ℕ → ℝ) (i : ℕ) : Set Path :=
  if a i ≤ log i then Witness i (a i) else ∅

lemma testEvent_meas (a : ℕ → ℝ) (i : ℕ) : MeasurableSet (testEvent a i) := by
  unfold testEvent
  split
  · exact witness_meas _ _
  exact MeasurableSet.empty

namespace Costs
variable {μ : Measure Path} [IsProbabilityMeasure μ] {L U c : ℝ} (C : Costs μ L U c)
    (ind : iIndepFun coordinate μ) (tail : GaussianCost μ)
    {a : ℕ → ℝ} (h : Monotone a) (low : ∀ i, L ≤ a i)
    (cap : ∀ᶠ i in atTop, a i ≤ log i)
include C ind tail h low cap

lemma trials : ∃ K : ℝ, Trials μ a (testEvent a) 16 (1/32) K := by
  have p : ∀ n, 0 < a n := fun i => by linarith [C.level, low i]
  obtain ⟨B,hB⟩ := weights_bounded p cap
  let K := max (max (exp 2) (U*(8*exp 1)/c)) B
  have E : exp 2 ≤ K := le_max_of_le_left (le_max_left _ _)
  have D : U*(8*exp 1)/c ≤ K := le_max_of_le_left (le_max_right _ _)
  have kp := (exp_pos _).trans_le E
  refine ⟨K,h,p,testEvent_meas a,by norm_num,by norm_num,kp,
    fun i => le_max_of_le_right (hB i),?_,?_⟩
  · intro m n mn _
    unfold testEvent
    split_ifs with b d
    · apply (near_witness ind tail mn (C.level.trans (low m)) (h mn.le)).trans
      gcongr
    all_goals simp only [empty_inter,inter_empty,measureReal_empty];positivity
  intro m n mn far
  unfold testEvent
  split_ifs with b d
  · apply (C.farmul ind mn (low n) (h mn.le) d far).trans
    gcongr
  all_goals simp

theorem robust (div : ¬ Summable (term a)) :
    ∀ᵐ w ∂μ, w ∈ Robust (fun n => a n * √n) := by
  have p : ∀ n, 0 < a n := fun i => by linarith [C.level, low i]
  obtain ⟨K,T⟩ := C.trials ind tail h low cap
  have fail : ¬ Summable (fun i => weight i (a i) * μ.real (testEvent a i)) := by
    intro s
    apply div
    apply (s.div_const c).of_norm_bounded_eventually_nat
    filter_upwards [cap] with i hi
    rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg _ (p i).le),←weighting,
      le_div_iff₀ C.cp,mul_assoc,mul_comm (price _),testEvent,ite_eq_left hi]
    exact mul_le_mul_of_nonneg_left (C.lower i _ (low i) hi) (weight_nonneg _ _)
  apply finite_change_one coordinate_meas ind (robust_meas _) (robust_invariant _)
  apply (T.infinitely_often fail).trans_le
  apply measure_mono
  intro w hw k
  refine (Filter.Frequently.and_eventually hw
    ((witness_gap p cap).eventually (eventually_ge_atTop (k:ℝ)))).mono ?_
  rintro n ⟨hn,g⟩
  unfold testEvent at hn
  split at hn
  · exact hn.1.mono (add_le_add le_rfl g) (Nat.le_floor g)
  exact (notMem_empty _ hn).elim

end Costs
end KiwiLean.S0009
