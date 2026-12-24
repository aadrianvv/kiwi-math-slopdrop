import KiwiLean.S0001.HittingSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

open scoped BigOperators Topology
namespace KiwiLean.S0001.SetSeries
noncomputable section
open HittingSeries
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Killed one-step transition operator for the discrete uniformization chain. -/
def step (P : V → V → ℝ) (B : Finset V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := if x ∈ B then 0 else ∑ z, P x z * f z
  map_add' f g := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · simp only [hx, ite_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _; ring

lemma step_apply (P : V → V → ℝ) (B : Finset V) (f : V → ℝ) (x : V) :
    step P B f x = if x ∈ B then 0 else ∑ z, P x z * f z := rfl

def alive (B : Finset V) : V → ℝ := fun x => if x ∈ B then 0 else 1

lemma step_mono (P : V → V → ℝ) (B : Finset V) (hP : ∀ x z, 0 ≤ P x z) :
    Monotone (step P B) := by
  intro f g hfg x
  by_cases hx : x ∈ B
  · simp [step_apply, hx]
  · simp only [step_apply, hx, ite_false]
    exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hfg z) (hP x z))

/-- The expected step-count hitting time of the uniformized chain is the sum
of the survival probabilities. A nonnegative first-step solution is that sum.
Here `evolve (step P B) n (alive B) x` is the probability of avoiding y
through step n, including time zero. -/
theorem survival_series_eq (P : V → V → ℝ) (B : Finset V) (h : V → ℝ) (H : ℝ)
    (hP : ∀ x z, 0 ≤ P x z) (h0 : 0 ≤ h) (hH : h ≤ H • alive B)
    (heq : h = alive B + step P B h) (x : V) :
    HasSum (fun n => evolve (step P B) n (alive B) x) (h x) := by
  let K := step P B
  let f := alive B
  let seq := fun n => evolve K n f x
  have hK : Monotone K := step_mono P B hP
  have hf : 0 ≤ f := by intro z; simp [f, alive]; split <;> norm_num
  have hseq : ∀ n, 0 ≤ seq n := by
    intro n
    have hb := evolve_mono K hK n hf
    rw [evolve_zero] at hb
    exact hb x
  have hrem : ∀ n, 0 ≤ evolve K n h x := by
    intro n
    have hb := evolve_mono K hK n h0
    rw [evolve_zero] at hb
    exact hb x
  have htel : ∀ n, (∑ i ∈ Finset.range n, seq i) + evolve K n h x = h x := by
    intro n; induction n with
    | zero => simp [evolve]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : evolve K n h = evolve K n f + evolve K (n+1) h := by
        conv_lhs => rw [show h = f + K h from heq]
        rw [evolve_add, evolve_comm]
        rfl
      have he := congrFun hn x
      simp only [Pi.add_apply] at he
      change evolve K n h x = seq n + evolve K (n+1) h x at he
      linarith
  have hbound : ∀ n, ∑ i ∈ Finset.range n, seq i ≤ h x := by
    intro n; linarith [htel n, hrem n]
  have hs : Summable seq := summable_of_sum_range_le hseq hbound
  have hseq0 : Filter.Tendsto seq Filter.atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hremBound : ∀ n, evolve K n h x ≤ H * seq n := by
    intro n
    have hb := evolve_mono K hK n hH
    rw [evolve_smul] at hb
    exact hb x
  have hrem0 : Filter.Tendsto (fun n => evolve K n h x) Filter.atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Filter.Tendsto (fun n => H * seq n) Filter.atTop (𝓝 0) by
        simpa using tendsto_const_nhds.mul hseq0)
    · exact Filter.Eventually.of_forall hrem
    · exact Filter.Eventually.of_forall hremBound
  have hsums := hs.hasSum.tendsto_sum_nat
  have htot := hsums.add hrem0
  simp only [add_zero] at htot
  have htend : Filter.Tendsto (fun n => (∑ i ∈ Finset.range n, seq i) + evolve K n h x)
      Filter.atTop (𝓝 (h x)) := by simpa only [htel] using tendsto_const_nhds
  have hvalue : (∑' n, seq n) = h x := tendsto_nhds_unique htot htend
  simpa only [← hvalue] using hs.hasSum

end
end KiwiLean.S0001.SetSeries

#print axioms KiwiLean.S0001.SetSeries.survival_series_eq
