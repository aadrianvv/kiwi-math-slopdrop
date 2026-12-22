import KiwiLean.S0001.SetUniformization
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators Topology NNReal Nat
namespace KiwiLean.S0001.PoissonBlock
open HittingSeries (evolve evolve_add evolve_zero evolve_mono evolve_smul evolve_comm)
open SetSeries
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def weight (r : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-r) * r ^ n / n !

lemma weight_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ weight r n := by unfold weight; positivity

lemma weight_hasSum (r : ℝ≥0) : HasSum (weight r) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left (Real.exp (-r)) using 1
  · funext n; unfold weight; ring
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

lemma weight_mean (r : ℝ≥0) : HasSum (fun n : ℕ => (n : ℝ) * weight r n) r := by
  have hs := (weight_hasSum r).mul_left (r : ℝ)
  have he : ∀ n : ℕ, ((n+1 : ℕ) : ℝ) * weight r (n+1) = (r : ℝ) * weight r n := by
    intro n
    unfold weight
    push_cast
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1,h2]
  have hshift : HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * weight r (n+1)) r := by
    simpa only [he, mul_one] using hs
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

/-- Killed survival is at most one for every step of a stochastic matrix. -/
lemma evolve_alive_le_one (P : V → V → ℝ) (B : Finset V)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) (n : ℕ) :
    ∀ x, evolve (step P B) n (alive B) x ≤ 1 := by
  induction n with
  | zero => intro x; simp [evolve, alive]; split <;> norm_num
  | succ n ih =>
    intro x; by_cases hx : x ∈ B
    · simp [evolve, step_apply, hx]
    · simp only [evolve, step_apply, hx, ite_false]
      calc
        _ ≤ ∑ z, P x z * 1 := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z) (hp x z))
        _ = 1 := by simp [hs x]

/-- A nonnegative first-step solution satisfies the exact finite horizon
recurrence. This version bounds the spent time by n, without replacing the
killed-chain remainder by a non-killed transition. -/
lemma block_discrete (P : V → V → ℝ) (B : Finset V) (h : V → ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (heq : h = alive B + step P B h) :
    ∀ (n : ℕ) (x : V), h x ≤ (n : ℝ) + evolve (step P B) n h x := by
  intro n x
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    have hn : evolve (step P B) n h = evolve (step P B) n (alive B) + evolve (step P B) (n+1) h := by
      conv_lhs => rw [heq]
      rw [evolve_add, evolve_comm]
      rfl
    have he := congrFun hn x
    simp only [Pi.add_apply] at he
    push_cast
    linarith [evolve_alive_le_one P B hp hs n x]

/-- Poissonizing the block inequality gives the continuous-time inequality
with elapsed time `lam` measured in expected uniformization jumps. The actual
killed remainder is the Poisson mixture of finite killed transition vectors. -/
theorem block_poisson (P : V → V → ℝ) (B : Finset V) (h : V → ℝ) (H : ℝ)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1)
    (hH : h ≤ H • alive B)
    (heq : h = alive B + step P B h) (lam : ℝ≥0) (x : V) :
    h x ≤ lam + H * (∑' n, weight lam n * evolve (step P B) n (alive B) x) := by
  let K := step P B
  let f := alive B
  have hK := step_mono P B hp
  have hf : 0 ≤ f := by intro z; simp [f, alive]; split <;> norm_num
  have hs0 (n : ℕ) : 0 ≤ evolve K n f x := by
    have hle := evolve_mono K hK n hf
    rw [evolve_zero] at hle
    exact hle x
  have hs1 (n : ℕ) : evolve K n f x ≤ 1 := evolve_alive_le_one P B hp hs n x
  have hrem (n : ℕ) : evolve K n h x ≤ H * evolve K n f x := by
    have hb := evolve_mono K hK n hH
    rw [evolve_smul] at hb
    exact hb x
  have hineq (n : ℕ) : weight lam n * h x ≤ (n : ℝ) * weight lam n +
      H * (weight lam n * evolve K n f x) := by
    have hb := block_discrete P B h hp hs heq n x
    have hh1 : h x ≤ (n : ℝ) + H * evolve K n f x := by linarith [hb, hrem n]
    have hh := mul_le_mul_of_nonneg_left hh1 (weight_nonneg lam n)
    nlinarith only [hh]
  have hmix : Summable (fun n => weight lam n * evolve K n f x) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg lam n) (hs0 n))
      (fun n => ?_) (weight_hasSum lam).summable
    simpa using mul_le_mul_of_nonneg_left (hs1 n) (weight_nonneg lam n)
  have hleft := (weight_hasSum lam).mul_right (h x)
  have hright := (weight_mean lam).add (hmix.hasSum.mul_left H)
  have hout := hleft.summable.tsum_le_tsum hineq hright.summable
  rw [hleft.tsum_eq, hright.tsum_eq] at hout
  simpa only [one_mul] using hout

end
end KiwiLean.S0001.PoissonBlock

#print axioms KiwiLean.S0001.PoissonBlock.block_poisson
