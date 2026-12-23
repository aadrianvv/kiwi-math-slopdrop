import KiwiLean.S0002.FourierPairing

/-! S0002: the finite analytic quadratic, not merely its coefficient algebra.

For actual real trigonometric polynomials, form the integral appearing
in the manuscript's second variation. The tangential input uses even
frequencies, and the normal input and variation use odd frequencies.
This module proves that the actual integral is π times `Jacobi.energy`
using differentiation, translation and orthogonality of those functions,
and obtains its exact attained minimum among these finite profiles.
The perturbative Finsler length expansion and passage to every possible
smooth minimizing curve are distinct, not verified here. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0002.Jacobi
open Real BigOperators MeasureTheory

private theorem expansion_sub (S : Finset ℕ) (a b : ℕ → Amplitude) (t : ℝ) :
    expansion S a t - expansion S b t = expansion S (fun m => sub (a m) (b m)) t := by
  unfold expansion
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold harmonic sub
  simp only
  ring

private theorem expansion_add (S : Finset ℕ) (a b : ℕ → Amplitude) (t : ℝ) :
    expansion S a t + expansion S b t = expansion S (fun m => add (a m) (b m)) t := by
  unfold expansion
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold harmonic add
  simp only
  ring

private theorem expansion_shift (S : Finset ℕ) (a : ℕ → Amplitude) (t : ℝ) :
    expansion S a (t+π/2) = expansion S (fun m => rotate m (a m)) t := by
  unfold expansion
  simp_rw [harmonic_shift]

private theorem expansion_derivative (S : Finset ℕ) (a : ℕ → Amplitude) (t : ℝ) :
    deriv (expansion S a) t = expansion S (fun m => derivative m (a m)) t :=
  (HasDerivAt.fun_sum fun m (_ : m ∈ S) => harmonic_derivative m (a m) t).deriv

private theorem expansion_shift_derivative (S : Finset ℕ) (a : ℕ → Amplitude) (t : ℝ) :
    deriv (fun s => expansion S a (s+π/2)) t = expansion S (fun m => derivative m (rotate m (a m))) t := by
  rw [funext (expansion_shift S a),expansion_derivative]

private theorem expansion_force (S : Finset ℕ) (a : ℕ → Amplitude) (t : ℝ) :
    expansion S a t + deriv (fun s => expansion S a (s+π/2)) t =
      expansion S (fun m => force m (a m)) t := by
  rw [expansion_shift_derivative,expansion_add]
  rfl

private theorem dot_self (a : Amplitude) : dot a a = normSq a := by
  unfold dot normSq
  ring

private theorem derivative_norm (m : ℕ) (a : Amplitude) :
    normSq (derivative m a) = (m:ℝ)^2*normSq a := by
  unfold normSq derivative
  simp only
  ring

/-- The actual tangential quadratic Q(F), integrated on the full period. -/
def tangential (E : Finset ℕ) (F : ℕ → Amplitude) : ℝ :=
  (∫ t in (0:ℝ)..2*π, (expansion E F t - expansion E F (t+π/2)) *
    (expansion E F t - expansion E F (t+π/2)))/2 +
  (∫ t in (0:ℝ)..2*π, deriv (expansion E F) t * deriv (expansion E F) t)/2 +
  (∫ t in (0:ℝ)..2*π, deriv (expansion E F) t * deriv (fun s => expansion E F (s+π/2)) t)

/-- The actual integrated normal quadratic in (1). -/
def normal (O : Finset ℕ) (A η : ℕ → Amplitude) : ℝ :=
  (∫ t in (0:ℝ)..2*π, deriv (expansion O η) t * deriv (expansion O η) t)/2 -
  (∫ t in (0:ℝ)..2*π, expansion O η t * expansion O η t)/2 +
  (∫ t in (0:ℝ)..2*π, (expansion O A t+deriv (fun s => expansion O A (s+π/2)) t) * expansion O η t)

theorem tangential_exact (E : Finset ℕ) (hE : ∀ m ∈ E, 0 < m) (F : ℕ → Amplitude) :
    tangential E F = π * ∑ m ∈ E, evenEnergy m (F m) := by
  unfold tangential
  simp_rw [expansion_shift_derivative,expansion_shift,expansion_sub,expansion_derivative]
  rw [expansion_pairing E hE,expansion_pairing E hE,expansion_pairing E hE]
  simp only [dot_self,evenEnergy,Finset.sum_add_distrib,← Finset.sum_div]
  ring

theorem normal_exact (O : Finset ℕ) (hO : ∀ m ∈ O, 0 < m) (A η : ℕ → Amplitude) :
    normal O A η = π * ∑ m ∈ O, oddEnergy m (A m) (η m) := by
  unfold normal
  simp_rw [expansion_force,expansion_derivative]
  rw [expansion_pairing O hO,expansion_pairing O hO,expansion_pairing O hO]
  have hh (m : ℕ) : oddEnergy m (A m) (η m) =
      normSq (derivative m (η m))/2 - normSq (η m)/2 + dot (force m (A m)) (η m) := by
    rw [derivative_norm,oddEnergy,kinetic]
    ring
  simp only [dot_self,hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  ring

/-- The two integrals with disjoint appropriate parity frequencies. -/
def functional (S : Finset ℕ) (F A η : ℕ → Amplitude) : ℝ :=
  tangential (S.filter fun m => m%2=0) F + normal (S.filter fun m => m%2≠0) A η

theorem functional_exact (S : Finset ℕ) (hS : ∀ m ∈ S, 3 ≤ m) (F A η : ℕ → Amplitude) :
    functional S F A η = π * energy S F A η := by
  unfold functional
  rw [tangential_exact _ (fun m hm => by have := hS m (Finset.mem_filter.mp hm).1; omega),
    normal_exact _ (fun m hm => by have := hS m (Finset.mem_filter.mp hm).1; omega),← mul_add]
  congr 1
  unfold energy
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m => m%2=0)]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro m hm
  · rw [ite_eq_left (Finset.mem_filter.mp hm).2]
  · rw [ite_eq_right (Finset.mem_filter.mp hm).2]

/-- Genuine analytic minimum among these finite real harmonic profiles. -/
theorem functional_minimum (S : Finset ℕ) (hS : ∀ m ∈ S, 3 ≤ m) (F A : ℕ → Amplitude) :
    (∀ η, π * reduced S F A ≤ functional S F A η) ∧
      functional S F A (fun m => optimumMode m (A m)) = π * reduced S F A := by
  have h := reduced_minimum S hS F A
  constructor
  · intro η
    rw [functional_exact S hS]
    exact mul_le_mul_of_nonneg_left (h.1 η) pi_pos.le
  · rw [functional_exact S hS,h.2]

#print axioms tangential_exact
#print axioms normal_exact
#print axioms functional_minimum
end KiwiLean.S0002.Jacobi
end
