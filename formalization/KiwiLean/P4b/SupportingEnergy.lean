import KiwiLean.P4b.LogSupport
import Mathlib.Algebra.BigOperators.Field

/-! The first-order exponential envelope has controlled covariance
energy. A translated Cauchy bound replaces differentiation of the density. -/
namespace KiwiLean.P4b.Gauss
open Real
noncomputable section

variable {ι : Type*} [Fintype ι]

def action (A : ι → ι → ℝ) (ν : ι → ℝ) (i : ι) : ℝ := ∑ j, ν j * A i j

def energy (A : ι → ι → ℝ) (ν : ι → ℝ) : ℝ := ∑ i, ν i * action A ν i

theorem energy_eq (A : ι → ι → ℝ) (ν : ι → ℝ) :
    energy A ν = ∑ i, ∑ j, ν i * ν j * A i j := by
  simp only [energy,action,Finset.mul_sum,mul_assoc]

private lemma pos_of_shift {A : ι → ι → ℝ} {p : (ι → ℝ) → ℝ}
    (hm : Monotone p) (hdiag : ∀ i, A i i = 1) (hs : ∀ i j, 0 ≤ A i j)
    (hx : ∃ x, 0 < p x)
    (htr : ∀ x ν, p x ^ 2 ≤ exp (energy A ν) * p (x - action A ν)) :
    ∀ x, 0 < p x := by
  obtain ⟨y,hy⟩ := hx
  intro x
  let v := fun i ↦ max 0 (y i - x i)
  have he : y - action A v ≤ x := by
    intro i
    change y i - (∑ j, v j * A i j) ≤ x i
    have hl := Finset.single_le_sum (f := fun j ↦ v j * A i j)
      (fun j _ ↦ mul_nonneg (le_max_left ..) (hs i j)) (Finset.mem_univ i)
    rw [hdiag,mul_one] at hl
    exact sub_le_comm.mp ((le_max_right _ _).trans hl)
  have hp := lt_of_lt_of_le (pow_pos hy 2) (htr y v)
  exact lt_of_lt_of_le (pos_of_mul_pos_right hp (exp_pos _).le) (hm he)

theorem support_energy {A : ι → ι → ℝ} {p : (ι → ℝ) → ℝ}
    (hm : Monotone p) (hdiag : ∀ i, A i i = 1) (hs : ∀ i j, 0 ≤ A i j)
    (hx : ∃ x, 0 < p x)
    (hj : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u+v = 1 → ∀ x y,
      p x ^ u * p y ^ v ≤ p (u • x + v • y))
    (htr : ∀ x ν, p x ^ 2 ≤ exp (energy A ν) * p (x - action A ν)) :
    0 < p 0 ∧ ∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧
      (∀ x, p x ≤ p 0 * exp (∑ i, ν i * x i)) ∧
      (∑ i, ∑ j, ν i * ν j * A i j) ≤ 4 * (-log (p 0)) := by
  have hp := pos_of_shift hm hdiag hs hx htr
  obtain ⟨ν,hν,hpν⟩ := log_support hp hm hj
  refine ⟨hp 0,ν,hν,hpν,?_⟩
  let w := fun i ↦ ν i / 2
  have hw (i) : action A w i = action A ν i / 2 := by
    simp only [action,w,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have he : energy A w = energy A ν / 4 := by
    simp only [energy,hw,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold w; ring
  have ha : (∑ i, ν i * (0 - action A w) i) = -(energy A ν / 2) := by
    simp only [Pi.sub_apply,Pi.zero_apply,zero_sub,hw,mul_neg,energy,Finset.sum_div,
      Finset.sum_neg_distrib,mul_div_assoc]
  have hi := (htr 0 w).trans (mul_le_mul_of_nonneg_left (hpν _) (exp_pos _).le)
  rw [ha,he] at hi
  have hl := log_le_log (pow_pos (hp 0) 2) hi
  rw [log_pow,log_mul (exp_pos _).ne' (mul_pos (hp 0) (exp_pos _)).ne',
    log_mul (hp 0).ne' (exp_pos _).ne',log_exp,log_exp,Nat.cast_ofNat] at hl
  rw [← energy_eq]
  linarith

#print axioms support_energy
end
end KiwiLean.P4b.Gauss
