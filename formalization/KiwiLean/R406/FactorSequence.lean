import KiwiLean.R406.FactorPaired

/-! The paired remainder is nonvanishing up to the next root and bounded on the circle of twice that radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)

def step := G.remove.choose
theorem factor (z : ℂ) : G.f z = pair (u*G.radius) z * G.step.f z := G.remove.choose_spec z

def tail (n : ℕ) := step^[n] G
theorem tail_succ (n : ℕ) : G.tail (n+1) = (G.tail n).step :=
  Function.iterate_succ_apply' step n G

def E (n : ℕ) := (G.tail n).radius
theorem positive (n : ℕ) : 0 < G.E n := (G.tail n).pos

theorem mono : Monotone G.E := by
  apply monotone_nat_of_le_succ
  intro i
  have a : (G.tail i).f (u * G.E (i+1)) = 0 := by
    unfold E
    rw [tail_succ,(G.tail i).factor,((G.tail i).step).zero,mul_zero]
  simpa [E,G.unit,Real.norm_eq_abs,abs_of_pos ((G.tail (i+1)).pos)] using
    (G.tail i).lower _ a

theorem finite_product (n : ℕ) (z : ℂ) :
    G.f z = (∏ i ∈ Finset.range n, pair (u*G.E i) z) * (G.tail n).f z := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc, tail_succ]
    exact ih.trans (congrArg (fun t => (∏ i ∈ Finset.range n, pair (u*G.E i) z) * t)
      ((G.tail n).factor z))

theorem tail_origin (n : ℕ) : (G.tail n).f 0 = G.f 0 := by
  simpa [pair] using (G.finite_product n 0).symm

theorem tail_circle (n : ℕ) {z : ℂ} (hz : ‖z‖ = 2 * G.E n) :
    ‖(G.tail n).f z‖ ≤ ‖G.f z‖ := by
  rw [G.finite_product n z,norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [norm_prod]
  apply Finset.one_le_prod₀
  intro i hi
  have hp := G.positive i
  have h := G.mono (Finset.mem_range.mp hi).le
  have bound (w : ℂ) (hw : ‖w‖ = G.E i) : 1 ≤ ‖1-z/w‖ := by
    have bd := norm_sub_norm_le (z / w) 1
    rw [norm_sub_rev,norm_one,norm_div,hz,hw] at bd
    have : 2 ≤ 2 * G.E n / G.E i := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have e : ‖u * G.E i‖ = G.E i := by simp [G.unit,Real.norm_eq_abs,abs_of_pos hp]
  rw [pair,norm_mul]
  exact one_le_mul_of_one_le_of_one_le (bound _ e) (bound _ (by rw [norm_conj,e]))

end Paired
end Fold
end KiwiLean.R406
