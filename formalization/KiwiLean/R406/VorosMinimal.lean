import KiwiLean.R406.VorosBound

/-! Split the canonical product into a polynomial and a tail with arbitrarily small total reciprocal mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Fold

theorem canonical_zero (E : ℕ → ℝ) : canonical E 0 = 1 := by simp [canonical]

theorem canonical_split {E : ℕ → ℝ} (p : ∀ i, 0 < E i)
    (s : Summable (fun i => (E i)⁻¹)) (n : ℕ) (z : ℂ) :
    canonical E z = (∏ i ∈ Finset.range n, (1-z/(E i:ℂ))) * canonical (fun i => E (i+n)) z := by
  have ys : Summable (fun i => (E (i+n))⁻¹) := (summable_nat_add_iff (f:=fun i => (E i)⁻¹) n).mpr s
  have H := canonical_prod (E:=fun i => E (i+n)) (fun i => p (i+n)) ys z
  exact ((canonical_prod p s z).unique (HasProd.prod_range_mul (f:=fun i => 1-z/(E i:ℂ)) (k:=n) H))

theorem small_tail (E : ℕ → ℝ) (ε : ℝ) (ep : 0 < ε) :
    ∃ n : ℕ, (∑' j, (E (j+n))⁻¹) < ε/2 :=
  ((tendsto_sum_nat_add (fun j => (E j)⁻¹)).eventually (gt_mem_nhds (half_pos ep))).exists

theorem canonical_minimal {E : ℕ → ℝ} (p : ∀ i, 0 < E i)
    (s : Summable (fun i => (E i)⁻¹)) : MinimalType (canonical E) := by
  intro ε ep
  obtain ⟨n,h⟩ := small_tail E ε ep
  obtain ⟨A,ap,H⟩ := prefix_bound p n _ (half_pos ep)
  let Y := fun j => E (j+n)
  have ys : Summable (fun i => (Y i)⁻¹) := (summable_nat_add_iff (f:=fun i => (E i)⁻¹) n).mpr s
  change (∑' j, (Y j)⁻¹) < ε/2 at h
  refine ⟨A,ap,fun z => ?_⟩
  have e := canonical_split p s n z
  rw [canonical_zero,norm_one,one_mul,e,norm_mul]
  change _ * ‖canonical Y z‖ ≤ _
  apply (mul_le_mul (H z) (canonical_bound (E:=Y) (fun i => p (i+n)) ys z)
    (norm_nonneg _) (exp_pos _).le).trans
  rw [←exp_add]
  apply exp_le_exp.mpr
  have b := mul_le_mul_of_nonneg_right h.le (norm_nonneg z)
  linarith only [b]

end Voros
end KiwiLean.R406
