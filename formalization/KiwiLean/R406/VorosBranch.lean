import KiwiLean.R406.VorosAtom

/-! Local convergence and holomorphy of a branch away from the cuts of its individual factors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


variable {E : ℕ → ℝ} (p : ∀ i, 0 < E i) (s : Summable (fun i => (E i)⁻¹))
include s

theorem cutoff (A : ℝ) : ∃ n : ℕ, ∀ j, A * (E (j+n))⁻¹ ≤ 1/2 := by
  obtain ⟨n,h⟩ := eventually_atTop.1
    ((s.mul_left A).tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  exact ⟨n,fun j => (h (j+n) (by omega)).le⟩

include p

theorem log_sum (β : ℝ) (z : ℂ) : Summable (fun i => Complex.log (atom β (E i) z)) := by
  obtain ⟨n,h⟩ := cutoff s (exp z.re)
  apply (summable_nat_add_iff n).mp
  have t := (summable_nat_add_iff n).mpr (s.mul_left (exp z.re))
  exact Summable.of_norm_bounded (t.mul_left (3/2)) fun i => atom_log β (p _) z (h i)

theorem branch_split (β : ℝ) (z : ℂ) (n : ℕ) :
    branch β E z = (∑ i ∈ Finset.range n, Complex.log (atom β (E i) z)) +
      branch β (fun j => E (j+n)) z :=
  ((log_sum p s β z).sum_add_tsum_nat_add n).symm

theorem branch_diff (β : ℝ) (z : ℂ) (h : ∀ i, atom β (E i) z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (branch β E) z := by
  let A := exp z.re + 1
  obtain ⟨n,k⟩ := cutoff s A
  let U := {w : ℂ | exp w.re < A}
  have o : IsOpen U := isOpen_lt (continuous_exp.comp Complex.continuous_re) continuous_const
  have B (j : ℕ) (w : ℂ) (hw : w ∈ U) :
      exp w.re * (E (j+n))⁻¹ ≤ A * (E (j+n))⁻¹ :=
    mul_le_mul_of_nonneg_right (show exp w.re < A from hw).le (inv_pos.mpr (p _)).le
  have D : DifferentiableOn ℂ (branch β (fun j => E (j+n))) U := by
    have t := (summable_nat_add_iff n).mpr (s.mul_left A)
    apply Complex.differentiableOn_tsum_of_summable_norm (t.mul_left (3/2)) _ o
    · intro i w hw
      exact (atom_log β (p _) w ((B i w hw).trans (k i))).trans
        (mul_le_mul_of_nonneg_left (B i w hw) (by norm_num))
    intro i w hw
    apply DifferentiableAt.differentiableWithinAt
    apply (atom_diff β _ w).clog
    rw [atom,sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [atom_norm β (p _)]
    exact ((B i w hw).trans (k i)).trans_lt (by norm_num)
  rw [show branch β E = fun w => _ from funext (fun w => branch_split p s β w n)]
  exact (DifferentiableAt.fun_sum (fun i _ => (atom_diff β _ z).clog (h i))).add
    (D.differentiableAt (o.mem_nhds (show z ∈ U from lt_add_one (exp z.re))))

end Voros
end KiwiLean.R406
