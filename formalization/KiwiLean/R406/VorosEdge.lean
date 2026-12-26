import KiwiLean.R406.VorosBottom
import KiwiLean.R406.VorosBracket

/-! One-sided phase estimates give a uniform bound near every point of the upper edge, even above a root. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

variable {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
include s


theorem lower_est {w : ℂ} (e : w.im = α) {m : ℕ} (a : ∀ i < m, E i < exp w.re)
    (b : -4*π/5 < (m:ℝ)*π - total (2*α) E (exp w.re)) :
    ∀ᶠ z in 𝓝[strip α] w, -4*π/5 < (pair E z).im := by
  have H : Tendsto (fun z => ∑ i ∈ Finset.range m, (Complex.log (atom (-α) (E i) z)).im)
      (𝓝[strip α] w) (𝓝 (∑ _i ∈ Finset.range m, π)) := by
    exact tendsto_finsetSum _ fun i hi => bottom_ge e (s.pos i) (a i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  have C := ((upper_lim s e).mono_left (nhdsWithin_le_nhds (s:=strip α))).add H
  filter_upwards [self_mem_nhdsWithin,C.eventually (lt_mem_nhds (by linarith :
    -4*π/5 < -total (2*α) E (exp w.re) + (m:ℝ)*π))] with z h B
  rw [pair,Complex.add_im,branch_split s.pos s.sum (-α) z m,Complex.add_im,Complex.im_sum,←add_assoc]
  apply lt_of_lt_of_le B
  apply le_add_of_nonneg_right
  have L := Complex.hasSum_im (log_sum (E:=fun j => E (j+m)) (fun j => s.pos (j+m))
    ((summable_nat_add_iff m).mpr s.sum) (-α) z).hasSum
  exact L.nonneg fun i => by
    rw [Complex.log_im]
    exact Complex.arg_nonneg_iff.mpr (atom_bottom (s.pos _) h).le

theorem upper_est {w : ℂ} (e : w.im = α) {n : ℕ} (a : ∀ j, exp w.re < E (j+n))
    (b : (n:ℝ)*π - total (2*α) E (exp w.re) < 4*π/5) :
    ∀ᶠ z in 𝓝 w, (pair E z).im < 4*π/5 := by
  have H := bottom_tail (Y:=fun j => E (j+n)) (fun j => s.pos (j+n))
    ((summable_nat_add_iff n).mpr s.sum) e a
  have C := ((upper_lim s e).add H).add_const ((n:ℝ)*π)
  filter_upwards [C.eventually (gt_mem_nhds (by linarith :
    -total (2*α) E (exp w.re) + 0 + (n:ℝ)*π < 4*π/5))] with z B
  rw [pair,Complex.add_im,branch_split s.pos s.sum (-α) z n,Complex.add_im,Complex.im_sum,
    add_comm (∑ i ∈ Finset.range n, _),←add_assoc]
  apply lt_of_le_of_lt _ B
  apply add_le_add_right
  have L := Finset.sum_le_sum (s:=Finset.range n) (fun i _ =>
    Complex.arg_le_pi (atom (-α) (E i) z))
  simp only [Complex.log_im]
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at L

end Voros
end KiwiLean.R406
