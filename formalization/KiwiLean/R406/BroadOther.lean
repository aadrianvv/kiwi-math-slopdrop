import KiwiLean.R406.CoupledLimit
import KiwiLean.R406.BroadSign
import KiwiLean.R406.Drive

/-! The second logarithm is analytic across the positive ray, using
the full right half-plane. Its limit identifies the common sign of
the two exterior sectors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer

lemma half_mem {z : ℂ} (hz : z ∈ strip (π/2)) : 2*z ∈ strip π := by
  change |(2*z).im| < π
  rw [two_mul,Complex.add_im,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [show |z.im| < π/2 from hz]

lemma half_chart {z : ℂ} (hz : z ∈ strip (π/2)) : cayley (chart (2*z)) = Complex.exp z := by
  have E : cayley (chart (2*z)) = Complex.exp ((2*z)/2) := by
    apply (div_eq_iff (cayley_den (chart_mem (half_mem hz)))).mpr
    unfold chart
    have H := chart_den (half_mem hz)
    generalize (2*z)/2 = t at *
    field_simp
    ring
  simpa using E

lemma cut_in {z : ℂ} (hz : z ∈ lower (π/2)) : slide π z ∈ strip π ∧ π/2 < (slide π z).im := by
  have H := abs_lt.mp (show |z.im| < π/2 from hz.1)
  have L : z.im < 0 := hz.2
  change |(slide π z).im| < π ∧ _
  rw [slide_im,abs_lt]
  exact ⟨⟨by linarith [pi_pos],by linarith⟩,by linarith⟩

lemma cut_point : slide (-π/4) 0 ∈ lower (π/2) := by
  simp only [lower,mem_inter_iff,strip,mem_ofPred_eq,slide_im,Complex.zero_im,zero_add,abs_lt]
  exact ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,by linarith [pi_pos]⟩

namespace Main
variable {g : ℂ → ℂ} {a : ℝ} (S : Main g a)

lemma opposite {z : ℂ} (hz : z ∈ strip π) (off : |z.im| ≠ gap a) :
    Tendsto (fun n => log ‖1-value g (S.r n) z‖ / S.L n) (S.u : Filter ℝ)
      (𝓝 (max (S.P z).re 0)) := by
  simpa only [Nat.cast_one,one_mul] using linear_drive.growth (S.big.mono_left S.hu)
    (((S.rad.eventually (eventually_gt_atTop 0)).filter_mono S.hu).mono fun _ rn => S.nonzero hz rn)
    (S.lim.tendsto_at hz) (S.no_zero hz off)

lemma right_limit :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (strip (π/2)) ∧
      ∀ z ∈ strip (π/2), Tendsto (fun n => log ‖1-g (S.r n*Complex.exp z)‖ / S.L n)
        (S.u : Filter ℝ) (𝓝 (Q z).re) := by
  have D : DifferentiableOn ℂ cayley disk := ((differentiableOn_id (𝕜 := ℂ)).const_add 1).div
    ((differentiableOn_id (𝕜 := ℂ)).const_sub 1) (fun _ hz => cayley_den hz)
  have Z (r : ℝ) (rp : 0 < r) (z : ℂ) (hz : z ∈ disk) : 1 - g (r*cayley z) ≠ 0 := by
    intro e
    have H := (S.angle.pair (S.pair _ (sub_eq_zero.mp e).symm)).2
    rw [Complex.re_ofReal_mul] at H
    exact H.not_gt (mul_pos rp (cayley_right hz))
  have A : ∃ v ∈ disk, ∀ᶠ n in (S.u : Filter ℝ),
      -1 ≤ log ‖1 - g (S.r n*cayley v)‖ / S.L n := by
    let z := slide (-π/4) 0
    have h := cut_in cut_point
    have O := S.opposite h.1
      (ne_of_gt (S.angle.gap_small.trans (h.2.trans_le (le_abs_self _))))
    have Z := O.eventually (lt_mem_nhds ((by norm_num : (-1:ℝ)<0).trans_le (le_max_right _ _)))
    refine ⟨chart (2*z),chart_mem (half_mem cut_point.1),?_⟩
    filter_upwards [Z] with n hn
    rw [half_chart cut_point.1,slide_exp]
    simp only [value,slide_exp,rot_pi,mul_neg_one,neg_mul_neg] at hn
    exact le_of_lt hn
  obtain ⟨Q,dQ,tQ⟩ := S.mapped S.hu (f := fun z => 1-g z) ((differentiable_const _).sub S.entire)
    (fun z => by simpa only [norm_one] using norm_sub_le (1:ℂ) (g z)) D Z A
  refine ⟨fun z => Q (chart (2*z)),dQ.comp
    (diff_chart.comp ((differentiableOn_const _).mul differentiableOn_id) (fun _ hz => half_mem hz))
    (fun _ hz => chart_mem (half_mem hz)),fun z hz => ?_⟩
  have H := tQ.tendsto_at (chart_mem (half_mem hz))
  simpa only [half_chart hz] using H

end Main
end Transfer
end KiwiLean.R406
