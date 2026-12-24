import KiwiLean.R404.PivotalDiskStep
import KiwiLean.R404.PivotalDiskLower

/-! # Two-sided, constant-factor critical four-arm estimates

Close the upper estimate by induction on the scale. In the step
the cut is taken at an integer radius, so the contraction pays an
extra factor of two to cover rounding. The lower estimate comes
from a single regular marked disk. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open Clock
open scoped Topology

theorem disk_upper_all (charts : DomainCharts) :
    ∃ U : ℝ, 0 < U ∧ ∀ r : ℝ, 0 < r →
      Clock.weight (diskExit r) * r^(5/4:ℝ) ≤ U := by
  let ξ := 1/(2*(80:ℝ)^(5/4:ℝ))
  have xp : 0 < ξ := by unfold ξ;positivity
  obtain ⟨L,lp,ready⟩ := disk_step charts xp
  obtain ⟨S,step⟩ := eventually_atTop.mp ready
  let B := 80*((S:ℝ)+1)
  have bp : 0 < B := by unfold B;positivity
  let M := max L (B^(5/4:ℝ))
  have lm : L ≤ M := le_max_left _ _
  have mp := lp.trans_le lm
  have cap (k : ℕ) : diskCap k M := by
    induction k with
    | zero =>
      intro r rp le
      simp only [Nat.cast_zero] at le
      exact False.elim (not_lt.mpr le rp)
    | succ k ih =>
      intro r rp le
      rw [rpow_neg rp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      by_cases small : r ≤ B
      · exact (mul_le_of_le_one_left (by positivity) (weight_le_one _)).trans
          ((rpow_le_rpow rp.le small (by norm_num)).trans (le_max_right _ _))
      let s := ⌊r/40⌋₊
      have low : (s:ℝ) ≤ r/40 := Nat.floor_le (by positivity)
      have hi : r/40 < (s:ℝ)+1 := Nat.lt_floor_add_one _
      have big := lt_of_not_ge small
      unfold B at big
      have sn : 0 ≤ (S:ℝ) := Nat.cast_nonneg _
      have sp : 0 < (s:ℝ) := by linarith only [hi,big,sn]
      have large : S ≤ s := by exact_mod_cast (show (S:ℝ) ≤ s by linarith only [hi,big,sn])
      have sk : (s:ℝ) ≤ k := by rw [Nat.cast_succ] at le;linarith only [le,big,sn,low]
      have sub : diskExit r ⊆ diskExit (40*(s:ℝ)) :=
        fun _ h => (show 40*(s:ℝ) ≤ r by linarith only [low]).trans h
      have pay := step s large M lm (fun x p h => ih x p (h.trans sk))
      have upper : r^(5/4:ℝ) ≤ (80*(s:ℝ))^(5/4:ℝ) :=
        rpow_le_rpow rp.le (by linarith only [hi,big,sn]) (by norm_num)
      refine (mul_le_mul ((weight_mono sub).trans pay) upper (by positivity) (by positivity)).trans_eq ?_
      unfold ξ
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 80) sp.le,rpow_neg sp.le]
      field_simp
  refine ⟨M,mp,?_⟩
  intro r rp
  have h := cap ⌈r⌉₊ r rp (Nat.le_ceil _)
  rwa [rpow_neg rp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h

theorem disk_upper (charts : DomainCharts) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ R : ℝ in atTop,
      Clock.weight (diskExit R) * R^(5/4:ℝ) ≤ U := by
  obtain ⟨U,up,all⟩ := disk_upper_all charts
  exact ⟨U,up,(eventually_gt_atTop (0:ℝ)).mono all⟩

theorem disk_order (charts : DomainCharts) :
    ∃ d : ℝ, 0 < d ∧ Clock.PowerOrder (fun R => Clock.weight (diskExit R)) d := by
  obtain ⟨d,p,low⟩ := disk_lower charts
  obtain ⟨U,_,hi⟩ := disk_upper charts
  exact ⟨d,p,Clock.powerOrder_of_bounds (low.and hi)⟩

#print axioms disk_upper_all
#print axioms disk_order
end KiwiLean.R404.Triangular.PivotalAngle
