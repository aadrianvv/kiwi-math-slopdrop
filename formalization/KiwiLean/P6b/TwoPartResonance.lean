import KiwiLean.P6b.TwoPartResonantMax
import KiwiLean.P6b.TwoPartLimits

/-! The two formulas cannot be replaced by a single graph phase:
the product of the extension extrema tends to 27/25 after the
factorial normalization along n ≡ 3 mod 5. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Extremes Filter Resonance
open scoped Topology
noncomputable section

theorem resonance :
    Tendsto (fun k : ℕ ↦
      ((fPlus (5*k+3) (8/25):ℝ) * (fMinus (5*k+3) (17/25):ℝ))/(5*k+3).factorial)
      atTop (𝓝 (27/25)) := by
  obtain ⟨H,h⟩ := Scalar.exists_profile
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    unfold n
    omega
  obtain ⟨hp,hm,_⟩ := two_part_limits h lower upper
  have hh := ((hp.comp hn).mul (hm.comp hn)).mul_const (27/25)
  rw [one_mul,one_mul] at hh
  have hlo : 1/(((1:ℕ):ℝ)+1) < P := by norm_num [P]
  have hhi : P < 1/((1:ℕ):ℝ) := by norm_num [P]
  refine hh.congr' ?_
  filter_upwards [hn.eventually (movingB_pos H (t := 1) le_rfl hlo hhi),
    eventually_gt_atTop (0:ℕ)] with k hB hk
  let B := movingB 1 H P (n k)
  have he : plusScale H P (n k) = B*(base k*(9/10)) := by
    change B * best false P (n k) = _
    rw [best_eq false k hk]
    rfl
  have he' : minusScale H P (n k) = B*(base k*(5/6)) := by
    change B * best true P (n k) = _
    rw [best_eq true k hk]
    rfl
  change (((fPlus (n k) (1-P):ℝ)/(n k).factorial)/plusScale H P (n k)) *
    ((fMinus (n k) P:ℝ)*minusScale H P (n k))*(27/25) =
    ((fPlus (n k) (8/25):ℝ) * (fMinus (n k) P:ℝ))/(n k).factorial
  rw [he,he',show 1-P = 8/25 by norm_num [P]]
  have hbase : 0 < base k := Real.exp_pos _
  change 0 < B at hB
  field_simp
  ring

#print axioms resonance
end
end KiwiLean.P6b.TwoPart
