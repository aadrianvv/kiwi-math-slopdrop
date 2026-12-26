import KiwiLean.S0003.DurationScales

/-! Simultaneous smallness on the Green comparison scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β d : ℕ} {J : ℝ}

theorem comparison_small (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β)
    (hj : 1 < J * β) (H U V g : ℝ) :
    ∀ᶠ i in l, 0 < outerRadius J (r i) ∧
      H*outerRadius J (r i) + H*U*(r i/outerRadius J (r i))^β ≤ 1/2 ∧
      deviation β J (2*H) (2*H*U) (U/(V*g)) (r i) ≤ 1 := by
  have jp : 0 < J * β := zero_lt_one.trans hj
  have M := ((outer_decay hr J 0).const_mul H).add ((cross_decay hr jp).const_mul (H*U))
  have N := deviation_rate hr hb jp (2*H) (2*H*U) (U/(V*g))
  simp only [rpow_zero,one_mul,mul_zero,add_zero] at M N
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (radius_log hr).eventually (eventually_gt_atTop 0),
    M.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    N.eventually (gt_mem_nhds zero_lt_one)] with i hi hL hm hn
  exact ⟨mul_pos hi (rpow_pos_of_pos hL _),hm.le,hn.le⟩

theorem match_scales (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (hd : 0 < d)
    (hj : 1 < J * β) (H U V g B κ A x : ℝ) :
    Tendsto (fun i => 2 * U * r i^β / V) l (𝓝 0) ∧
    Tendsto (fun i => B * √(r i^β)) l (𝓝 0) ∧
    Tendsto (fun i => U / κ * (level d A (r i) x *
      deviation β J (2*H) (2*H*U) (U/(V*g)) (r i))) l (𝓝 0) := by
  have Bp := (tendsto_nhdsWithin_iff.mp (radius_power hr hb)).1
  have E := (exponent_rate hr hb hd (show (0:ℝ)+1 < J*β by simpa using hj)
    (2*H) (2*H*U) (U/(V*g)) A x).const_mul (U / κ)
  simp only [rpow_zero,one_mul,mul_zero] at E
  refine ⟨?_,?_,E⟩
  · simpa only [mul_zero,zero_div] using (Bp.const_mul (2 * U)).div_const V
  simpa only [sqrt_zero,mul_zero] using Bp.sqrt.const_mul B

end KiwiLean.S0003.Green
