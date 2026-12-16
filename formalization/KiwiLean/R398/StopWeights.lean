import KiwiLean.R398.StopRemainder

/-!
# Derivative bounds in the block weights

The inverse distance factor at zero is summable by occupation. At the
other endpoint every angular segment stays at least ε/2 away, so the
fourth inverse power of ε pays for all three derivatives.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def weight (ε x : ℝ) := 1/x + 1/ε^4
def distEnd (x : ℝ) := min x (2*π-x)
def spaceA : ℝ := π + 2*rightA
def spaceC : ℝ := 2*leftC + 8*rightC
def momentA : ℝ := 1 + rightA
def momentB : ℝ := 1 + π + rightB

theorem spaceA_pos : 0 < spaceA := by unfold spaceA rightA;positivity
theorem spaceC_pos : 0 < spaceC := by
  unfold spaceC leftC rightC rightB rightA
  positivity
theorem momentA_pos : 0 < momentA := by unfold momentA rightA;positivity
theorem momentB_pos : 0 < momentB := by unfold momentB rightB rightA;positivity

theorem distEnd_pos {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) : 0 < distEnd x :=
  lt_min h.1 (sub_pos.mpr h.2)

variable {ε x t : ℝ}

theorem weight_left (xp : 0 < x) (ep : 0 < ε) : 1 ≤ weight ε x * x := by
  rw [weight,add_mul,div_mul_cancel₀ _ xp.ne']
  exact le_add_of_nonneg_right (by positivity)

theorem weight_right (xp : 0 < x) (ep : 0 < ε) : 1 ≤ weight ε x * ε^4 := by
  rw [weight,add_mul,div_mul_cancel₀ _ (by positivity : ε^4 ≠ 0)]
  exact le_add_of_nonneg_left (by positivity)

theorem weight_one (xp : 0 < x) (ep : 0 < ε) (small : ε ≤ 1) : 1 ≤ weight ε x := by
  have b : 1 ≤ 1 / ε^4 := (one_le_div (by positivity)).mpr (pow_le_one₀ ep.le small)
  exact b.trans (le_add_of_nonneg_left (by positivity))

theorem weight_end (xp : 0 < x) (ep : 0 < ε) (small : ε ≤ 1) (gap : ε ≤ 2*(2*π-t)) :
    1 ≤ 2*weight ε x*(2*π-t) ∧ 1 ≤ 8*weight ε x*(2*π-t)^3 := by
  have wp := zero_lt_one.trans_le (weight_one xp ep small)
  have a : ε^4 ≤ 2*(2*π-t) :=
    (pow_le_of_le_one ep.le small (by decide : (4:ℕ) ≠ 0)).trans gap
  have b : ε^4 ≤ (2*(2*π-t))^3 :=
    (pow_le_pow_of_le_one ep.le small (by decide : 3 ≤ 4)).trans (pow_le_pow_left₀ ep.le gap 3)
  constructor
  · linarith only [weight_right xp ep,mul_le_mul_of_nonneg_left a wp.le]
  · linarith only [weight_right xp ep,mul_le_mul_of_nonneg_left b wp.le]

theorem spatial_weights {s : ℂ} (line : s.re = 1) (xp : 0 < x) (ep : 0 < ε)
    (small : ε ≤ 1) (left : x ≤ 2*t) (gap : ε ≤ 2*(2*π-t)) :
    ‖first s t‖ ≤ spaceA * ‖s‖ * weight ε x ∧
    ‖third s t‖ ≤ spaceC * size s ^ 2 * weight ε x := by
  have lo : 0 ≤ s.re := by linarith
  have tp : 0 < t := by linarith
  have d : 0 < 2*π-t := by linarith
  have wp := zero_lt_one.trans_le (weight_one xp ep small)
  have a : 0 < rightA := by unfold rightA;positivity
  have b : 0 < leftC := by unfold leftC;positivity
  have c : 0 < rightC := by unfold rightC rightB rightA;positivity
  unfold spaceA spaceC
  rcases le_total t π with h|h
  · constructor
    · have e := mul_le_mul_of_nonneg_left (weight_one xp ep small)
        (by positivity : 0 ≤ π * ‖s‖)
      linarith only [e,first_small lo ⟨tp.le,h⟩,mul_le_mul_of_nonneg_left h (norm_nonneg s),
        show 0 ≤ rightA * ‖s‖ * weight ε x by positivity]
    · apply le_of_mul_le_mul_right _ tp
      have u : 1 ≤ 2 * weight ε x * t := by
        linarith only [weight_left xp ep,mul_le_mul_of_nonneg_left left wp.le]
      linarith only [third_small lo tp h,
        mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ leftC * size s ^ 2),
        show 0 ≤ rightC * size s ^ 2 * weight ε x * t by positivity]
  · obtain ⟨u,v⟩ := weight_end xp ep small gap
    have r : t < 2*π := sub_pos.mp d
    constructor
    · apply le_of_mul_le_mul_right _ d
      linarith only [first_right lo h r,
        mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ rightA * ‖s‖),
        show 0 ≤ π * ‖s‖ * weight ε x * (2*π-t) by positivity]
    · apply le_of_mul_le_mul_right _ (pow_pos d 3)
      linarith only [third_right lo h r,
        mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ rightC * size s ^ 2),
        show 0 ≤ leftC * size s ^ 2 * weight ε x * (2*π-t)^3 by positivity]

end
end KiwiLean.R398.Arm.Transform.Stop
