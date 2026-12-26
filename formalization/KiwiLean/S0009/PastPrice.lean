import KiwiLean.S0009.PastSplit

/-! A density lower bound on good pasts, with the three costs
kept separate from the local central limit estimates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
def pastFee (H x : ℝ) :=
  2*(9*blockConstant*(1+H)*(x-2)*exp (-(x-2))) + exp (-x) +
    blockConstant*(1+(4*x+1)*(x/3))*exp (-(x/3))

variable (V : Tilt)

lemma peak_fee {a h : ℕ} (u : a ≤ h) {x : ℝ} (p : 128 ≤ x) :
    (V.through a).real (V.Peak (x-2)) ≤
      9*blockConstant*(1+h*V.speed)*(x-2)*exp (-(x-2)) := by
  apply (V.drift_peak a (show 2 ≤ x-2 by linarith)).trans
  have B := blockConstant_pos
  have S := V.speed_pos
  have T : 0 ≤ x-2 := by linarith
  gcongr

lemma low_fee {a b c k : ℕ} {u x : ℝ} (p : 128 ≤ x) (q : x ≤ b*V.speed)
    (l : V.Smooth (a+b) u) (r : V.Smooth c u) :
    (V.through (a+b+c)).real (V.BadLow x a ∩ duration k) ≤
      u*(9*blockConstant*(1+(a+b+c:ℕ)*V.speed)*(x-2)*exp (-(x-2))) + u*exp (-x) := by
  apply (V.smooth_either l r inter_subset_right (A := V.Peak (x-2)) (B := Descends b)
    (fun _ hw v _ h => V.low_split hw v h.1)).trans
  have H := V.smooth_nn l
  exact add_le_add (mul_le_mul_of_nonneg_left (V.peak_fee (by omega) p) H)
    (mul_le_mul_of_nonneg_left ((V.descent_price c b).trans (exp_le_exp.mpr (by linarith))) H)

lemma high_fee {a b k : ℕ} {u x : ℝ} (p : 128 ≤ x) (l : V.Smooth a u) :
    (V.through (a+b)).real (V.BadHigh x a (a+b) ∩ duration k) ≤
      u*((9*blockConstant*(1+(a+b:ℕ)*V.speed)*(x-2)*exp (-(x-2))) +
        blockConstant*(1+(4*x+1)*(x/3))*exp (-(x/3))) := by
  let N := ⌈4*x/V.speed⌉₊
  have S := V.speed_pos
  have L : 4*x ≤ N*V.speed := (div_le_iff₀ S).mp (Nat.le_ceil _)
  have U : N*V.speed ≤ 4*x+1 := by
    have H : (N:ℝ) < 4*x/V.speed+1 := Nat.ceil_lt_add_one
      (div_nonneg (by linarith) S.le)
    linarith [(lt_div_iff₀ S).mp (show (N:ℝ)-1 < 4*x/V.speed by linarith),V.speed_lt]
  apply (V.smooth_left l inter_subset_right (A := V.Peak (x-2) ∪ V.Crest (x/3) (b-N) N)
    (fun _ hv _ hw h => V.high_split p L hv hw h.1)).trans
  apply mul_le_mul_of_nonneg_left _ (V.smooth_nn l)
  apply (measureReal_union_le _ _).trans
  apply add_le_add (V.peak_fee (by omega) p)
  apply (V.drift_crest _ _ _ (by linarith : 2 ≤ x/3)).trans
  have H := blockConstant_pos
  have X : 0 ≤ x/3 := by linarith
  gcongr

theorem past_price {a b c h k : ℕ} (e : h = a+b+c) {u x : ℝ} (p : 128 ≤ x)
    (q : 4*x < b*V.speed) (l : V.Smooth a u) (m : V.Smooth (a+b) u) (r : V.Smooth c u) :
    (V.through h).real (duration k) - u*pastFee (h*V.speed) x ≤
      (V.through h).real (V.GoodPast x h ∩ duration k) := by
  have T : a*V.speed + 4*x < h*V.speed := by
    rw [e,Nat.cast_add,Nat.cast_add]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) V.speed_pos.le]
  have F : duration k ⊆ V.GoodPast x h ∩ duration k ∪
      (V.BadLow x a ∩ duration k ∪ V.BadHigh x a h ∩ duration k) := by
    intro w hw
    by_cases g : w ∈ V.GoodPast x h
    · exact Or.inl ⟨g,hw⟩
    exact Or.inr ((V.past_bad T g).imp (fun z => ⟨z,hw⟩) (fun z => ⟨z,hw⟩))
  apply sub_le_iff_le_add.mpr
  apply (measureReal_mono F).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_union_le _ _).trans
  have A := V.low_fee (k := k) p (by linarith : x ≤ b*V.speed) m r
  have B := V.high_fee (k := k) (b := b+c) p l
  rw [←Nat.add_assoc] at B
  rw [e]
  apply (add_le_add A B).trans
  unfold pastFee
  exact le_of_eq (by ring)

end Tilt
end KiwiLean.S0009
