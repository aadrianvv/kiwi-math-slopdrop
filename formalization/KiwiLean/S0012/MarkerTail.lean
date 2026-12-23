import KiwiLean.S0012.Offspring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Concrete dyadic bounds, retaining the square-depth exponent in the
terminal probabilities and a geometric tail in the lost offspring mean. -/
namespace KiwiLean.S0012
open Set Filter
open scoped Classical
noncomputable section

theorem weight_pos (j : ℕ) : 0<weight j := by unfold weight; positivity

theorem markerProb_le_fourteenth (j : ℕ) : markerProb j ≤ weight j / 14 := by
  have hd : (16:ℝ)≤markerDegree j := by exact_mod_cast markerDegree_ge j
  change (weight j)/((markerDegree j : ℝ)-2)≤_
  exact div_le_div_of_nonneg_left (weight_pos j).le (by norm_num) (by linarith)

theorem totalMarker_small : (∑' j, markerProb j)≤1/28 := by
  calc
    _ ≤ ∑' j, weight j/14 := markerProb_summable.tsum_le_tsum markerProb_le_fourteenth (weight_hasSum.summable.div_const _)
    _ = _ := by rw [tsum_div_const,weight_hasSum.tsum_eq]; norm_num

theorem ordinary_has_large_mean : 27/14 ≤ 2*prob 0 := by
  change 27/14 ≤ 2*(1-∑' j, markerProb j)
  linarith [totalMarker_small]

theorem markerContribution (j : ℕ) : weight j ≤ markerProb j * (markerDegree j:ℝ) ∧
    markerProb j*(markerDegree j:ℝ) ≤ (8/7)*weight j := by
  rw [marker_size_bias]
  constructor <;> linarith [(markerProb_pos j).le,markerProb_le_fourteenth j]

theorem markerTail (r : ℕ) : Summable (fun j => markerProb (r+1+j) * (markerDegree (r+1+j):ℝ)) ∧
    (∑' j, markerProb (r+1+j) * (markerDegree (r+1+j):ℝ)) ≤ (8/7)*(1/2:ℝ)^(r+2) := by
  have he (j : ℕ) : weight (r+1+j)= (1/2:ℝ)^(r+1)*weight j := by
    simp only [weight,←pow_add]; congr 1; omega
  have hs : HasSum (fun j=>weight (r+1+j)) ((1/2:ℝ)^(r+2)) := by
    simpa only [he,show r+2=(r+1)+1 from rfl,pow_succ] using weight_hasSum.mul_left ((1/2:ℝ)^(r+1))
  have hupper := hs.mul_left (8/7)
  have hsmall : Summable (fun j => markerProb (r+1+j)*(markerDegree (r+1+j):ℝ)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (markerProb_pos _).le (Nat.cast_nonneg _))
      (fun j => (markerContribution _).2) hupper.summable
  exact ⟨hsmall,(hsmall.tsum_le_tsum (fun j => (markerContribution _).2) hupper.summable).trans_eq hupper.tsum_eq⟩

#print axioms markerTail
#print axioms ordinary_has_large_mean
end
end KiwiLean.S0012
