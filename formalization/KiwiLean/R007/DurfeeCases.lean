import KiwiLean.R007.PairComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Passage from the ordered comparison constant to the unordered one.
The actual diagonal probability is O(1/n), hence negligible at every power t<1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology
def twosOnes (n:ℕ)(i:Fin (n/2+1)):Nat.Partition n where
  parts := Multiset.replicate i.val 2 + Multiset.replicate (n-2*i.val) 1
  parts_pos := by intro j h; simp only [Multiset.mem_add,Multiset.mem_replicate] at h; rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  parts_sum := by
    have H:=i.isLt
    simp [Nat.mul_comm]; omega
theorem twosOnes_injective (n:ℕ):Function.Injective (twosOnes n) := by
  intro i j e
  have E:=congrArg (fun x:Nat.Partition n => x.parts.count 2) e
  apply Fin.ext
  simpa [twosOnes,Multiset.count_replicate] using E
theorem partition_count_ge (n:ℕ):n/2+1≤Fintype.card (Nat.Partition n) := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (twosOnes n) (twosOnes_injective n)
theorem negligible_partition_collision (t:ℝ)(ht:t<1):
    Tendsto (fun n:ℕ=>(n:ℝ)^t/(Fintype.card (Nat.Partition n):ℝ)) atTop (𝓝 0) := by
  have lim:Tendsto (fun n:ℕ=>(n:ℝ)^(t-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have L:Tendsto (fun n:ℕ=>2*(n:ℝ)^(t-1)) atTop (𝓝 0) := by simpa only [mul_zero] using lim.const_mul 2
  apply squeeze_zero' _ _ L
  · exact Eventually.of_forall (fun n=>by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have N0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
    have Hn:n≤2*Fintype.card (Nat.Partition n):=by have :=partition_count_ge n; omega
    have H:(n:ℝ)≤2*(Fintype.card (Nat.Partition n):ℝ):=by exact_mod_cast Hn
    calc _ ≤ (n:ℝ)^t/(n/2) := div_le_div_of_nonneg_left (Real.rpow_nonneg N0.le t) (by positivity) (by linarith)
         _ = _ := by rw [Real.rpow_sub N0,Real.rpow_one]; ring
theorem comparison_scaled_constant (t c:ℝ)(ht:t<1)
    (h:Tendsto (fun n:ℕ=>(n:ℝ)^t*(orderedProbability n).toReal) atTop (𝓝 c)):
    Tendsto (fun n:ℕ=>(n:ℝ)^t*(comparableProbability n).toReal) atTop (𝓝 (2*c)) := by
  have E (n:ℕ):(comparableProbability n).toReal+(Fintype.card (Nat.Partition n):ℝ)⁻¹=2*(orderedProbability n).toReal := by
    have K:=congrArg ENNReal.toReal (comparison_tie_correction n)
    have S:comparableProbability n≠⊤:=measure_ne_top _ _
    have P:0<Fintype.card (Nat.Partition n):=by have :=partition_count_ge n; omega
    have Y:((Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹)≠⊤:=ENNReal.inv_ne_top.mpr (by exact_mod_cast P.ne')
    simpa only [ENNReal.toReal_add S Y,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using K
  have lim: Tendsto (fun n:ℕ=>2*((n:ℝ)^t*(orderedProbability n).toReal)-
      (n:ℝ)^t/(Fintype.card (Nat.Partition n):ℝ)) atTop (𝓝 (2*c)) := by
    simpa only [sub_zero] using (h.const_mul 2).sub (negligible_partition_collision t ht)
  apply lim.congr'
  exact Eventually.of_forall fun n=>by have e:=E n; rw [div_eq_mul_inv]; linear_combination -(n:ℝ)^t*e
#print axioms partition_count_ge
#print axioms negligible_partition_collision
#print axioms comparison_scaled_constant
end KiwiLean.R007