import KiwiLean.R007.ActualMaxTail
/-! Raw all-rank error when replacing the first m geometric
coordinates of two paired wings by their literal exponentials.
The tail is before conditioning; it can be used after removing an
exceptional event only relative to the relevant conditioning mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set

/-- At every rank k≥1 the factor k in the raw gap error cancels
the scale in the maximal concentration bound. -/
theorem relative_round_cut (M:ℝ) (hM:0<M) {m k:ℕ} (hm:0<m) (hk:0<k)
    {s:ℝ} (hs:0≤s) :
    ((expNoise m).prod (expNoise m)).real
      {z | s*(k:ℝ)/M ≤ |signedCutError M k z|} ≤ 2*Real.exp (-(s^2)/(2*(m:ℝ))) := by
  let μ:Measure ((Fin m→ℝ)×(Fin m→ℝ)):=(expNoise m).prod (expNoise m)
  have pk:0<(k:ℝ):=by exact_mod_cast hk
  have pm:0<(m:ℝ):=by exact_mod_cast hm
  let u:=s*(k:ℝ)/M
  have hu:0≤u:=by dsimp [u];positivity
  have B:=actual_capped_subgaussian_max M hM hm hk hu
  have F : {z:(Fin m→ℝ)×(Fin m→ℝ) | u≤|signedCutError M k z|} ⊆
      {z|∃j≤k,u≤|signedCutError M j z|}:=fun _ h=>⟨k,le_rfl,h⟩
  refine (measureReal_mono (μ:=μ) F).trans (B.trans_eq ?_)
  congr 2
  dsimp [u]
  field_simp

/-- Simultaneous all-positive-rank estimate (K may be the full
Durfee side while m is only the truncated initial wing). -/
theorem relative_round_all (M:ℝ) (hM:0<M) {m:ℕ} (hm:0<m) (K:ℕ) {s:ℝ} (hs:0≤s):
    ((expNoise m).prod (expNoise m)).real
      {z|∃k,0<k ∧ k≤K ∧ s*(k:ℝ)/M≤|signedCutError M k z|} ≤
      (K:ℝ)*(2*Real.exp (-(s^2)/(2*(m:ℝ)))) := by
  let μ:Measure ((Fin m→ℝ)×(Fin m→ℝ)):=(expNoise m).prod (expNoise m)
  let A (i:Fin K):Set ((Fin m→ℝ)×(Fin m→ℝ)):=
    {z|s*((i.val+1:ℕ):ℝ)/M≤|signedCutError M (i.val+1) z|}
  have covered : {z:(Fin m→ℝ)×(Fin m→ℝ)|∃k,0<k ∧ k≤K ∧ s*(k:ℝ)/M≤|signedCutError M k z|} ⊆
      ⋃ i:Fin K,A i := by
    rintro z ⟨k,hk,hK,h⟩
    cases k with
    | zero=>omega
    | succ k=>exact Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,h⟩
  refine (measureReal_mono (μ:=μ) covered).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  calc
    _ ≤ ∑_i:Fin K,(2*Real.exp (-(s^2)/(2*(m:ℝ)))) := by
      exact sum_le_sum fun i _=>relative_round_cut M hM hm (Nat.succ_pos i.val) hs
    _ = _ := by simp

#print axioms relative_round_all
end KiwiLean.R007.BlockFourier

