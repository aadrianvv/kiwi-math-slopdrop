import KiwiLean.R404.TriangularFixedReservoirArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import KiwiLean.R404.TriangularOrdinaryRecordRow

/-! A large fixed number of reservoirs sets the near-critical window
and the exact row mean-bracketing inequalities simultaneously. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem eventually_ordinaryRow_scale (x A B : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hChoose : 1+2*B ≤ A/2) :
    ∀ᶠ k : ℕ in atTop,
      let s := (A*((k:ℝ)+1))^(1/volumeExponent)
      0 < s ∧ ∀ᶠ R : ℝ in atTop,
        let l := ⌊R/s⌋₊
        let n := ⌊R^volumeExponent⌋₊
        let L := (l:ℝ)^volumeExponent
        0 < L ∧ 1 ≤ Real.pi*L ∧
          |(nearCriticalProbability x R:ℝ)-1/2| * (l:ℝ)^(3/4:ℝ) ≤ 1 ∧
          (n:ℝ) ≤ 2*(A*L)*(k:ℝ) ∧
          ∀ W : ℕ, (W:ℝ) ≤ B*((k:ℝ)+1)*L →
            W ≤ n ∧ (W:ℝ)+L*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (n:ℝ) := by
  have hShift : Tendsto (fun k : ℕ => k+1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    omega
  have H := hShift.eventually (eventually_fixed_reservoir_scaling x A hA)
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with k h Hk
  let s := (A*((k:ℝ)+1))^(1/volumeExponent)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hR : Tendsto (fun R : ℝ =>
      (⌊R^volumeExponent⌋₊:ℝ)/((⌊R/s⌋₊:ℝ)^volumeExponent)) atTop (𝓝 (A*((k:ℝ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one,s] using h.2
  have hn := h.1
  change 0 < s ∧ _ 
  refine ⟨hs,?_⟩
  have hm : 0 < (k:ℝ)+1 := by positivity
  have hAq := mul_pos hA hm
  have hLow := hR.eventually (lt_mem_nhds (show A*((k:ℝ)+1)/2 < A*((k:ℝ)+1) by linarith))
  have hHigh := hR.eventually (gt_mem_nhds (show A*((k:ℝ)+1) < 5/4*(A*((k:ℝ)+1)) by linarith))
  filter_upwards [hLow,hHigh,hn,(reservoirFloor_tendsto_atTop hs).eventually_ge_atTop 1] with R lo hi hnear hl
  let l := ⌊R/s⌋₊
  let n := ⌊R^volumeExponent⌋₊
  let L := (l:ℝ)^volumeExponent
  have hℓ : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hL : 0 < L := Real.rpow_pos_of_pos (zero_lt_one.trans_le hℓ) _
  have hL₁ : 1 ≤ L := Real.one_le_rpow hℓ volumeExponent_pos.le
  have hπ : 1 ≤ Real.pi * L :=
    (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]).trans (le_mul_of_one_le_right Real.pi_pos.le hL₁)
  have hLow' : (A*((k:ℝ)+1)/2)*L ≤ (n:ℝ) := (le_div_iff₀ hL).mp lo.le
  have hHigh' : (n:ℝ) ≤ (5/4*(A*((k:ℝ)+1)))*L := (div_le_iff₀ hL).mp hi.le
  have hk : (2:ℝ) ≤ k := by exact_mod_cast Hk
  have hscale : 5/4*(A*((k:ℝ)+1)) ≤ 2*A*(k:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (show 5/4*((k:ℝ)+1) ≤ 2*(k:ℝ) by linarith) hA.le
    nlinarith only [hh]
  refine ⟨hL,hπ,?_ ,hHigh'.trans ((mul_le_mul_of_nonneg_right hscale hL.le).trans_eq (by ring)),?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,s,l] using hnear
  · intro W hW
    have hChoose' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChoose hm.le) hL.le
    have hStart : (W:ℝ)+L*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (n:ℝ) := by
      nlinarith only [hW,hChoose',hLow']
    refine ⟨?_,hStart⟩
    exact_mod_cast (show (W:ℝ) ≤ (n:ℝ) from
      (le_add_of_nonneg_right (by positivity : 0 ≤ L*(((k:ℝ)+1)+B*((k:ℝ)+1)))).trans hStart)

#print axioms eventually_ordinaryRow_scale
end KiwiLean.R404.Triangular
