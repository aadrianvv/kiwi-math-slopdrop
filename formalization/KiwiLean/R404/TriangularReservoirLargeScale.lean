import KiwiLean.R404.TriangularReservoirLargeMass
import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The many-box gain in §7(i): much smaller boxes still contribute
arbitrarily large multiples of the outer mass scale, because d<2. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404.Triangular

theorem floor_small_reservoir_scale {m l : ℕ} (hm : 0 < m) (hl : 200*m ≤ l) :
    (l:ℝ)/(200*(m:ℝ)) ≤ (⌊(l:ℝ)/(100*(m:ℝ))⌋₊:ℝ) := by
  let x : ℝ := (l:ℝ)/(100*(m:ℝ))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have H : 2 ≤ x := by
    refine (le_div_iff₀ (by positivity)).2 ?_
    have hl' : 200*(m:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have h := Nat.lt_floor_add_one x
  change (l:ℝ)/(200*(m:ℝ)) ≤ (⌊x⌋₊:ℝ)
  rw [show (l:ℝ)/(200*(m:ℝ)) = x/2 by dsimp [x]; field_simp; ring]
  linarith

theorem exists_many_small_reservoir_scale {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ l ≥ 200*m,
      B*(l:ℝ)^volumeExponent ≤
        c*(m:ℝ)^2 * (⌊(l:ℝ)/(100*(m:ℝ))⌋₊:ℝ)^volumeExponent := by
  have e : 0 < 2-volumeExponent := by norm_num [volumeExponent]
  have hpow : Tendsto (fun m : ℕ => (m:ℝ)^(2-volumeExponent)) atTop atTop :=
    (tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hC : 0 < c/(200:ℝ)^volumeExponent := by positivity
  obtain ⟨m,hm,hM⟩ := (eventually_ge_atTop (1:ℕ)).and
    ((hpow.const_mul_atTop hC).eventually_ge_atTop B) |>.exists
  have hm0 : 0 < m := hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  refine ⟨m,hm0,fun l hl => ?_⟩
  have hl' : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hK : 0 < (200*(m:ℝ))^volumeExponent := by positivity
  calc
    _ ≤ (c/(200:ℝ)^volumeExponent * (m:ℝ)^(2-volumeExponent))*(l:ℝ)^volumeExponent :=
      mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hl' _)
    _ = c*(m:ℝ)^2*((l:ℝ)/(200*(m:ℝ)))^volumeExponent := by
      rw [Real.div_rpow hl' (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤200) hm'.le,
        Real.rpow_sub hm',Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (floor_small_reservoir_scale hm0 hl)
        (by norm_num [volumeExponent])) (by positivity)

#print axioms floor_small_reservoir_scale
#print axioms exists_many_small_reservoir_scale

end KiwiLean.R404.Triangular
