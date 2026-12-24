import KiwiLean.S0696.Flag
import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

namespace KiwiLean.S0696

open scoped Real

noncomputable section

local instance densityNeZero (D : ℕ) : NeZero (2 * D + 1) := ⟨by omega⟩

local instance densityLayerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance densityCoordWithSumFintype (D : ℕ) (s : ZMod (2 * D + 1)) :
    Fintype (coordWithSum D (2 * D + 1) s) := by
  classical
  exact Fintype.ofFinite _

local instance densityVertexFintype (D : ℕ) : Fintype (Vertex D (2 * D + 1)) :=
  Fintype.ofEquiv _ (vertexEquiv D (2 * D + 1)).symm

local instance densityGraphAdjDecidable (D : ℕ) : DecidableRel (s0696Graph D).Adj := by
  classical
  exact Classical.decRel _

local instance densityVertexDecidableEq (D : ℕ) : DecidableEq (Vertex D (2 * D + 1)) :=
  Classical.decEq _

lemma s0696_exp_density_factor (D : ℕ) :
    Real.exp (-(1 + Real.log 3) * (D : ℝ)) = ((3 * Real.exp 1) ^ D)⁻¹ := by
  calc
    Real.exp (-(1 + Real.log 3) * (D : ℝ)) =
        (Real.exp (-(1 + Real.log 3))) ^ D := by
      rw [mul_comm (-(1 + Real.log 3)) (D : ℝ), Real.exp_nat_mul]
    _ = ((Real.exp (1 + Real.log 3))⁻¹) ^ D := by rw [Real.exp_neg]
    _ = ((3 * Real.exp 1)⁻¹) ^ D := by
      rw [show Real.exp (1 + Real.log 3) = 3 * Real.exp 1 by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        ring]
    _ = ((3 * Real.exp 1) ^ D)⁻¹ := by rw [inv_pow]

lemma s0696_factorial_lower (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) / Real.exp 1) ^ D ≤ (D.factorial : ℝ) := by
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * (D : ℝ)) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.two_le_pi]
  have h := Stirling.le_factorial_stirling D
  have hmul := mul_le_mul_of_nonneg_right hsqrt
    (show 0 ≤ ((D : ℝ) / Real.exp 1) ^ D by positivity)
  rw [one_mul] at hmul
  exact hmul.trans h

lemma s0696_density_core (D : ℕ) (hD : 4 ≤ D) :
    let L : ℝ := (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)
    let d : ℝ := ((D.factorial - 1 : ℕ) : ℝ)
    3 * L * ((3 * Real.exp 1) ^ D)⁻¹ ≤ d := by
  dsimp
  have hDreal : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hfac := s0696_factorial_lower D (by omega)
  have hfac2nat : 2 ≤ D.factorial := by
    simpa using Nat.factorial_le (show 2 ≤ D by omega)
  have hfac2 : (2 : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast hfac2nat
  have hdcast : ((D.factorial - 1 : ℕ) : ℝ) = (D.factorial : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.factorial_pos D), Nat.cast_one]
  rw [hdcast]
  have hd : (D.factorial : ℝ) / 2 ≤ (D.factorial : ℝ) - 1 := by linarith
  have hhalf : ((D : ℝ) / Real.exp 1) ^ D / 2 ≤ (D.factorial : ℝ) / 2 := by
    gcongr
  have hLnat : (2 * D + 1) ^ (D - 1) ≤ (3 * D) ^ (D - 1) :=
    Nat.pow_le_pow_left (by omega) _
  have hL : (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤ (((3 * D) ^ (D - 1) : ℕ) : ℝ) := by
    exact_mod_cast hLnat
  rw [mul_inv_le_iff₀ (by positivity : 0 < (3 * Real.exp 1) ^ D)]
  calc
    3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤
        3 * (((3 * D) ^ (D - 1) : ℕ) : ℝ) := by gcongr
    _ ≤ (((D : ℝ) / Real.exp 1) ^ D / 2) * (3 * Real.exp 1) ^ D := by
      push_cast
      simp only [div_pow, mul_pow]
      have hpow : ((D : ℝ) ^ D / Real.exp 1 ^ D / 2) *
          (3 ^ D * Real.exp 1 ^ D) = (3 * (D : ℝ)) ^ D / 2 := by
        rw [mul_pow]
        field_simp [Real.exp_ne_zero]
      have hDpow : (3 * (D : ℝ)) ^ D =
          (3 * (D : ℝ)) ^ (D - 1) * (3 * (D : ℝ)) := by
        convert pow_succ' (3 * (D : ℝ)) (D - 1) using 1
        · rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
        · ring
      rw [hpow, hDpow, mul_pow]
      have hA : 0 ≤ 3 ^ (D - 1) * (D : ℝ) ^ (D - 1) := by positivity
      nlinarith [mul_nonneg hA (show 0 ≤ 3 * (D : ℝ) - 6 by linarith)]
    _ ≤ ((D.factorial : ℝ) - 1) * (3 * Real.exp 1) ^ D := by
      gcongr
      exact hhalf.trans hd

lemma s0696_density_exp_bound (D : ℕ) (hD : 4 ≤ D) :
    let L : ℝ := (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)
    let d : ℝ := ((D.factorial - 1 : ℕ) : ℝ)
    (3 * L) ^ 2 * Real.exp (-(1 + Real.log 3) * (D : ℝ)) ≤ 3 * L * d := by
  dsimp
  rw [s0696_exp_density_factor]
  have h := s0696_density_core D hD
  dsimp at h
  rw [Nat.cast_sub (Nat.factorial_pos D), Nat.cast_one] at h
  calc
    (3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) ^ 2 * ((3 * Real.exp 1) ^ D)⁻¹ =
        (3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) *
          (3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ) * ((3 * Real.exp 1) ^ D)⁻¹) := by
            ring
    _ ≤ (3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) * ((D.factorial : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 * (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ) * ((D.factorial - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.factorial_pos D), Nat.cast_one]

lemma s0696_density_exp_bound_counts (D : ℕ) (hD : 4 ≤ D) :
    let n : ℕ := Fintype.card (Vertex D (2 * D + 1))
    let e : ℕ := (s0696Graph D).edgeFinset.card
    (n : ℝ) ^ 2 * Real.exp (-(1 + Real.log 3) * (D : ℝ)) ≤ (e : ℝ) := by
  dsimp
  rw [card_s0696Graph_vertex D (by omega), card_edge_s0696Graph D hD]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using s0696_density_exp_bound D hD

end

end KiwiLean.S0696
