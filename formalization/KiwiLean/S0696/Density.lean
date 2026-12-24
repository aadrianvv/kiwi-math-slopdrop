import KiwiLean.S0696.Flag
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds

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

lemma s0696_log_le_half (D : ℕ) (hD : 4 ≤ D) :
    Real.log (D : ℝ) ≤ (D : ℝ) / 2 := by
  have hDreal : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsqrt : Real.sqrt (D : ℝ) ≤ (D : ℝ) / 4 + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((D : ℝ) - 4)]
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < D))
  rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ D)] at hlog
  linarith

lemma s0696_parameter_log_bound (D : ℕ) (hD : 8 ≤ D) :
    let n : ℕ := Fintype.card (Vertex D (2 * D + 1))
    (D : ℝ) * Real.log (Real.log (n : ℝ)) ≤ 4 * Real.log (n : ℝ) := by
  dsimp
  rw [card_s0696Graph_vertex D (by omega)]
  have hDreal : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlogD : Real.log (D : ℝ) ≤ (D : ℝ) / 2 := s0696_log_le_half D (by omega)
  have hlog3 : Real.log 3 ≤ (D : ℝ) / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    linarith
  have hlog3D : Real.log (3 * (D : ℝ)) ≤ (D : ℝ) := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (D : ℝ) ≠ 0)]
    linarith
  have hupperNat : 3 * (2 * D + 1) ^ (D - 1) ≤ (3 * D) ^ D := by
    have hpow := Nat.pow_le_pow_left (show 2 * D + 1 ≤ 3 * D by omega) (D - 1)
    calc
      3 * (2 * D + 1) ^ (D - 1) ≤ 3 * (3 * D) ^ (D - 1) :=
        Nat.mul_le_mul_left 3 hpow
      _ ≤ (3 * D) * (3 * D) ^ (D - 1) :=
        Nat.mul_le_mul_right _ (show 3 ≤ 3 * D by omega)
      _ = (3 * D) ^ D := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D)]
  have hupper : ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤ (((3 * D) ^ D : ℕ) : ℝ) := by
    exact_mod_cast hupperNat
  have hlogupper : Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤
      (D : ℝ) * Real.log (3 * (D : ℝ)) := by
    calc
      Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤
          Real.log (((3 * D) ^ D : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hupper
      _ = (D : ℝ) * Real.log (3 * (D : ℝ)) := by
        push_cast
        rw [Real.log_pow]
  have hlognD2 : Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
    calc
      Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) ≤
          (D : ℝ) * Real.log (3 * (D : ℝ)) := hlogupper
      _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_left hlog3D (by positivity)
      _ = (D : ℝ) ^ 2 := by ring
  have hlogDpos : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith)
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  have hlower : ((D : ℝ) - 1) * Real.log (D : ℝ) ≤
      Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) := by
    have hlog : Real.log (D : ℝ) ≤ Real.log (2 * (D : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog3nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have heq : Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) =
        Real.log 3 + ((D : ℝ) - 1) * Real.log (2 * (D : ℝ) + 1) := by
      push_cast
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity), Real.log_pow]
      rw [hcast]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (D : ℝ) - 1 by linarith)
    linarith
  have hlognpos : 0 < Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) :=
    (mul_pos (by linarith : (0 : ℝ) < D - 1) hlogDpos).trans_le hlower
  have hloglog : Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) ≤
      2 * Real.log (D : ℝ) := by
    calc
      Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) ≤
          Real.log ((D : ℝ) ^ 2) := Real.log_le_log hlognpos hlognD2
      _ = 2 * Real.log (D : ℝ) := by rw [Real.log_pow]; norm_num
  have hfactor : 2 * (D : ℝ) ≤ 4 * ((D : ℝ) - 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hfactor (Real.log_nonneg (by linarith : (1 : ℝ) ≤ D))
  calc
    (D : ℝ) * Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) ≤
        (D : ℝ) * (2 * Real.log (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hloglog (by positivity)
    _ = 2 * (D : ℝ) * Real.log (D : ℝ) := by ring
    _ ≤ 4 * ((D : ℝ) - 1) * Real.log (D : ℝ) := hmul
    _ = 4 * (((D : ℝ) - 1) * Real.log (D : ℝ)) := by ring
    _ ≤ 4 * Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlower (by norm_num)

lemma s0696_one_lt_log_count (D : ℕ) (hD : 8 ≤ D) :
    let n : ℕ := Fintype.card (Vertex D (2 * D + 1))
    1 < Real.log (n : ℝ) := by
  dsimp
  rw [card_s0696Graph_vertex D (by omega)]
  have hpow : 2 * D + 1 ≤ (2 * D + 1) ^ (D - 1) := Nat.le_pow (by omega)
  have hn8 : 8 ≤ 3 * (2 * D + 1) ^ (D - 1) := by
    have h := Nat.mul_le_mul_left 3 hpow
    omega
  have h8 : 1 < Real.log 8 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by norm_num))
  exact h8.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hn8))

lemma s0696_density_ranked_exp_bound_counts (D : ℕ) (hD : 8 ≤ D) :
    let n : ℕ := Fintype.card (Vertex D (2 * D + 1))
    let e : ℕ := (s0696Graph D).edgeFinset.card
    (n : ℝ) ^ 2 * Real.exp (-(4 * (1 + Real.log 3)) *
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤ (e : ℝ) := by
  have hparam := s0696_parameter_log_bound D hD
  have hone := s0696_one_lt_log_count D hD
  dsimp at hparam hone ⊢
  rw [card_s0696Graph_vertex D (by omega)] at hparam hone
  rw [card_s0696Graph_vertex D (by omega), card_edge_s0696Graph D (by omega)]
  have hloglogpos : 0 < Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) :=
    Real.log_pos hone
  have hCpos : 0 < 1 + Real.log 3 := by
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith
  have hdiv : (1 + Real.log 3) * (D : ℝ) ≤
      4 * (1 + Real.log 3) *
        (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) /
          Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ))) := by
    rw [show 4 * (1 + Real.log 3) *
        (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) /
          Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ))) =
        (4 * (1 + Real.log 3) * Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) /
          Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)) by ring]
    apply (le_div_iff₀ hloglogpos).mpr
    have h := mul_le_mul_of_nonneg_left hparam hCpos.le
    convert h using 1 <;> ring
  have hexp : Real.exp (-(4 * (1 + Real.log 3)) *
      (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ) /
        Real.log (Real.log ((3 * (2 * D + 1) ^ (D - 1) : ℕ) : ℝ)))) ≤
      Real.exp (-(1 + Real.log 3) * (D : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using s0696_density_exp_bound D (by omega)

end

end KiwiLean.S0696
