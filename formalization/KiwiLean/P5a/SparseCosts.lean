module

public import KiwiLean.P5a.SparsePacketBits

/-! # Normalized costs of the actual one- and two-packet policies

These are the two U/N factors in the concentration bound. The extra
log n is paid only once, including for the difference policy. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid
open scoped BigOperators

variable {m d n : ℕ} {r : ℤ} {ρ c u v C : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

theorem sparse_cost (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hS : S.Nonempty) (hd : m < d) (hz : IsSchedule r (2^d) z)
    (h₀ : 0 ≤ C) (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ)
    (he : ChargeBound K U S r d (c*ρ^(2/3:ℝ)) z n ρ C)
    (hf : ChargeBound K U (children S) r d (c*ρ^(2/3:ℝ)) z n ρ C) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let p := S.card / (2:ℝ)^m
    let L := packet K U S r d ρ (c*ρ^(2/3:ℝ)) z n
    ((L.length:ℝ) + log n) / (2:ℝ)^m ≤
      packetConstant C * p * (1 + log (1/p))^2 * (1 + log A) + log n / (2:ℝ)^m := by
  intro D A p L
  have hp : 1/p = (2:ℝ)^m / S.card := by unfold p; rw [one_div, inv_div]
  rw [add_div, hp]
  apply add_le_add_left
  refine (div_le_div_of_nonneg_right
    (sparse_bits hK hc hC hρ hS hd hz h₀ hocc he hf) (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_
  change packetConstant C * S.card * (1 + log ((2:ℝ)^m / S.card))^2 *
    (1 + log A) / (2:ℝ)^m = _
  unfold p
  ring

private theorem pair_cost {a b : List Bool} {N H L P : ℝ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (ha : (a.length:ℝ) ≤ P * N * H) (hb : (b.length:ℝ) ≤ P * N * H) :
    (((PolicyCode.pair (a,b)).length:ℝ) + L) / N ≤ (1 + 6*P) * H + L/N := by
  rw [add_div]
  apply add_le_add_left
  apply (div_le_iff₀ (zero_lt_one.trans_le hN)).mpr
  refine (PolicyCode.pair_length (a,b)).trans ?_
  dsimp only
  linarith only [ha,hb,one_le_mul_of_one_le_of_one_le hH hN]

/-- At two precisions v ≤ u, pay a single cost evaluated at the finer v.
All four charge bounds may come from the same clock event. -/
theorem refine_cost (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hv : 1 ≤ v) (hvu : v ≤ u) (hu : u ≤ ρ^(2/3:ℝ))
    (hd : m < d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ)
    (hu₁ : ChargeBound K U (univ : Finset (ClockNode m)) r d (c*u) z n ρ C)
    (hu₂ : ChargeBound K U (children (univ : Finset (ClockNode m))) r d (c*u) z n ρ C)
    (hv₁ : ChargeBound K U (univ : Finset (ClockNode m)) r d (c*v) z n ρ C)
    (hv₂ : ChargeBound K U (children (univ : Finset (ClockNode m))) r d (c*v) z n ρ C) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    let L := fun s => packet K U (univ : Finset (ClockNode m)) r d ρ (c*s) z n
    (((PolicyCode.pair (L v, L u)).length:ℝ) + log n) / (2:ℝ)^m ≤
      (1 + 6*packetConstant C) * (1 + log A + log (ρ^(2/3:ℝ)/v)) + log n / (2:ℝ)^m := by
  intro D A L
  have hD : ∀ j p, 0 ≤ D j p := density_nonneg hK
  have hh (j) : (𝔼 p, D j p) ≤ ρ := (density_mean_le hK hz j).trans hocc
  have hA : 1 ≤ A := DensityCode.factor_ge_one (zero_lt_one.trans_le hρ) hD hh m
  have hv' := zero_lt_one.trans_le hv
  have hu' := hv'.trans_le hvu
  have hH : 1 ≤ 1 + log A + log (ρ^(2/3:ℝ)/v) := by
    exact (le_add_of_nonneg_right (log_nonneg hA)).trans
      (le_add_of_nonneg_right (log_nonneg ((one_le_div hv').mpr (hvu.trans hu))))
  have hb (s : ℝ) (hs : 1 ≤ s) (x) : K x ≤ (c*s)/2 :=
    (hC x).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans hc) hs) (by norm_num))
  refine pair_cost (one_le_pow₀ (by norm_num)) hH
    (dense_bits hK hc hv' (hb v hv) hρ (hvu.trans hu) hd hz h₀ hocc hv₁ hv₂) ?_
  refine (dense_bits hK hc hu' (hb u (hv.trans hvu)) hρ hu hd hz h₀ hocc hu₁ hu₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (packetConstant_pos h₀).le (by positivity))
  apply add_le_add_right
  have hR : 0 < ρ^(2/3:ℝ) := rpow_pos_of_pos (zero_lt_one.trans_le hρ) _
  exact log_le_log (div_pos hR hu') (div_le_div_of_nonneg_left hR.le hv' hvu)

end KiwiLean.P5a.SparseReplay
