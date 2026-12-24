module

public import KiwiLean.P5a.SparseResidual

/-! # Binary packet cost for sparse parents and dense refinements

For a fixed selection, both scans have exactly the same sampling
fraction: the child scan doubles the numerator and denominator. Thus
the sparse entropy term need not be paid again at each depth. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid
open scoped BigOperators

variable {m d n : ℕ} {r : ℤ} {ρ c u C : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def headerConstant : ℝ := 41 + 7 * 48 * (1 + log (1 + 2 * 48))

noncomputable def packetConstant (C : ℝ) := 2 + 5 * headerConstant + 7 * streamConstant C

private theorem header_nonneg : 0 ≤ headerConstant := by
  have hh := log_nonneg (by norm_num : (1:ℝ) ≤ 1 + 2 * 48)
  unfold headerConstant
  positivity

theorem packetConstant_pos (hC : 0 ≤ C) : 0 < packetConstant C := by
  have hs := streamConstant_nonneg hC
  have hh := header_nonneg
  unfold packetConstant
  positivity

private theorem pack_arith {h p b k L A q t : ℝ}
    (hC : 0 ≤ C) (hk : 1 ≤ k) (hL : 0 ≤ L) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (ht : t ≤ 2 + 5*h + 5*p + b)
    (hh : h ≤ headerConstant * k * (1+L)^2 * (1+A))
    (hp : p ≤ streamConstant C * k * (1+L)^2 * (1+q))
    (hb : b ≤ streamConstant C * (2*k) * (1+L)^2 * (1+q)) :
    t ≤ packetConstant C * k * (1+L)^2 * (1+A+q) := by
  have h₀ : 1 ≤ k * (1+L)^2 * (1+A+q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
      (one_le_pow₀ (le_add_of_nonneg_right hL))) (by linarith)
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg header_nonneg (zero_le_one.trans hk))
    (sq_nonneg (1+L))) hq
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (streamConstant_nonneg hC) (zero_le_one.trans hk))
    (sq_nonneg (1+L))) hA
  unfold packetConstant
  linarith only [ht,hh,hp,hb,h₀,h₁,h₂]

/-- The actual code word used by the comparison policy on a path. -/
noncomputable def packet (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (ρ c : ℝ) (z : ℕ → ℤ) (n : ℕ) :=
  pack ρ c (density K U z n r d) S r d
    (transcript K U S r d c z n, transcript K U (children S) r d c z n)

theorem packet_bits (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hu : 0 < u)
    (hC : ∀ x, K x ≤ (c*u)/2) (hρ : 1 ≤ ρ) (hu' : u ≤ ρ^(2/3:ℝ))
    (hS : S.Nonempty) (hd : m < d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ)
    (he : ChargeBound K U S r d (c*u) z n ρ C)
    (hf : ChargeBound K U (children S) r d (c*u) z n ρ C) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    ((packet K U S r d ρ (c*u) z n).length : ℝ) ≤
      packetConstant C * S.card * (1 + log ((2:ℝ)^m / S.card))^2 *
        (1 + log A + log (ρ^(2/3:ℝ)/u)) := by
  intro D A
  have hk : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hk' := zero_lt_one.trans_le hk
  have hn : (S.card:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (card_le_univ S).trans_eq (card_clockNode m)
  have hh (j) : (𝔼 p, D j p) ≤ ρ := (density_mean_le hK hz j).trans hocc
  have hD : ∀ j p, 0 ≤ D j p := density_nonneg hK
  have hA : 1 ≤ A := DensityCode.factor_ge_one (zero_lt_one.trans_le hρ) hD hh m
  have hp := record_bits hK hc hu hC (zero_lt_one.trans_le hρ) hu' hS hd.le hz h₀ he
  have hb := record_bits hK hc hu hC (zero_lt_one.trans_le hρ) hu' (children_nonempty hS)
    hd hz h₀ hf
  have hratio : (2:ℝ)^(m+1) / (children S).card = (2:ℝ)^m / S.card := by
    rw [children_card, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp
  dsimp only at hb
  rw [hratio, children_card, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact pack_arith h₀ hk (log_nonneg ((one_le_div hk').mpr hn)) (log_nonneg hA)
    (log_nonneg ((one_le_div hu).mpr hu'))
    (pack_length ρ (c*u) D S r d
      (transcript K U S r d (c*u) z n, transcript K U (children S) r d (c*u) z n))
    (describe_length hS hρ hD hh) hp hb

/-- Sparse initial resolution: the logarithm of the resolution ratio vanishes. -/
theorem sparse_bits (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hS : S.Nonempty) (hd : m < d) (hz : IsSchedule r (2^d) z)
    (h₀ : 0 ≤ C) (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ)
    (he : ChargeBound K U S r d (c*ρ^(2/3:ℝ)) z n ρ C)
    (hf : ChargeBound K U (children S) r d (c*ρ^(2/3:ℝ)) z n ρ C) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    ((packet K U S r d ρ (c*ρ^(2/3:ℝ)) z n).length : ℝ) ≤
      packetConstant C * S.card * (1 + log ((2:ℝ)^m / S.card))^2 * (1 + log A) := by
  have hR := one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3)
  have hC' (x) := (hC x).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hc) hR) (by norm_num : (0:ℝ) ≤ 2))
  have hr := zero_lt_one.trans_le hR
  simpa only [div_self hr.ne', log_one, add_zero] using
    packet_bits hK hc hr hC' hρ le_rfl hS hd hz h₀ hocc he hf

/-- Dense refinement: there is no sparse entropy cost. -/
theorem dense_bits (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hu : 0 < u)
    (hC : ∀ x, K x ≤ (c*u)/2) (hρ : 1 ≤ ρ) (hu' : u ≤ ρ^(2/3:ℝ))
    (hd : m < d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K U n r (2^d) / (2:ℝ)^d ≤ ρ)
    (he : ChargeBound K U (univ : Finset (ClockNode m)) r d (c*u) z n ρ C)
    (hf : ChargeBound K U (children (univ : Finset (ClockNode m))) r d (c*u) z n ρ C) :
    let D := density K U z n r d
    let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m
    ((packet K U (univ : Finset (ClockNode m)) r d ρ (c*u) z n).length : ℝ) ≤
      packetConstant C * (2:ℝ)^m * (1 + log A + log (ρ^(2/3:ℝ)/u)) := by
  have hn : (2:ℝ)^m ≠ 0 := by positivity
  simpa only [card_univ, card_clockNode, Nat.cast_pow, Nat.cast_ofNat, div_self hn,
    log_one, add_zero, one_pow, mul_one] using
    packet_bits hK hc hu hC hρ hu' univ_nonempty hd hz h₀ hocc he hf

end KiwiLean.P5a.SparseReplay
