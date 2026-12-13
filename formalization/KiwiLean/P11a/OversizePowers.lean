import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The first discarded family for the P11a upper bounds. -/

namespace KiwiLean.P11a
open Finset Real
open scoped BigOperators

private def oversizeIndices (x z : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 x) ×ˢ range x).filter (fun t => z < t.1^(t.2+2))

/-- Integers at most (x) divisible by a power with exponent at least two
and value greater than (z). Allowing composite bases only enlarges the set. -/
def oversizePowerMultiples (x z : ℕ) : Finset ℕ :=
  (oversizeIndices x z).biUnion (fun t => (Ioc 0 x).filter (fun n => t.1^(t.2+2) ∣ n))

theorem mem_oversizePowerMultiples {x z n p h : ℕ} (hn : 0 < n) (hnx : n ≤ x)
    (hp : 2 ≤ p) (hh : 2 ≤ h) (hd : p^h ∣ n) (hz : z < p^h) :
    n ∈ oversizePowerMultiples x z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  have huv := Nat.le_of_dvd hn hd
  have hp' : p ≤ p^(2+k) := by
    calc
      _ = p ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hk : 2+k < p^(2+k) := Nat.lt_pow_self (by omega)
  apply mem_biUnion.mpr
  refine ⟨(p,k), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp,hp'.trans (huv.trans hnx)⟩,mem_range.mpr (by omega)⟩,?_⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hnx⟩,?_⟩⟩
  · simpa only [Nat.add_comm k 2] using hz
  · simpa only [Nat.add_comm k 2] using hd

/-- The uniform constant in the oversize-power bound. -/
noncomputable def oversizePowerConstant : ℝ :=
  (1 - (2 : ℝ)^(-3/4 : ℝ))⁻¹ * ∑' p : ℕ, (p : ℝ)^(-3/2 : ℝ)

private theorem sum_power_tail_le (x : ℕ) :
    (∑ t ∈ Icc 2 x ×ˢ range x, ((t.1^(t.2+2) : ℕ) : ℝ)^(-3/4 : ℝ)) ≤ oversizePowerConstant := by
  let R : ℝ := ((2 : ℝ)^(-3/4 : ℝ))
  have hR : R < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hinv : 0 ≤ (1-R)⁻¹ := by positivity
  have hpseries : Summable (fun p : ℕ => (p : ℝ)^(-3/2 : ℝ)) :=
    summable_nat_rpow.mpr (by norm_num)
  rw [sum_product]
  calc
    _ ≤ ∑ p ∈ Icc 2 x, (1-R)⁻¹ * (p : ℝ)^(-3/2 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      have hp₀ : (0 : ℝ) < p := by linarith
      let r := (p : ℝ)^(-3/4 : ℝ)
      have hr : r ≤ R := rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num)
      have hr₀ : 0 ≤ r := by positivity
      have hterm (k : ℕ) : (((p^(k+2) : ℕ) : ℝ)^(-3/4 : ℝ)) =
          (p : ℝ)^(-3/2 : ℝ) * r^k := by
        rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul hp₀.le, Nat.cast_add]
        change (p : ℝ) ^ (((k : ℝ) + 2) * (-3/4)) = _
        rw [show ((k : ℝ)+2)*(-3/4) = -3/2+(-3/4)*(k:ℝ) by ring, rpow_add hp₀,
          rpow_mul hp₀.le, rpow_natCast]
      simp_rw [hterm, ← mul_sum]
      have hsum : (∑ k ∈ range x, r^k) ≤ (1-R)⁻¹ := calc
        _ ≤ ∑ k ∈ range x, R^k := sum_le_sum (fun _ _ => pow_le_pow_left₀ hr₀ hr _)
        _ ≤ ∑' k : ℕ, R^k :=
          (summable_geometric_of_lt_one (by positivity) hR).sum_le_tsum _ (fun _ _ => by positivity)
        _ = _ := tsum_geometric_of_lt_one (by positivity) hR
      rw [mul_comm (1-R)⁻¹]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1-R)⁻¹ * (∑ p ∈ Icc 2 x, (p : ℝ)^(-3/2 : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpseries.sum_le_tsum _ (fun _ _ => by positivity)) hinv

/-- Uniform power-saving bound for the oversize-power exception. -/
theorem oversizePowerMultiples_card_le (x z : ℕ) (hz : 0 < z) :
    ((oversizePowerMultiples x z).card : ℝ) ≤ (x : ℝ)*(z : ℝ)^(-1/4 : ℝ)*oversizePowerConstant := by
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast hz
  let F : ℝ := (x : ℝ)*(z : ℝ)^(-1/4 : ℝ)
  have hF : 0 ≤ F := by positivity
  have hc : (oversizePowerMultiples x z).card ≤
      ∑ t ∈ oversizeIndices x z, x / t.1^(t.2+2) := by
    unfold oversizePowerMultiples
    exact card_biUnion_le.trans
      (sum_le_sum (fun _ _ => (Nat.Ioc_filter_dvd_card_eq_div ..).le))
  have hc' : ((oversizePowerMultiples x z).card : ℝ) ≤
      ∑ t ∈ oversizeIndices x z, (x : ℝ)/((t.1^(t.2+2) : ℕ) : ℝ) := by
    have hh : ((oversizePowerMultiples x z).card : ℝ) ≤
        ((∑ t ∈ oversizeIndices x z, x / t.1^(t.2+2) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sum] at hh
    exact hh.trans (sum_le_sum (fun _ _ => Nat.cast_div_le))
  exact hc'.trans (calc
    _ ≤ ∑ t ∈ oversizeIndices x z, F * ((t.1^(t.2+2) : ℕ) : ℝ)^(-3/4 : ℝ) := by
      apply sum_le_sum
      intro t ht
      let q : ℝ := ((t.1^(t.2+2) : ℕ) : ℝ)
      have hq : (z : ℝ) ≤ q := by
        dsimp only [q]
        exact_mod_cast (mem_filter.mp ht).2.le
      have hq₀ := hz₀.trans_le hq
      have hsep : q^(-1/4 : ℝ) ≤ (z : ℝ)^(-1/4 : ℝ) :=
        rpow_le_rpow_of_nonpos hz₀ hq (by norm_num)
      calc
        (x : ℝ)/q = (x : ℝ) * q^(-1/4 : ℝ) * q^(-3/4 : ℝ) := by
          rw [mul_assoc, ← rpow_add hq₀, show (-1/4 : ℝ)+(-3/4) = -1 by norm_num,
            rpow_neg_one, div_eq_mul_inv]
        _ ≤ _ := by
          dsimp only [F]
          gcongr
    _ ≤ ∑ t ∈ Icc 2 x ×ˢ range x, F * ((t.1^(t.2+2) : ℕ) : ℝ)^(-3/4 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_power_tail_le x) hF)

#print axioms oversizePowerMultiples_card_le
end KiwiLean.P11a
