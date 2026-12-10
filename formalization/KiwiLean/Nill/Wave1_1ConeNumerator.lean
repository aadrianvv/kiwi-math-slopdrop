import KiwiLean.Nill.Wave1_1ConeSlice
import Mathlib.RingTheory.PowerSeries.WellKnown

open Polynomial
open scoped PowerSeries Polynomial BigOperators
namespace KiwiLean.Wave1_1

/-- For a simplicial height-one cone the lattice height series has an exact
polynomial numerator of degree at most the number of rays minus one. -/
theorem cone_series_numerator
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Nonempty I]
    (b : Module.Basis I ℝ E) (L : Submodule ℤ E) (hb : ∀ i, b i ∈ L)
    (H : E →ₗ[ℝ] ℝ) (hH : ∀ i, H (b i) = 1)
    (hint : ∀ r : L, ∃ k : ℤ, H (r:E) = k)
    [Finite {r : L // (r : E) ∈ ZSpan.fundamentalDomain b}] :
    ∃ P : ℝ[X], P.natDegree < Fintype.card I ∧
      (P : ℝ⟦X⟧) = PowerSeries.mk (fun n =>
        (Nat.card {x : {x : L // ∀ i, 0 ≤ b.repr (x:E) i} // H (x.val:E) = n} : ℝ)) *
        ((1 - PowerSeries.X)^(Fintype.card I)) := by
  classical
  let R := {r : L // (r:E) ∈ ZSpan.fundamentalDomain b}
  let := Fintype.ofFinite R
  let ht (r : R) : ℕ := (⌊H (r.val:E)⌋ : ℤ).toNat
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  have hht (r : R) : ht r < d := by
    have ⟨h₀,h₁⟩ := cell_height_bound b H hH r.property
    obtain ⟨k,hk⟩ := hint r.val
    rw [hk] at h₀ h₁
    have hk0 : 0 ≤ k := by exact_mod_cast h₀
    have hk1 : k < (d : ℤ) := by exact_mod_cast h₁
    change (⌊H (r.val:E)⌋ : ℤ).toNat < d
    rw [hk, Int.floor_intCast]
    omega
  let P : ℝ[X] := ∑ r : R, Polynomial.X^(ht r)
  refine ⟨P, ?_, ?_⟩
  · apply (Nat.lt_iff_le_pred hd).mpr
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    dsimp only [P]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro r _
    have hh := hht r
    rw [coeff_X_pow, ite_eq_right (by omega)]
  · let B : ℝ⟦X⟧ := (PowerSeries.invOneSubPow ℝ d).val
    have hB (n : ℕ) : PowerSeries.coeff n B = (Nat.multichoose d n : ℝ) := by
      dsimp [B]
      rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ d hd,
        PowerSeries.coeff_mk, Nat.multichoose_eq,
        show d + n - 1 = (d-1)+n by omega, Nat.choose_symm_add]
    let S := PowerSeries.mk (fun n =>
      (Nat.card {x : {x : L // ∀ i, 0 ≤ b.repr (x:E) i} // H (x.val:E) = n} : ℝ))
    have hseries : S = B * (P : ℝ⟦X⟧) := by
      ext n
      have hEq := cone_slice_count b L hb H hH hint n
      change (PowerSeries.coeff n) S = _
      dsimp only [S]
      rw [PowerSeries.coeff_mk, hEq]
      change (↑(∑ᶠ r : {r : R // ht r ≤ n}, Nat.multichoose d (n-ht r.val)) : ℝ) = _
      rw [finsum_eq_sum_of_fintype]
      push_cast
      change _ = (PowerSeries.coeff n) (B * Polynomial.coeToPowerSeries.ringHom (∑ r : R, X^(ht r)))
      simp only [Finset.mul_sum, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_mul_X_pow', hB]
      rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset R))
          (p := fun r => ht r ≤ n) (fun r => (d.multichoose (n-ht r) : ℝ)))
    change (P : ℝ⟦X⟧) = S * _
    rw [hseries, mul_comm B, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      Units.val_inv, mul_one]

#print axioms cone_series_numerator
end KiwiLean.Wave1_1

