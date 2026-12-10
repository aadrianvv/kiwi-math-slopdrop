module

public import KiwiLean.Audit1_1Core
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Andrews–El Bachraoui's source series and its normalization

The source is the `k=2` specialization of Eq. (1.2) of arXiv:2507.09276v1.
The infinite products and sum are taken in the coefficient topology on
formal power series. The only prior identity used in the normalization
is Gauss's triangular-series product.
-/

@[expose] public section
namespace KiwiLean.Audit1_1

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

/-- The infinite Pochhammer symbol `(q^a;q²)_∞`. -/
noncomputable def pochhammerTail (a : ℕ) : ℚ⟦X⟧ :=
  ∏' j : ℕ, (1 - X^(a+2*j))

theorem multipliable_pochhammerTail (a : ℕ) :
    Multipliable (fun j : ℕ => (1 : ℚ⟦X⟧) - X^(a+2*j)) := by
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  refine Filter.eventually_atTop.mpr ⟨n+1, fun j hj => ?_⟩
  rw [order_neg, order_X_pow]
  exact_mod_cast (show n < a+2*j by omega)

set_option maxHeartbeats 800000 in
theorem pochhammerTail_step (a : ℕ) :
    pochhammerTail a = (1-X^a) * pochhammerTail (a+2) := by
  have hh :
      (fun j : ℕ => (1 : ℚ⟦X⟧)-X^(a+2*(j+1))) =
        fun j : ℕ => (1 : ℚ⟦X⟧)-X^(a+2+2*j) := by
    funext j
    rw [show a+2*(j+1) = a+2+2*j by omega]
  have hmult : Multipliable (fun j : ℕ => (1 : ℚ⟦X⟧)-X^(a+2*(j+1))) := by
    rw [hh]
    exact multipliable_pochhammerTail (a+2)
  have ht := tprod_eq_zero_mul' (f := fun j : ℕ => (1 : ℚ⟦X⟧)-X^(a+2*j)) hmult
  rw [hh] at ht
  simpa only [Nat.mul_zero, Nat.add_zero, pochhammerTail] using ht

@[simp] theorem pochhammerTail_constantCoeff {a : ℕ} (ha : 0 < a) :
    constantCoeff (pochhammerTail a) = 1 := by
  rw [pochhammerTail, (multipliable_pochhammerTail a).map_tprod (constantCoeff (R := ℚ))
    (PowerSeries.WithPiTopology.continuous_constantCoeff ℚ)]
  have h (j : ℕ) : constantCoeff ((1 : ℚ⟦X⟧) - X^(a+2*j)) = 1 := by
    simp [ha.ne']
  simp only [h, tprod_one]

private theorem pochhammerTail_drop_factor {a : ℕ} (ha : 0 < a) :
    pochhammerTail (a+2) = pochhammerTail a * geom a := by
  conv_rhs => rw [pochhammerTail_step a]
  rw [mul_comm (1-X^a), mul_assoc, mul_comm (1-X^a), geom_mul_factor ha, mul_one]

private theorem pochhammerTail_drop_inv_factor {a : ℕ} (ha : 0 < a) :
    (pochhammerTail (a+2))⁻¹ = (1-X^a) * (pochhammerTail a)⁻¹ := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (ψ := pochhammerTail (a+2))
    (by simp [show 0 < a+2 by omega])).mpr
  calc
    _ = ((1-X^a) * pochhammerTail (a+2)) * (pochhammerTail a)⁻¹ := by ring
    _ = _ := by
      rw [← pochhammerTail_step a]
      exact PowerSeries.mul_inv_cancel _ (by simp [ha])

/-- Gauss's triangular identity, stated independently of the source series. -/
def GaussTriangular : Prop :=
  triSeries = pochhammerTail 2 * (pochhammerTail 1)⁻¹

/-- The unshifted infinite product in the source's summand, with `k=2`. -/
noncomputable def sourceFactor (j : ℕ) : ℚ⟦X⟧ :=
  pochhammerTail (2*j+2) * pochhammerTail (2*j+4) * ((pochhammerTail (2*j+1))⁻¹)^2

/-- The power series of Andrews–El Bachraoui, Eq. (1.2), with `k=2`. -/
noncomputable def sourceSeries (m : ℕ) : ℚ⟦X⟧ :=
  ∑' j : ℕ, X^((2*j+1)*m) * sourceFactor j

noncomputable def sourceCoeff (m n : ℕ) : ℚ := coeff n (sourceSeries m)

/-- Only the Gauss identity is needed to identify the source factors with
the triangular square and finite rational correction. -/
theorem sourceFactor_eq_normalizedF (gauss : GaussTriangular) (j : ℕ) :
    sourceFactor j = normalizedF j := by
  induction j with
  | zero =>
    have hdrop : pochhammerTail 4 = pochhammerTail 2 * geom 2 :=
      pochhammerTail_drop_factor (by decide : 0 < 2)
    have hGauss : triSeries = _ := gauss
    change pochhammerTail 2 * pochhammerTail 4 * ((pochhammerTail 1)⁻¹)^2 =
      triSeries^2 * geom 2
    rw [hdrop, hGauss]
    ring
  | succ j ih =>
    rw [normalizedF_succ, ← ih]
    have h1 : pochhammerTail (2*(j+1)+2) = pochhammerTail (2*j+2) * geom (2*j+2) := by
      rw [show 2*(j+1)+2 = (2*j+2)+2 by omega]
      exact pochhammerTail_drop_factor (by omega)
    have h2 : pochhammerTail (2*(j+1)+4) = pochhammerTail (2*j+4) * geom (2*j+4) := by
      rw [show 2*(j+1)+4 = (2*j+4)+2 by omega]
      exact pochhammerTail_drop_factor (by omega)
    have h3 : (pochhammerTail (2*(j+1)+1))⁻¹ =
        (1-X^(2*j+1)) * (pochhammerTail (2*j+1))⁻¹ := by
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega]
      exact pochhammerTail_drop_inv_factor (by omega)
    simp only [sourceFactor, h1, h2, h3]
    ring

/-- Coefficients of the source sum are finite because the nonzero summand
shifts eventually exceed any fixed exponent. -/
theorem sourceCoeff_eq_shifted_sum {m : ℕ} (hm : 0 < m) (n : ℕ) :
    sourceCoeff m n = ∑ j ∈ range (n+1),
      if (2*j+1)*m ≤ n then coeff (n-(2*j+1)*m) (sourceFactor j) else 0 := by
  let f (j : ℕ) : ℚ⟦X⟧ := X^((2*j+1)*m) * sourceFactor j
  let a (d : ℕ) : ℚ := ∑ j ∈ range (d+1), coeff d (f j)
  have hs : HasSum f (PowerSeries.mk a) := by
    apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mpr
    intro d
    rw [coeff_mk]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' : d+1 ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    have hmj : 2*j+1 ≤ (2*j+1)*m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*j+1) hm
    dsimp only [f]
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  change coeff n (∑' j, f j) = _
  rw [hs.tsum_eq, coeff_mk]
  simp only [a, f, coeff_X_pow_mul']

/-- Transfer the exact normalized computation back to the original problem. -/
theorem sourceCoeff_eq_normalized (gauss : GaussTriangular) {m : ℕ}
    (hm : 0 < m) (n : ℕ) : sourceCoeff m n = normalizedCoeff m n := by
  rw [sourceCoeff_eq_shifted_sum hm, normalizedCoeff]
  simp only [sourceFactor_eq_normalizedF gauss]

#print axioms sourceFactor_eq_normalizedF
#print axioms sourceCoeff_eq_shifted_sum
#print axioms sourceCoeff_eq_normalized

end KiwiLean.Audit1_1
